package main

import (
	"bufio"
	"bytes"
	"compress/gzip"
	"crypto/fips140"
	"encoding/json"
	"errors"
	"io"
	"os"
	"runtime/debug"
	"slices"
	"strings"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
)

var (
	archiveAAD   = []byte("Wire v3 archive AAD\x00\xff")
	archivePlain = []byte("Wire v3 archive payload\x00\x01\xff")
	liveAAD      = []byte("production box matrix AAD\x00\xff")
)

const historyBytes = 53 + 71 + 29

type request struct {
	ID       pqc.SuiteID `json:"id"`
	Action   string      `json:"action"`
	Mode     string      `json:"mode"`
	Fault    string      `json:"fault"`
	Shape    string      `json:"shape"`
	Archive  bool        `json:"archive"`
	Packet   []byte      `json:"packet"`
	Size     int         `json:"size"`
	Chunk    int         `json:"chunk"`
	Segment  int         `json:"segment"`
	ReadSize int         `json:"read_size"`
	Prefix   int         `json:"prefix"`
}

type observation map[string]any

type response struct {
	Result observation `json:"result"`
	Packet []byte      `json:"packet,omitempty"`
}

func status(err error) string {
	switch {
	case err == nil:
		return "ok"
	case errors.Is(err, io.EOF):
		return "eof"
	case errors.Is(err, io.ErrShortWrite):
		return "short_write"
	case errors.Is(err, errTestIO):
		return "test_io"
	case errors.Is(err, pqc.ErrInvalidInput):
		return "invalid_input"
	case errors.Is(err, pqc.ErrInvalidKey):
		return "invalid_key"
	case errors.Is(err, pqc.ErrKeyDestroyed):
		return "key_destroyed"
	case errors.Is(err, pqc.ErrUnsupportedSuite):
		return "unsupported_suite"
	case errors.Is(err, pqc.ErrPolicyViolation):
		return "policy_violation"
	case errors.Is(err, pqc.ErrSuiteMismatch):
		return "suite_mismatch"
	case errors.Is(err, pqc.ErrOpenFailed):
		return "open_failed"
	case errors.Is(err, pqc.ErrTruncatedStream):
		return "truncated_stream"
	case errors.Is(err, pqc.ErrTrailingData):
		return "trailing_data"
	case errors.Is(err, pqc.ErrStreamIncomplete):
		return "incomplete"
	case errors.Is(err, pqc.ErrClosed):
		return "closed"
	case errors.Is(err, pqc.ErrMessageTooLarge):
		return "too_large"
	default:
		return "unexpected_error"
	}
}

func message(n int) []byte {
	p := make([]byte, n)
	for i := range p {
		p[i] = byte(i*131 + i/251 + 29)
	}
	return p
}

func inputs(q request) (plain, aad []byte) {
	if q.Archive {
		plain, aad = bytes.Repeat(archivePlain, q.Size), archiveAAD
	} else {
		plain, aad = message(q.Size), liveAAD
	}
	if q.Fault == "aad" {
		aad = nil
	}
	return plain, aad
}

func run(p profile, q request) response {
	b := p.bind(q.Mode, q.Fault)
	plain, aad := inputs(q)
	switch q.Action {
	case "build":
		info, ok := debug.ReadBuildInfo()
		require(ok)
		for _, setting := range info.Settings {
			if setting.Key == "-tags" && slices.Contains(strings.FieldsFunc(setting.Value, func(r rune) bool {
				return r == ',' || r == ' '
			}), "purego") {
				return response{Result: observation{"purego": true}}
			}
		}
		return response{Result: observation{"purego": false}}
	case "policy":
		return response{Result: policy(b)}
	case "keys":
		return response{Result: observation{"round_trip": p.keyChecks()}}
	case "seal", "open", "append_seal", "append_open":
		return single(b, q, plain, aad)
	case "single_limit":
		ct, err := b.seal(plain, aad)
		r := observation{"seal": status(err), "packet": len(ct) > 0}
		if err == nil {
			out, err := b.open(ct, aad)
			r["open"], r["match"] = status(err), bytes.Equal(out, plain)
		}
		return response{Result: r}
	case "oversize_open":
		// Extend the public valid-header fixture to exercise the size check
		// before authentication, without a 64 MiB authenticated transfer.
		ct := make([]byte, len(q.Packet)+authbox.DefaultMaxMessageSize+1-q.Size)
		copy(ct, q.Packet)
		out, err := b.open(ct, aad)
		return response{Result: observation{"status": status(err), "bytes": len(out)}}
	case "write_stream", "short_write":
		return writeStream(b, q, plain, aad, p.minChunk)
	case "read_stream":
		return response{Result: readStream(b, q, plain, aad)}
	case "encrypt_to", "decrypt_to", "decrypt_commit":
		return streamIO(b, q, plain, aad)
	default:
		panic("invalid consumer action")
	}
}

func policy(b box) observation {
	r := observation{"strict": fips140.Enforced()}
	for _, check := range []struct {
		name string
		op   pqc.Operation
		key  func(pqc.Operation) pqc.OperationSupport
	}{
		{"seal", pqc.OpSeal, b.sendSupport},
		{"open", pqc.OpOpen, b.receiveSupport},
		{"writer", pqc.OpNewWriter, b.sendSupport},
		{"reader", pqc.OpNewReader, b.receiveSupport},
	} {
		s, k := b.suiteSupport(check.op), check.key(check.op)
		r[check.name] = [2]string{status(s.Reason), status(k.Reason)}
		r[check.name+"_consistent"] = consistentSupport(s) && consistentSupport(k)
	}
	return r
}

func consistentSupport(s pqc.OperationSupport) bool {
	return s.Allowed == (s.Reason == nil) && (!s.Allowed || s.Backend != pqc.BackendUnknown)
}

func single(b box, q request, plain, aad []byte) response {
	if q.Action == "seal" {
		ct, err := b.seal(plain, aad)
		return response{Result: observation{"status": status(err), "packet": len(ct) > 0}, Packet: ct}
	}
	if q.Action == "open" {
		out, err := b.open(q.Packet, aad)
		return response{Result: observation{"status": status(err), "bytes": len(out), "match": len(out) == q.Prefix && bytes.Equal(out, plain[:q.Prefix])}}
	}
	seal := q.Action == "append_seal"
	input, fn := q.Packet, b.appendOpen
	if seal {
		input, fn = plain, b.appendSeal
	}
	const guardLen = 16
	var buf, dst []byte
	if q.Shape == "auth_failure" {
		// A valid caller-owned prefix and a separate ciphertext. The append
		// region may be scrubbed on failure; only bytes outside it are fixed.
		const prefix = 3
		buf = bytes.Repeat([]byte{0xa5}, prefix+len(plain)+guardLen)
		dst = buf[:prefix]
	} else {
		// The input can be the retained prefix when only the disjoint append
		// region is written. Capacity clipping forces a fresh allocation.
		buf = make([]byte, len(input)+len(aad)+16384)
		copy(buf, input)
		input = buf[:len(input)]
		dst = buf[:len(input)]
		switch q.Shape {
		case "reallocate":
			dst = buf[:0:0]
		case "input_overlap":
			dst = buf[:0]
		case "offset_overlap":
			dst = buf[1:1]
		case "aad_overlap":
			copy(buf[len(input):], aad)
			aad = buf[len(input) : len(input)+len(aad)]
		}
	}
	prefix := bytes.Clone(dst)
	out, err := fn(dst, input, aad)
	r := observation{"status": status(err), "preserved": bytes.Equal(dst, prefix)}
	if err != nil {
		r["bytes"] = len(out)
		if q.Shape == "auth_failure" {
			r["guard_unchanged"] = bytes.Count(buf[len(dst)+len(plain):], []byte{0xa5}) == guardLen
		}
		return response{Result: r}
	}
	if len(out) < len(dst) {
		r["match"] = false
		return response{Result: r}
	}
	r["preserved"] = bytes.HasPrefix(out, prefix) && bytes.Equal(dst, prefix)
	out = out[len(dst):]
	if seal {
		r["packet"] = len(out) > 0
		return response{Result: r, Packet: out}
	}
	r["match"] = bytes.Equal(out, plain)
	return response{Result: r}
}

type shortSink struct {
	// Keep bytes.Buffer.ReadFrom out of the method set: io.Copy must use
	// the public Write path so that injected sink faults are observable.
	buf     bytes.Buffer
	short   bool
	shortAt int
	writes  int
}

func (w *shortSink) Write(p []byte) (int, error) {
	w.writes++
	if (w.short || w.writes == w.shortAt) && len(p) > 1 {
		p = p[:1]
	}
	return w.buf.Write(p)
}

func (w *shortSink) Len() int      { return w.buf.Len() }
func (w *shortSink) Bytes() []byte { return w.buf.Bytes() }

func writeStream(b box, q request, plain, aad []byte, minimum int) response {
	dst := &shortSink{}
	if q.Action == "short_write" {
		switch q.Shape {
		case "header":
			dst.shortAt = 1
		case "delegate":
			dst.shortAt = 2
		}
	}
	w, err := b.newWriter(dst, aad, q.Chunk)
	r := observation{"init": status(err), "writer": w != nil}
	if w != nil {
		defer w.Abort()
	}
	if err != nil || w == nil {
		r["consumed"] = dst.Len()
		return response{Result: r}
	}
	write := func(p []byte) bool {
		n, err := w.Write(p)
		return n == len(p) && err == nil
	}
	if q.Action == "short_write" {
		dst.short = true
		n := 0
		switch q.Shape {
		case "data":
			n, err = w.Write(message(minimum + 1))
		case "rekey":
			err = w.Rekey()
		case "final":
			err = w.Close()
		}
		calls := dst.writes
		againN, again := w.Write([]byte{1})
		r["error"], r["accepted"] = status(err), n
		r["write_after"], r["rekey_after"], r["close_after"] = status(again), status(w.Rekey()), status(w.Close())
		r["terminal"] = againN == 0 && dst.writes == calls
		return response{Result: r}
	}
	ok := true
	switch q.Shape {
	case "history":
		ok = write(plain[:53]) && w.Rekey() == nil
		count := dst.writes
		r["repeat"] = status(w.Rekey())
		r["repeat_quiet"] = dst.writes == count
		ok = write(plain[53:124]) && w.Rekey() == nil && write(plain[124:historyBytes]) && ok
	case "post_rekey":
		ok = write(plain) && w.Rekey() == nil
	default:
		ok = write(plain)
	}
	r["accepted"] = ok
	if q.Shape == "abort" {
		r["abort"] = status(w.Abort())
		r["close"] = status(w.Close())
	} else {
		r["close"] = status(w.Close())
	}
	calls := dst.writes
	n, err := w.Write([]byte{1})
	r["write_after"], r["rekey_after"] = status(err), status(w.Rekey())
	r["terminal"] = n == 0 && dst.writes == calls
	return response{Result: r, Packet: dst.Bytes()}
}

type segmented struct {
	source   *bytes.Reader
	segment  int
	reads    int
	consumed int
}

func (s *segmented) Read(p []byte) (int, error) {
	s.reads++
	limit := s.segment
	if limit < 0 {
		// Vary the partition across independent calls, with EOF returned
		// together with the final nonempty piece.
		limit = 1 + (s.reads*17)%(-limit)
	}
	if limit > 0 && len(p) > limit {
		p = p[:limit]
	}
	n, err := s.source.Read(p)
	s.consumed += n
	if s.segment < 0 && s.source.Len() == 0 {
		err = io.EOF
	}
	return n, err
}

type readStep struct {
	Bytes    int    `json:"bytes"`
	Status   string `json:"status"`
	Consumed int    `json:"consumed"`
}

func readStream(b box, q request, plain, aad []byte) observation {
	src := &source{segmented: segmented{source: bytes.NewReader(q.Packet), segment: q.Segment}}
	stream, err := b.newReader(src, aad, q.Chunk)
	r := observation{"init": status(err), "reader": stream != nil, "header": src.consumed}
	if stream != nil {
		defer stream.Abort()
	}
	if err != nil || stream == nil {
		return r
	}
	if q.Shape != "" {
		return observeLifecycle(stream, src, q.Shape, plain, r)
	}
	before := src.reads
	n, zeroErr := stream.Read(nil)
	r["zero_quiet"] = n == 0 && zeroErr == nil && before == src.reads
	buf := make([]byte, q.ReadSize)
	verified := plain[:q.Prefix]
	matched, remaining := true, verified
	steps := make([]readStep, 0, 8)
	for {
		n, err := stream.Read(buf)
		steps = append(steps, readStep{n, status(err), src.consumed})
		if n < 0 || n > len(buf) || n > len(remaining) {
			matched = false
			break
		}
		matched = bytes.Equal(buf[:n], remaining[:n]) && matched
		remaining = remaining[n:]
		if err != nil || n == 0 {
			break
		}
	}
	r["steps"], r["match"] = steps, matched && len(remaining) == 0
	before = src.reads
	var probe [1]byte
	n, err = stream.Read(probe[:])
	r["after"] = readStep{n, status(err), src.consumed}
	r["complete"], r["verify"], r["close"] = stream.Complete(), status(stream.VerifyEnd()), status(stream.Close())
	r["consumed"], r["terminal_quiet"], r["owned"] = src.consumed, src.reads == before, !src.closed
	return r
}

func observeLifecycle(stream reader, src *source, shape string, plain []byte, r observation) observation {
	var probe [1]byte
	if shape == "close_after_data" || shape == "verify_buffered" {
		n, err := stream.Read(probe[:])
		r["initial_read"] = readStep{n, status(err), src.consumed}
		r["match"] = n == 1 && probe[0] == plain[0]
		r["complete_before"] = stream.Complete()
	}
	if shape == "verify_end" || shape == "verify_buffered" {
		before := src.reads
		r["verify"] = status(stream.VerifyEnd())
		if shape == "verify_buffered" {
			n, err := stream.Read(probe[:])
			r["after_verify"] = readStep{n, status(err), src.consumed}
			r["verify_quiet"] = src.reads == before
		}
	}
	before := src.reads
	if shape == "abort_early" {
		r["first_abort"] = status(stream.Abort())
	}
	r["close"], r["close_again"] = status(stream.Close()), status(stream.Close())
	r["abort"], r["abort_again"] = status(stream.Abort()), status(stream.Abort())
	n, err := stream.Read(probe[:])
	r["after"] = readStep{n, status(err), src.consumed}
	r["complete"], r["consumed"] = stream.Complete(), src.consumed
	r["terminal_quiet"], r["owned"] = src.reads == before, !src.closed
	return r
}

func load(path string) map[pqc.SuiteID]profile {
	file := must(os.Open(path))
	defer file.Close()
	gzipFile := must(gzip.NewReader(file))
	defer gzipFile.Close()
	var fixtures []fixture
	require(json.NewDecoder(gzipFile).Decode(&fixtures) == nil)
	profiles := make(map[pqc.SuiteID]profile, 7)
	for _, f := range fixtures {
		switch f.Spec.ID {
		case 0x11, 0x12, 0x13:
			profiles[f.Spec.ID] = secretProfile(f)
		case 0x31, 0x32:
			profiles[f.Spec.ID] = sealProfile(f)
		case 0x41, 0x42:
			profiles[f.Spec.ID] = authProfile(f)
		}
	}
	require(len(profiles) == 7)
	return profiles
}

func main() {
	if len(os.Args) != 2 {
		_, _ = io.WriteString(os.Stderr, "usage: boxmatrix PUBLIC_FIXTURE.gz\n")
		os.Exit(2)
	}
	profiles := load(os.Args[1])
	in := json.NewDecoder(bufio.NewReader(os.Stdin))
	out := json.NewEncoder(os.Stdout)
	for {
		var q request
		if err := in.Decode(&q); err != nil {
			if err == io.EOF {
				return
			}
			panic("invalid consumer request")
		}
		p, ok := profiles[q.ID]
		require(ok && q.Size >= 0 && q.Prefix >= 0 && q.ReadSize >= 0)
		require(out.Encode(run(p, q)) == nil)
	}
}
