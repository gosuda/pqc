package main

import (
	"bytes"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

var (
	goodAAD = []byte("peer-matrix transport")
	badAAD  = []byte("not the transport AAD")
)

func aad(wrong bool) []byte {
	if wrong {
		return badAAD
	}
	return goodAAD
}

// No payload is returned on the control channel. Match deterministic fixture
// content at the recipient and return only its size and a match bit.
func fixturePayload(size int) []byte {
	p := make([]byte, size)
	for i := range p {
		p[i] = fixtureByte(i)
	}
	return p
}

func fixtureByte(offset int) byte { return byte(offset ^ (offset >> 8) ^ 0xa5) }

func matchFixture(data []byte, offset int) bool {
	for i, b := range data {
		if b != fixtureByte(offset+i) {
			return false
		}
	}
	return true
}

func (p *peer) transport(c command) (observation, error) {
	switch c.Op {
	case "seal", "seal-batch":
		return p.seal(c)
	case "open", "open-batch":
		return p.open(c)
	case "writer", "reader":
		return p.attachStream(c)
	case "write-stream", "write-stream-batch", "rekey-stream", "close-stream", "abort-stream":
		return p.writeStream(c)
	case "read-stream":
		return p.readStream(c)
	case "verify-end":
		p.in = segmentedReader{wire: c.Wire, chunk: c.Chunk}
		err := p.reader.VerifyEnd()
		return observation{"complete": p.reader.Complete(), "consumed": p.in.consumed}, err
	case "close-reader":
		err := p.reader.Close()
		return observation{"complete": p.reader.Complete()}, err
	default:
		return nil, pqc.ErrInvalidInput
	}
}

func (p *peer) seal(c command) (observation, error) {
	a := aad(c.WrongAAD)
	var data []byte
	if c.Kind != "padding" {
		data = fixturePayload(c.Size)
	}
	var wire []byte
	var err error
	count := 1
	if c.Op == "seal-batch" {
		count = c.Count
	}
	if count < 1 || count > 4096 {
		return nil, pqc.ErrInvalidInput
	}
	switch c.Kind {
	case "":
		if count == 1 {
			wire, err = p.session.Seal(data, a)
			break
		}
		wire = make([]byte, 0, count*(c.Size+42))
		for range count {
			wire, err = p.session.AppendSeal(wire, data, a)
			if err != nil {
				break
			}
		}
	case "disjoint":
		buf := make([]byte, 2*len(data)+42)
		copy(buf, data)
		wire, err = p.session.AppendSeal(buf[len(data):len(data)], buf[:len(data)], a)
	case "exact-overlap":
		buf := make([]byte, len(data), len(data)+42)
		copy(buf, data)
		wire, err = p.session.AppendSeal(buf[:0], buf, a)
	case "overlap":
		buf := make([]byte, len(data)+1, len(data)+43)
		copy(buf, data)
		wire, err = p.session.AppendSeal(buf[1:1], buf[:len(data)], a)
	case "control":
		wire, err = p.session.SealControl(data, a)
	case "padding":
		wire, err = p.session.AppendPadding(nil, c.Size, a)
	case "close":
		wire, err = p.session.AppendClose(nil, a)
	case "ratchet-init":
		wire, err = p.session.AppendKEMRatchetInit(nil, a)
	case "ratchet-response":
		wire, err = p.session.AppendKEMRatchetResp(nil, p.ratchet, a)
	default:
		err = pqc.ErrInvalidInput
	}
	return observation{"wire": wire, "size": len(wire)}, err
}

func kindName(kind cascade.EventKind) string {
	switch kind {
	case 0:
		return "none"
	case cascade.EventData:
		return "data"
	case cascade.EventAppControl:
		return "control"
	case cascade.EventKEMRatchetInit:
		return "ratchet-init"
	case cascade.EventKEMRatchetComplete:
		return "ratchet-complete"
	case cascade.EventClose:
		return "close"
	case cascade.EventPadding:
		return "padding"
	default:
		return "unexpected"
	}
}

func (p *peer) open(c command) (observation, error) {
	a := aad(c.WrongAAD)
	if c.Op == "open-batch" {
		if c.Limit <= 0 || len(c.Wire)%c.Limit != 0 {
			return nil, pqc.ErrInvalidInput
		}
		var first, last uint64
		var epoch uint32
		n := 0
		matched := true
		for off := 0; off < len(c.Wire); off += c.Limit {
			event, data, err := p.session.Open(c.Wire[off:off+c.Limit], a)
			if err != nil {
				return observation{"count": n}, err
			}
			if n == 0 {
				first, epoch = event.Seq, event.Epoch
			}
			last = event.Seq
			matched = matched && event.Kind == cascade.EventData && event.Epoch == epoch && event.Seq == first+uint64(n) &&
				len(data) == c.Size && matchFixture(data, 0)
			n++
		}
		return observation{"count": n, "epoch": epoch, "first": first, "last": last, "match": matched}, nil
	}
	var dst []byte
	switch c.Kind {
	case "disjoint":
		buf := make([]byte, len(c.Wire)*2)
		copy(buf, c.Wire)
		c.Wire, dst = buf[:len(c.Wire)], buf[len(c.Wire):len(c.Wire)]
	case "exact-overlap":
		dst = c.Wire[:0]
	case "overlap":
		dst = c.Wire[1:1]
	}
	event, data, err := p.session.AppendOpen(dst, c.Wire, a)
	if event.Kind == cascade.EventKEMRatchetInit {
		p.ratchet = event.RatchetInit
	}
	return observation{
		"kind": kindName(event.Kind), "epoch": event.Epoch, "seq": event.Seq,
		"just_confirmed": event.PeerJustConfirmed, "size": len(data), "match": matchFixture(data, 0),
		"has_ratchet": len(event.RatchetInit) != 0,
	}, err
}

type segmentedReader struct {
	wire            []byte
	chunk, consumed int
}

func (r *segmentedReader) Read(dst []byte) (int, error) {
	if len(r.wire) == 0 {
		return 0, io.EOF
	}
	if r.chunk > 0 {
		dst = dst[:min(r.chunk, len(dst))]
	}
	n := copy(dst, r.wire)
	r.wire = r.wire[n:]
	r.consumed += n
	return n, nil
}

type segmentedWriter struct {
	bytes.Buffer
	chunk  int
	mode   string
	writes int
}

func (w *segmentedWriter) Write(src []byte) (int, error) {
	w.writes++
	if w.chunk > 0 {
		src = src[:min(w.chunk, len(src))]
	}
	switch w.mode {
	case "stall":
		return 0, nil
	case "error":
		n, _ := w.Buffer.Write(src[:min(1, len(src))])
		return n, errWrite
	default:
		return w.Buffer.Write(src)
	}
}

func (p *peer) attachStream(c command) (observation, error) {
	if c.Op == "writer" {
		w, err := p.session.NewWriterWithConfig(&p.out, aad(c.WrongAAD), cascade.WriterConfig{ChunkSize: c.Limit})
		if err == nil {
			p.writer = w
		}
		return observation{"attached": w != nil}, err
	}
	r, err := p.session.NewReaderWithConfig(&p.in, aad(c.WrongAAD), cascade.ReaderConfig{MaxFrameSize: c.Limit})
	if err == nil {
		p.reader = r
	}
	return observation{"attached": r != nil}, err
}

func (p *peer) writeStream(c command) (observation, error) {
	p.out.Reset()
	p.out.chunk, p.out.mode, p.out.writes = c.Chunk, c.Mode, 0
	var n int
	var err error
	switch c.Op {
	case "rekey-stream":
		err = p.writer.Rekey()
	case "close-stream":
		err = p.writer.Close()
	case "abort-stream":
		err = p.writer.Abort()
	default:
		count := 1
		if c.Op == "write-stream-batch" {
			count = c.Count
		}
		if count < 1 || count > 4096 {
			return nil, pqc.ErrInvalidInput
		}
		data := fixturePayload(c.Size)
		for range count {
			written, e := p.writer.Write(data)
			n += written
			if e != nil {
				err = e
				break
			}
		}
	}
	return observation{"wire": p.out.Bytes(), "size": p.out.Len(), "written": n, "writes": p.out.writes}, err
}

func (p *peer) readStream(c command) (observation, error) {
	p.in = segmentedReader{wire: c.Wire, chunk: c.Chunk}
	if c.Limit < 1 {
		return nil, pqc.ErrInvalidInput
	}
	buf := make([]byte, c.Limit)
	n, calls, dataReads := 0, 0, 0
	match, progress := true, true
	var maxRead int
	type readStep struct {
		N        int    `json:"n"`
		Consumed int    `json:"consumed"`
		Status   string `json:"status"`
	}
	var trace []readStep
	for {
		before := p.in.consumed
		k, err := p.reader.Read(buf)
		calls++
		if k < 0 || k > len(buf) {
			return nil, pqc.ErrInvalidInput
		}
		if k != 0 {
			dataReads++
			maxRead = max(maxRead, k)
		}
		off := n
		if c.Size != 0 {
			off %= c.Size
		}
		match = match && matchFixture(buf[:k], off)
		n += k
		progress = progress && (err != nil || k > 0) && (err == nil || k == 0) && p.in.consumed >= before
		if c.Kind == "trace" {
			trace = append(trace, readStep{N: k, Consumed: p.in.consumed - before, Status: status(err)})
		}
		if err != nil || !progress || (c.Mode != "drain" && n >= c.Count) {
			o := observation{
				"size": n, "match": match, "progress": progress, "complete": p.reader.Complete(),
				"consumed": p.in.consumed, "calls": calls, "data_reads": dataReads, "max_read": maxRead,
			}
			if c.Kind == "trace" {
				o["read_trace"] = trace
			}
			return o, err
		}
	}
}
