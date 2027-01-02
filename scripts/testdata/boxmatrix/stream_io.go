package main

import (
	"bytes"
	"errors"
	"io"
)

var errTestIO = errors.New("consumer endpoint error")

type source struct {
	segmented
	fail, closed bool
}

func (s *source) Read(p []byte) (int, error) {
	n, err := s.segmented.Read(p)
	if s.fail && err == io.EOF {
		err = errTestIO
	}
	return n, err
}

func (s *source) Close() error {
	s.closed = true
	return nil
}

type sink struct {
	shortSink
	closed          bool
	commits, aborts int
	published       int
	commitFail      bool
	writeFail       bool
	ordered         bool
	src             *source
}

func (s *sink) Write(p []byte) (int, error) {
	if s.writeFail {
		return 0, errTestIO
	}
	return s.shortSink.Write(p)
}

func (s *sink) Close() error {
	s.closed = true
	return nil
}

func (s *sink) Commit() error {
	s.commits++
	s.ordered = s.src.source.Len() == 0
	if s.commitFail {
		return errTestIO
	}
	s.published = s.Len()
	return nil
}

func (s *sink) Abort() error {
	s.aborts++
	return nil
}

func streamIO(b box, q request, plain, aad []byte) response {
	input := q.Packet
	if q.Action == "encrypt_to" {
		input = plain
	}
	src := &source{segmented: segmented{source: bytes.NewReader(input), segment: -61}, fail: q.Fault == "source"}
	dst := &sink{src: src, commitFail: q.Fault == "commit", writeFail: q.Fault == "sink"}
	if q.Fault == "short_sink" {
		dst.shortAt = 1
	}
	if q.Action == "encrypt_to" {
		err := b.encrypt(dst, src, aad, q.Chunk)
		return response{Result: observation{
			"status": status(err), "owned": !src.closed && !dst.closed, "consumed": src.consumed,
		}, Packet: dst.Bytes()}
	}
	var err error
	if q.Action == "decrypt_to" {
		err = b.decrypt(dst, src, aad)
	} else {
		err = b.commit(dst, src, aad)
	}
	r := observation{
		"status": status(err), "owned": !src.closed && !dst.closed, "consumed": src.consumed,
		"bytes": dst.Len(), "match": bytes.Equal(dst.Bytes(), plain[:q.Prefix]),
	}
	if q.Action == "decrypt_commit" {
		r["committed"], r["aborted"], r["published"], r["ordered"] = dst.commits, dst.aborts, dst.published, dst.ordered
	}
	return response{Result: r}
}
