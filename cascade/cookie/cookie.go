// Package cookie implements a stateless-challenge UDP admission guard for
// CascadePQS v3 Flight 1 messages, defending servers against spoofed-source
// handshake DoS and UDP reflection amplification before any DH or PQ KEM work.
package cookie

import (
	"bytes"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/binary"
	"math"
	"net/netip"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// MinF1Size is the minimum Flight 1 byte length accepted by the cookie guard
	// so every 49-byte challenge stays strictly smaller than the triggering packet.
	MinF1Size = 64
	// ChallengeSize is the fixed byte length of a 0x03 challenge envelope.
	ChallengeSize = 49
	// DefaultReplayCapacity is the default bounded per-bucket F1 digest replay capacity.
	DefaultReplayCapacity = 4096

	envInitial   byte = 0x01
	envRetry     byte = 0x02
	envChallenge byte = 0x03

	keySize         = 32
	cookieSize      = 32
	mac2Size        = 16
	bucketSize      = 8
	f1HashTruncSize = 8
	retryHeaderSize = 1 + bucketSize + mac2Size

	domainCookie = "cascade.v3.cookie"
	domainMAC2   = "cascade.v3.mac2"
)

type guardConfig struct {
	replayCap int
}

// Option configures a CookieGuard constructed by NewCookieGuard.
type Option func(*guardConfig) error

// WithReplayCapacity sets the maximum number of authenticated Flight 1 digests
// tracked per key-rotation bucket for replay suppression.
func WithReplayCapacity(n int) Option {
	return func(cfg *guardConfig) error {
		if n <= 0 {
			return pqc.ErrInvalidInput
		}
		cfg.replayCap = n
		return nil
	}
}

type replaySet struct {
	cap     int
	head    int
	count   int
	entries [][sha512.Size]byte // zeroize:public
	seen    map[[sha512.Size]byte]struct{}
}

func newReplaySet(capacity int) *replaySet {
	return &replaySet{
		cap:     capacity,
		entries: make([][sha512.Size]byte, capacity),
		seen:    make(map[[sha512.Size]byte]struct{}, min(capacity, 256)),
	}
}

func (r *replaySet) checkAndInsert(digest [sha512.Size]byte) bool {
	if r == nil || r.cap <= 0 || r.seen == nil || len(r.entries) != r.cap {
		return false
	}
	if _, dup := r.seen[digest]; dup {
		return false
	}
	if r.count == r.cap {
		evict := r.entries[r.head]
		delete(r.seen, evict)
		r.entries[r.head] = digest
		r.head++
		if r.head == r.cap {
			r.head = 0
		}
	} else {
		idx := (r.head + r.count) % r.cap
		r.entries[idx] = digest
		r.count++
	}
	r.seen[digest] = struct{}{}
	return true
}

func (r *replaySet) destroy() {
	if r == nil {
		return
	}
	for i := range r.entries {
		subtleext.ClearBytes(r.entries[i][:])
	}
	r.entries = nil
	r.seen = nil
	r.head = 0
	r.count = 0
	r.cap = 0
}

// CookieGuard verifies source-address reachability and suppresses Flight 1 replays
// for framed UDP transports carrying CascadePQS v3 handshakes.
type CookieGuard struct {
	mu sync.Mutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	curKey [keySize]byte
	// +checklocks:mu
	prevKey [keySize]byte
	// +checklocks:mu
	curBucket uint64
	// +checklocks:mu
	prevBucket uint64
	// +checklocks:mu
	hasPrev bool
	// +checklocks:mu
	replayCap int
	// +checklocks:mu
	curReplay *replaySet
	// +checklocks:mu
	prevReplay *replaySet
}

// NewCookieGuard constructs a CookieGuard initialized with a fresh random HMAC key
// at rotation bucket 1 and an empty bounded per-bucket replay filter.
func NewCookieGuard(opts ...Option) (*CookieGuard, error) {
	cfg := guardConfig{replayCap: DefaultReplayCapacity}
	for _, opt := range opts {
		if opt == nil {
			continue
		}
		if err := opt(&cfg); err != nil {
			return nil, err
		}
	}
	g := &CookieGuard{
		curBucket: 1,
		replayCap: cfg.replayCap,
		curReplay: newReplaySet(cfg.replayCap),
	}
	_, _ = rand.Read(g.curKey[:])
	return g, nil
}

// Rotate advances the guard to the next bucket, demoting the active key and replay
// filter to the previous slot so in-flight retries from the prior bucket still verify.
func (g *CookieGuard) Rotate() error {
	if g == nil {
		return pqc.ErrInvalidKey
	}
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if g.curBucket == math.MaxUint64 {
		return pqc.ErrStateExhausted
	}
	subtleext.Clear32(&g.prevKey)
	if g.prevReplay != nil {
		g.prevReplay.destroy()
	}
	g.prevKey = g.curKey
	g.prevBucket = g.curBucket
	g.prevReplay = g.curReplay
	g.hasPrev = true

	subtleext.Clear32(&g.curKey)
	_, _ = rand.Read(g.curKey[:])
	g.curBucket++
	g.curReplay = newReplaySet(g.replayCap)
	return nil
}

// Challenge builds a 49-byte 0x03 challenge envelope bound to peerAddr and f1
// under the guard's current rotation key and bucket.
func (g *CookieGuard) Challenge(peerAddr netip.AddrPort, f1 []byte) ([]byte, error) {
	if g == nil {
		return nil, pqc.ErrInvalidKey
	}
	if !peerAddr.IsValid() || len(f1) < MinF1Size {
		return nil, pqc.ErrInvalidInput
	}
	var key [keySize]byte
	defer subtleext.Clear32(&key)

	g.mu.Lock()
	if g.destroyed {
		g.mu.Unlock()
		return nil, pqc.ErrKeyDestroyed
	}
	key = g.curKey
	bucket := g.curBucket
	g.mu.Unlock()

	f1Hash := sha512.Sum512(f1)
	var cookie [cookieSize]byte
	defer subtleext.Clear32(&cookie)
	computeCookie(&cookie, cookieKeyInput{
		key: &key, bucket: bucket, peerAddr: peerAddr, f1Hash: &f1Hash,
	})

	out := make([]byte, ChallengeSize)
	out[0] = envChallenge
	binary.BigEndian.PutUint64(out[1:9], bucket)
	copy(out[9:17], f1Hash[:f1HashTruncSize])
	copy(out[17:49], cookie[:])
	return out, nil
}

// Unwrap inspects an incoming 0x01 initial or 0x02 retry envelope from peerAddr.
// On a valid 0x01 envelope with requireCookie == true, Unwrap returns the unwrapped
// non-nil f1 slice together with needChallenge == true so callers can pass f1 directly
// to Challenge(peerAddr, f1). On a valid 0x02 retry envelope, Unwrap verifies mac2
// in constant time against the active and previous buckets before recording SHA-512(f1)
// in that bucket's bounded replay filter.
func (g *CookieGuard) Unwrap(peerAddr netip.AddrPort, packet []byte, requireCookie bool) (f1 []byte, needChallenge bool, err error) {
	if g == nil {
		return nil, false, pqc.ErrInvalidKey
	}
	if !peerAddr.IsValid() {
		return nil, false, pqc.ErrInvalidInput
	}
	if len(packet) < 1 {
		return nil, false, pqc.ErrOpenFailed
	}
	switch packet[0] {
	case envInitial:
		return g.unwrapInitial(packet[1:], requireCookie)
	case envRetry:
		return g.unwrapRetry(peerAddr, packet)
	default:
		return nil, false, pqc.ErrOpenFailed
	}
}

func (g *CookieGuard) unwrapInitial(f1Raw []byte, requireCookie bool) ([]byte, bool, error) {
	if len(f1Raw) < MinF1Size {
		return nil, false, pqc.ErrOpenFailed
	}
	g.mu.Lock()
	destroyed := g.destroyed
	g.mu.Unlock()
	if destroyed {
		return nil, false, pqc.ErrKeyDestroyed
	}
	if requireCookie {
		return f1Raw, true, nil
	}
	return f1Raw, false, nil
}

type retryKeySnapshot struct {
	curKey     [keySize]byte
	prevKey    [keySize]byte
	curBucket  uint64
	prevBucket uint64
	hasPrev    bool
}

func (s *retryKeySnapshot) keyForBucket(bucket uint64) (*[keySize]byte, bool) {
	if bucket == s.curBucket {
		return &s.curKey, true
	}
	if s.hasPrev && bucket == s.prevBucket {
		return &s.prevKey, true
	}
	return nil, false
}

func (g *CookieGuard) snapshotKeys() (retryKeySnapshot, error) {
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.destroyed {
		return retryKeySnapshot{}, pqc.ErrKeyDestroyed
	}
	return retryKeySnapshot{
		curKey:     g.curKey,
		prevKey:    g.prevKey,
		curBucket:  g.curBucket,
		prevBucket: g.prevBucket,
		hasPrev:    g.hasPrev,
	}, nil
}

func (g *CookieGuard) recordVerifiedRetry(bucket uint64, f1Hash [sha512.Size]byte) error {
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.destroyed {
		return pqc.ErrKeyDestroyed
	}
	rset, ok := g.replaySetForBucketLocked(bucket)
	if !ok {
		return pqc.ErrOpenFailed
	}
	if !rset.checkAndInsert(f1Hash) {
		return pqc.ErrOpenFailed
	}
	return nil
}

func (g *CookieGuard) unwrapRetry(peerAddr netip.AddrPort, packet []byte) ([]byte, bool, error) {
	if len(packet) < retryHeaderSize+MinF1Size {
		return nil, false, pqc.ErrOpenFailed
	}
	bucket := binary.BigEndian.Uint64(packet[1:9])
	gotMAC2 := packet[9:retryHeaderSize]
	f1Raw := packet[retryHeaderSize:]
	f1Hash := sha512.Sum512(f1Raw)

	snap, err := g.snapshotKeys()
	defer subtleext.Clear32(&snap.curKey)
	defer subtleext.Clear32(&snap.prevKey)
	if err != nil {
		return nil, false, err
	}
	key, ok := snap.keyForBucket(bucket)
	if !ok {
		return nil, false, pqc.ErrOpenFailed
	}
	if !verifyRetryMAC2(retryVerifyInput{
		key: key, bucket: bucket, peerAddr: peerAddr, f1Hash: &f1Hash, gotMAC2: gotMAC2, f1: f1Raw,
	}) {
		return nil, false, pqc.ErrOpenFailed
	}
	if err := g.recordVerifiedRetry(bucket, f1Hash); err != nil {
		return nil, false, err
	}
	return f1Raw, false, nil
}

// +checklocks:g.mu
func (g *CookieGuard) replaySetForBucketLocked(bucket uint64) (*replaySet, bool) {
	if bucket == g.curBucket {
		return g.curReplay, true
	}
	if g.hasPrev && bucket == g.prevBucket {
		return g.prevReplay, true
	}
	return nil, false
}

// Destroy wipes all HMAC secret keys and replay filter state from g.
// Repeated calls are idempotent.
//
//go:noinline
func (g *CookieGuard) Destroy() {
	if g == nil {
		return
	}
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.destroyed {
		return
	}
	subtleext.Clear32(&g.curKey)
	subtleext.Clear32(&g.prevKey)
	if g.curReplay != nil {
		g.curReplay.destroy()
		g.curReplay = nil
	}
	if g.prevReplay != nil {
		g.prevReplay.destroy()
		g.prevReplay = nil
	}
	g.hasPrev = false
	g.curBucket = 0
	g.prevBucket = 0
	g.destroyed = true
}

// WrapInitial wraps a Flight 1 message in a 0x01 initial envelope.
func WrapInitial(f1 []byte) ([]byte, error) {
	if len(f1) < MinF1Size {
		return nil, pqc.ErrInvalidInput
	}
	out := make([]byte, 1+len(f1))
	out[0] = envInitial
	copy(out[1:], f1)
	return out, nil
}

// WrapRetry validates a 49-byte 0x03 challenge against f1 and produces the
// corresponding 0x02 retry envelope authenticated with mac2.
func WrapRetry(challenge, f1 []byte) ([]byte, error) {
	if len(f1) < MinF1Size || len(challenge) != ChallengeSize || challenge[0] != envChallenge {
		return nil, pqc.ErrInvalidInput
	}
	f1Hash := sha512.Sum512(f1)
	if !bytes.Equal(challenge[9:17], f1Hash[:f1HashTruncSize]) {
		return nil, pqc.ErrInvalidInput
	}
	bucket := binary.BigEndian.Uint64(challenge[1:9])
	var cookie [cookieSize]byte
	copy(cookie[:], challenge[17:49])
	defer subtleext.Clear32(&cookie)

	var mac2 [mac2Size]byte
	computeMAC2(&mac2, &cookie, bucket, f1)

	out := make([]byte, retryHeaderSize+len(f1))
	out[0] = envRetry
	copy(out[1:9], challenge[1:9])
	copy(out[9:retryHeaderSize], mac2[:])
	copy(out[retryHeaderSize:], f1)
	subtleext.ClearBytes(mac2[:])
	return out, nil
}

type cookieKeyInput struct {
	key      *[keySize]byte
	bucket   uint64
	peerAddr netip.AddrPort
	f1Hash   *[sha512.Size]byte
}

type retryVerifyInput struct {
	key      *[keySize]byte
	bucket   uint64
	peerAddr netip.AddrPort
	f1Hash   *[sha512.Size]byte
	gotMAC2  []byte
	f1       []byte
}

func verifyRetryMAC2(in retryVerifyInput) bool {
	var cookie [cookieSize]byte
	var wantMAC2 [mac2Size]byte
	computeCookie(&cookie, cookieKeyInput{
		key: in.key, bucket: in.bucket, peerAddr: in.peerAddr, f1Hash: in.f1Hash,
	})
	computeMAC2(&wantMAC2, &cookie, in.bucket, in.f1)
	eq := subtle.ConstantTimeCompare(in.gotMAC2, wantMAC2[:]) == 1
	subtleext.Clear32(&cookie)
	subtleext.ClearBytes(wantMAC2[:])
	return eq
}

func computeCookie(dst *[cookieSize]byte, in cookieKeyInput) {
	addr := in.peerAddr.Addr().Unmap()
	ipBytes := addr.AsSlice()
	var bucketBuf [bucketSize]byte
	var addrMeta [3]byte
	binary.BigEndian.PutUint64(bucketBuf[:], in.bucket)
	if addr.Is4() {
		addrMeta[0] = 4
	} else {
		addrMeta[0] = 16
	}
	binary.BigEndian.PutUint16(addrMeta[1:3], in.peerAddr.Port())

	secretmem.Do(func() {
		mac := hmac.New(sha512.New, in.key[:])
		_, _ = mac.Write([]byte(domainCookie))
		_, _ = mac.Write(bucketBuf[:])
		_, _ = mac.Write(addrMeta[:1])
		_, _ = mac.Write(ipBytes)
		_, _ = mac.Write(addrMeta[1:3])
		_, _ = mac.Write(in.f1Hash[:])
		var sum [sha512.Size]byte
		_ = mac.Sum(sum[:0])
		copy(dst[:], sum[:cookieSize])
		subtleext.ClearBytes(sum[:])
		mac.Reset()
	})
}

func computeMAC2(dst *[mac2Size]byte, cookie *[cookieSize]byte, bucket uint64, f1 []byte) {
	var bucketBuf [bucketSize]byte
	binary.BigEndian.PutUint64(bucketBuf[:], bucket)

	secretmem.Do(func() {
		mac := hmac.New(sha512.New, cookie[:])
		_, _ = mac.Write([]byte(domainMAC2))
		_, _ = mac.Write(bucketBuf[:])
		_, _ = mac.Write(f1)
		var sum [sha512.Size]byte
		_ = mac.Sum(sum[:0])
		copy(dst[:], sum[:mac2Size])
		subtleext.ClearBytes(sum[:])
		mac.Reset()
	})
}
