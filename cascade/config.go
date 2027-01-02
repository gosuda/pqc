package cascade

import (
	"bytes"
	"context"
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
)

// ClientConfig configures a handshake using Identity's suite. Peer is required.
type ClientConfig struct {
	Identity *Identity
	Peer     PeerPolicy
	Auth     ClientAuth
	Context  []byte
	Datagram DatagramConfig
}

// ServerConfig configures a handshake using Identity's suite. Peer is required.
type ServerConfig struct {
	Identity *Identity
	Peer     PeerPolicy
	Auth     ServerAuth
	Context  []byte
	Datagram DatagramConfig
}

// DatagramConfig controls header masking and the replay window. A zero window uses DefaultReplayWindow.
type DatagramConfig struct {
	HeaderMask   bool
	ReplayWindow int
}

type peerPolicyKind uint8

const (
	peerUnset peerPolicyKind = iota
	peerAny
	peerPinned
	peerVerify
)

// PeerPolicy selects which peer keys a handshake accepts. Its zero value is invalid.
type PeerPolicy struct {
	kind   peerPolicyKind
	pinned *StaticPublicKey // zeroize:public
	verify func(context.Context, *StaticPublicKey) error
}

// AnyPeer explicitly accepts even unregistered peer keys. On low-level XX
// handshakes, it also permits the legacy flight 3 application payload.
func AnyPeer() PeerPolicy { return PeerPolicy{kind: peerAny} }

// PinnedPeer accepts only key. On a client it selects the IK pattern.
func PinnedPeer(key *StaticPublicKey) PeerPolicy {
	return PeerPolicy{kind: peerPinned, pinned: key}
}

// VerifyPeer accepts only keys approved by verify. The callback runs without
// handshake locks and receives the peer's public key and the handshake context.
// It must honor cancellation: the handshake waits for it to return and
// discards approval if the context was canceled. On a client it selects XX.
func VerifyPeer(verify func(context.Context, *StaticPublicKey) error) PeerPolicy {
	return PeerPolicy{kind: peerVerify, verify: verify}
}

func (p PeerPolicy) validate(s Suite) error {
	switch p.kind {
	case peerUnset:
		return pqc.ErrInvalidInput
	case peerAny:
		return nil
	case peerVerify:
		if p.verify != nil {
			return nil
		}
	case peerPinned:
		return p.pinned.checkSuite(s)
	}
	return pqc.ErrInvalidInput
}

func (pk *StaticPublicKey) checkSuite(s Suite) error {
	if pk == nil || !pk.suite.valid() || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	if pk.suite.ID() != s.ID() {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// Password holds an owned copy of a CPace password.
type Password struct {
	secret PSK
}

// NewPassword copies a nonempty password. Strict mode requires at least 32 bytes.
func NewPassword(raw []byte) (*Password, error) {
	if len(raw) == 0 || (fips140.Enforced() && len(raw) < minFIPSPSKSize) {
		return nil, pqc.ErrInvalidKey
	}
	return &Password{secret: PSK{raw: bytes.Clone(raw)}}, nil
}

// Destroy wipes the password and prevents future use.
func (p *Password) Destroy() {
	if p != nil {
		p.secret.Destroy()
	}
}

// ClientAuth configures client authentication. A nil value means no PSK.
type ClientAuth interface{ clientAuth() authConfig }

// ServerAuth configures server authentication. A nil value means no PSK.
type ServerAuth interface{ serverAuth() authConfig }

// PSKResolver looks up a borrowed PSK for incoming IK. The peer is a lookup
// hint, not proof of possession; hint is valid only during the call. The
// resolver retains ownership of the PSK. A nil key with no error selects
// no PSK only for an optional resolver.
type PSKResolver interface {
	ResolvePSK(ctx context.Context, peer *StaticPublicKey, hint []byte) (*PSK, error)
}

// PSKResolverInto fills dst with a 32-byte PSK for incoming IK. Neither dst nor
// hint may be retained after return. Use ErrPSKNotFound for an unknown hint;
// a nil error means all 32 bytes were written, including for optional resolvers.
type PSKResolverInto interface {
	ResolvePSKInto(ctx context.Context, peer *StaticPublicKey, hint, dst []byte) error
}

type authConfig struct {
	key          *PSK // zeroize:borrowed
	resolver     PSKResolver
	resolverInto PSKResolverInto
	hint         []byte // zeroize:public
	kind         authKind
}

type authKind uint8

const (
	authNone authKind = iota
	authShared
	authPassword
	authResume
	authRequireResolver
	authOptionalResolver
)

type (
	sharedAuth struct{ config authConfig }
	clientAuth struct{ config authConfig }
	serverAuth struct{ config authConfig }
)

func (a sharedAuth) clientAuth() authConfig { return a.config }
func (a sharedAuth) serverAuth() authConfig { return a.config }
func (a clientAuth) clientAuth() authConfig { return a.config }
func (a serverAuth) serverAuth() authConfig { return a.config }

// SharedPSK selects the same pre-shared key on both peers.
func SharedPSK(key *PSK) sharedAuth { return sharedAuth{authConfig{kind: authShared, key: key}} }

// PasswordAuth selects password-based authentication on a CPace profile.
func PasswordAuth(password *Password) sharedAuth {
	var key *PSK
	if password != nil {
		key = &password.secret
	}
	return sharedAuth{authConfig{kind: authPassword, key: key}}
}

// ResumeWith selects client IK resumption using key and the server's lookup hint.
func ResumeWith(key *PSK, hint []byte) ClientAuth {
	return clientAuth{authConfig{kind: authResume, key: key, hint: hint}}
}

// RequireResolvedPSK requires an IK PSK from resolver and rejects XX handshakes.
func RequireResolvedPSK(resolver PSKResolver) ServerAuth {
	return serverAuth{authConfig{kind: authRequireResolver, resolver: resolver}}
}

// OptionalResolvedPSK looks up an IK PSK and allows PSK-free XX handshakes.
func OptionalResolvedPSK(resolver PSKResolver) ServerAuth {
	return serverAuth{authConfig{kind: authOptionalResolver, resolver: resolver}}
}

// RequireResolvedPSKInto is the single-use resolver form of RequireResolvedPSK.
func RequireResolvedPSKInto(resolver PSKResolverInto) ServerAuth {
	return serverAuth{authConfig{kind: authRequireResolver, resolverInto: resolver}}
}

// OptionalResolvedPSKInto is the single-use resolver form of OptionalResolvedPSK.
func OptionalResolvedPSKInto(resolver PSKResolverInto) ServerAuth {
	return serverAuth{authConfig{kind: authOptionalResolver, resolverInto: resolver}}
}

func (a authConfig) needsLookup() bool {
	return a.kind == authRequireResolver || a.kind == authOptionalResolver
}

func (a authConfig) validate(s Suite, peer PeerPolicy) error {
	switch a.kind {
	case authResume:
		if peer.kind != peerPinned {
			return pqc.ErrInvalidInput
		}
		return a.key.checkAlive()
	case authShared:
		return a.key.checkAlive()
	case authPassword:
		return validatePassword(s, a.key)
	case authNone:
		return nil
	case authRequireResolver, authOptionalResolver:
		if policy.IsNil(a.resolver) && policy.IsNil(a.resolverInto) {
			return pqc.ErrInvalidInput
		}
	}
	return nil
}

func validatePassword(s Suite, password *PSK) error {
	if password == nil {
		return pqc.ErrInvalidKey
	}
	if !s.isCPace() {
		return pqc.ErrPolicyViolation
	}
	return password.checkAlive()
}

func (a authConfig) derive() (kp, ks [64]byte, mode string, err error) {
	switch {
	case a.needsLookup():
		return kp, ks, "", nil
	case a.kind == authNone:
		var zero [32]byte
		kp, ks, err = derivePSKMaterial(zero[:])
		return kp, ks, "NOPSK", err
	default:
		raw, err := a.key.snapshot()
		if err != nil {
			return kp, ks, "", err
		}
		defer subtleext.ClearBytes(raw)
		kp, ks, err = derivePSKMaterial(raw)
		return kp, ks, "PSK", err
	}
}
