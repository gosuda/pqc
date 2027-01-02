package lms

import (
	"context"
	"os"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

// OpenPrivateKey validates a GPQS blob and acquires a fresh fencing lease. It
// returns pqc.ErrStateNotFound if store has no state for the key.
func OpenPrivateKey(ctx context.Context, sealedBlob []byte, store stateful.StateStore, wrapKey []byte) (*PrivateKey, error) {
	if policy.IsNil(store) || ctx == nil {
		return nil, pqc.ErrInvalidInput
	}
	if err := statecore.CheckOpenKeyBlob(wrapKey); err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	var paramID uint32
	var keyID [32]byte
	var plain []byte
	var err error
	secretmem.Do(func() {
		paramID, keyID, plain, err = statecore.OpenKeyBlob(sealedBlob, wrapKey, statecore.SchemeLMS)
	})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(plain)

	params, ok := lookupParamsByID(paramID)
	if !ok || len(plain) != idSize+params.m {
		return nil, pqc.ErrInvalidKey
	}
	if _, _, err := store.Current(ctx, keyID); err != nil {
		return nil, err
	}
	var material [idSize + 32]byte
	defer subtleext.ClearBytes(material[:])
	copy(material[:], plain)
	return params.openKey(ctx, store, keyID, &material)
}

func (p Parameters) openKey(ctx context.Context, store stateful.StateStore, keyID [32]byte, material *[idSize + 32]byte) (*PrivateKey, error) {
	var tree []byte
	var pub *PublicKey
	secretmem.Do(func() {
		tree, pub, _ = buildRootTreeAndPub(p, material[:idSize], material[idSize:])
	})
	public := pub
	if public == nil || computeKeyID(p, public.raw) != keyID {
		subtleext.ClearBytes(tree)
		return nil, pqc.ErrInvalidKey
	}
	lease, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		subtleext.ClearBytes(tree)
		return nil, err
	}
	return &PrivateKey{
		params: p, keyID: keyID, createdPID: int64(os.Getpid()),
		store: store, leaseID: lease, pub: public, rootTree: tree,
		rootI: [idSize]byte(material[:idSize]), rootSeed: [32]byte(material[idSize:]),
	}, nil
}
