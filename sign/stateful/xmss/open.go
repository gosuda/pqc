package xmss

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
		paramID, keyID, plain, err = statecore.OpenKeyBlob(sealedBlob, wrapKey, statecore.SchemeXMSS)
	})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(plain)

	payload := plain
	params, ok := lookupParamsByID(paramID)
	if !ok || len(payload) != 96 {
		return nil, pqc.ErrInvalidKey
	}
	if _, _, err := store.Current(ctx, keyID); err != nil {
		return nil, err
	}
	return params.openKey(ctx, store, keyID, (*[96]byte)(payload))
}

func (p Parameters) openKey(ctx context.Context, store stateful.StateStore, keyID [32]byte, plain *[96]byte) (*PrivateKey, error) {
	tree, pub := buildTopTreeAndPub(p, (*[32]byte)(plain[0:32]), (*[32]byte)(plain[64:96]))
	if pub == nil || computeKeyID(p, &pub.raw) != keyID {
		subtleext.Clear32Slice(tree)
		return nil, pqc.ErrInvalidKey
	}
	lease, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		subtleext.Clear32Slice(tree)
		return nil, err
	}
	return &PrivateKey{
		params: p, keyID: keyID, createdPID: int64(os.Getpid()),
		store: store, leaseID: lease, pub: pub, topTree: tree,
		skSeed: [32]byte(plain[0:32]), skPRF: [32]byte(plain[32:64]),
	}, nil
}
