package stateful

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"os"
	"path/filepath"
	"sync"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

const (
	slotMagic     = "GPST"
	slotVersion   = uint8(0x01)
	slotBodySize  = 4 + 1 + 3 + 8 + 32 + 8 + 8 + 8 + 16 + 1 + 7 // 96 bytes
	slotTotalSize = slotBodySize + 4 + 32                       // 132 bytes (body + CRC32C + SHA-256)
	fileTotalSize = 2 * slotTotalSize                           // 264 bytes dual-slot
)

// FileStateStore is a local single-host crash-safe StateStore backed by exclusive file
// locking (flock/LockFileEx), alternating CRC32C+SHA-256 authenticated dual slots
// (GPST v0x01 fixed 264-byte layout: two 132-byte slots, slotTotalSize = 132,
// fileTotalSize = 264), and durable file + parent directory fsync (F_FULLFSYNC on
// Apple platforms).
//
// Lease TTL behavior: the GPST v0x01 264-byte dual-slot format persists only the
// fencing lease identifier and monotonic lease epoch; it does not persist ttl or
// wall-clock lease expiration timestamps across process restarts. AcquireLease
// validates ttl >= 0 and RenewLease validates ttl > 0, and exclusivity is enforced
// solely through monotonic fencing epochs.
//
// Operational boundary: FileStateStore is strictly for a single local host filesystem.
// VM snapshot rollback, volume backup restoration, or shared NFS/SMB mounts can rewind
// local files and cause catastrophic OTS key reuse; use a distributed CAS store or HSM
// in replicated or virtualized environments.
type FileStateStore struct {
	mu     sync.Mutex
	dir    string
	crcTab *crc32.Table
}

// NewFileStateStore opens or creates a local directory for FileStateStore state files.
func NewFileStateStore(dir string) (*FileStateStore, error) {
	if dir == "" {
		return nil, pqc.ErrInvalidInput
	}
	cleanDir := filepath.Clean(dir)
	if err := os.MkdirAll(cleanDir, 0o700); err != nil {
		return nil, err
	}
	return &FileStateStore{dir: cleanDir, crcTab: crc32.MakeTable(crc32.Castagnoli)}, nil
}

func (s *FileStateStore) validateCtx(ctx context.Context) error {
	if s == nil || s.dir == "" || s.crcTab == nil || ctx == nil {
		return pqc.ErrInvalidInput
	}
	return ctx.Err()
}

func (s *FileStateStore) statePath(keyID [32]byte) string {
	return filepath.Join(s.dir, hex.EncodeToString(keyID[:])+".state")
}

func (s *FileStateStore) createLockPath() string {
	return filepath.Join(s.dir, ".create.lock")
}

type slotRecord struct {
	seq   uint64
	keyID [32]byte
	st    statecore.RangeState
}

func encodeSlot(dst *[slotTotalSize]byte, rec slotRecord, crcTab *crc32.Table) {
	subtleext.ClearBytes(dst[:])
	copy(dst[0:4], slotMagic)
	dst[4] = slotVersion
	binary.LittleEndian.PutUint64(dst[8:16], rec.seq)
	copy(dst[16:48], rec.keyID[:])
	binary.LittleEndian.PutUint64(dst[48:56], rec.st.NextIndex)
	binary.LittleEndian.PutUint64(dst[56:64], rec.st.MaxIndex)
	binary.LittleEndian.PutUint64(dst[64:72], rec.st.LeaseEpoch)
	binary.LittleEndian.PutUint64(dst[72:80], rec.st.LeaseLo)
	binary.LittleEndian.PutUint64(dst[80:88], rec.st.LeaseHi)
	if rec.st.HasLease {
		dst[88] |= 1
	}
	if rec.st.Initialized {
		dst[88] |= 2
	}
	crc := crc32.Checksum(dst[:slotBodySize], crcTab)
	binary.LittleEndian.PutUint32(dst[slotBodySize:slotBodySize+4], crc)
	sum := sha256.Sum256(dst[:slotBodySize+4])
	copy(dst[slotBodySize+4:slotTotalSize], sum[:])
}

func decodeSlot(src []byte, expectKeyID [32]byte, crcTab *crc32.Table) (slotRecord, bool) {
	if len(src) != slotTotalSize || string(src[0:4]) != slotMagic || src[4] != slotVersion {
		return slotRecord{}, false
	}
	wantCRC := binary.LittleEndian.Uint32(src[slotBodySize : slotBodySize+4])
	if crc32.Checksum(src[:slotBodySize], crcTab) != wantCRC {
		return slotRecord{}, false
	}
	gotSum := sha256.Sum256(src[:slotBodySize+4])
	var storedSum [32]byte
	copy(storedSum[:], src[slotBodySize+4:slotTotalSize])
	if subtleext.Equal32(&gotSum, &storedSum) != 1 {
		return slotRecord{}, false
	}
	var keyID [32]byte
	copy(keyID[:], src[16:48])
	if subtleext.Equal32(&keyID, &expectKeyID) != 1 {
		return slotRecord{}, false
	}
	flags := src[88]
	st := statecore.RangeState{
		NextIndex:   binary.LittleEndian.Uint64(src[48:56]),
		MaxIndex:    binary.LittleEndian.Uint64(src[56:64]),
		LeaseEpoch:  binary.LittleEndian.Uint64(src[64:72]),
		LeaseLo:     binary.LittleEndian.Uint64(src[72:80]),
		LeaseHi:     binary.LittleEndian.Uint64(src[80:88]),
		HasLease:    flags&1 != 0,
		Initialized: flags&2 != 0,
	}
	if !statecore.ValidRangeState(st) {
		return slotRecord{}, false
	}
	return slotRecord{seq: binary.LittleEndian.Uint64(src[8:16]), keyID: keyID, st: st}, true
}

func (s *FileStateStore) readActiveSlot(f *os.File, keyID [32]byte) (rec slotRecord, activeSlot int, err error) {
	var buf [fileTotalSize]byte
	if _, err := f.ReadAt(buf[:], 0); err != nil && err != io.EOF {
		return slotRecord{}, -1, err
	}
	r0, ok0 := decodeSlot(buf[:slotTotalSize], keyID, s.crcTab)
	r1, ok1 := decodeSlot(buf[slotTotalSize:], keyID, s.crcTab)
	if !ok0 && !ok1 {
		return slotRecord{}, -1, fmt.Errorf("%w: corrupted dual-slot state", pqc.ErrStateNotFound)
	}
	if ok0 && (!ok1 || r0.seq >= r1.seq) {
		return r0, 0, nil
	}
	return r1, 1, nil
}

func (s *FileStateStore) writeNextSlot(f *os.File, nextSlot int, rec slotRecord) error {
	var raw [slotTotalSize]byte
	encodeSlot(&raw, rec, s.crcTab)
	off := int64(nextSlot) * slotTotalSize
	if _, err := f.WriteAt(raw[:], off); err != nil {
		return err
	}
	return syncFileDurable(f)
}

func (s *FileStateStore) withCreateLock(fn func() error) error {
	lf, err := os.OpenFile(s.createLockPath(), os.O_RDWR|os.O_CREATE, 0o600) // persistent directory-level creation lock
	if err != nil {
		return err
	}
	defer func() { _ = lf.Close() }()
	if err := lockFileExclusive(lf); err != nil {
		return err
	}
	defer func() { _ = unlockFile(lf) }()
	return fn()
}

func (s *FileStateStore) withLockedFile(keyID [32]byte, fn func(f *os.File) error) error {
	path := s.statePath(keyID)
	f, err := os.OpenFile(path, os.O_RDWR, 0o600) //nolint:gosec // state file derived from hex keyID
	if err != nil {
		if os.IsNotExist(err) {
			return pqc.ErrStateNotFound
		}
		return err
	}
	defer func() { _ = f.Close() }()
	if err := lockFileExclusive(f); err != nil {
		return err
	}
	defer func() { _ = unlockFile(f) }()
	return fn(f)
}

func (s *FileStateStore) writeTempStateFile(keyID [32]byte, st statecore.RangeState) (string, error) {
	var rnd [8]byte
	_, _ = rand.Read(rnd[:])
	tmpPath := filepath.Join(s.dir, ".tmp-"+hex.EncodeToString(rnd[:])+".state")
	f, err := os.OpenFile(tmpPath, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600) //nolint:gosec // random temp state file in store dir
	if err != nil {
		return "", err
	}
	var full [fileTotalSize]byte
	var slot0 [slotTotalSize]byte
	encodeSlot(&slot0, slotRecord{seq: 1, keyID: keyID, st: st}, s.crcTab)
	copy(full[:slotTotalSize], slot0[:])
	_, wErr := f.WriteAt(full[:], 0)
	sErr := syncFileDurable(f)
	cErr := f.Close()
	if wErr != nil || sErr != nil || cErr != nil {
		_ = os.Remove(tmpPath)
		if wErr != nil {
			return "", wErr
		}
		if sErr != nil {
			return "", sErr
		}
		return "", cErr
	}
	return tmpPath, nil
}

func (s *FileStateStore) createInitialStateFile(keyID [32]byte, st statecore.RangeState) error {
	tmpPath, err := s.writeTempStateFile(keyID, st)
	if err != nil {
		return err
	}
	defer func() { _ = os.Remove(tmpPath) }()
	if err := os.Link(tmpPath, s.statePath(keyID)); err != nil {
		if os.IsExist(err) {
			return pqc.ErrStateExists
		}
		return err
	}
	return syncDirectory(s.dir)
}

// Init creates a brand-new dual-slot state file atomically via temp+fsync+link, refusing duplicates.
func (s *FileStateStore) Init(ctx context.Context, keyID [32]byte, startIndex, maxIndex uint64) error {
	if err := s.validateCtx(ctx); err != nil {
		return err
	}
	st, ok := statecore.InitRangeState(startIndex, maxIndex)
	if !ok {
		return pqc.ErrInvalidInput
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.withCreateLock(func() error {
		return s.createInitialStateFile(keyID, st)
	})
}

// AcquireLease persists a new monotonic fencing lease epoch for keyID.
// It rejects negative ttl values; the GPST v0x01 264-byte dual-slot format does
// not persist ttl or lease expiry across process restarts.
func (s *FileStateStore) AcquireLease(ctx context.Context, keyID [32]byte, ttl time.Duration) (leaseID [16]byte, epoch uint64, err error) {
	if err := s.validateCtx(ctx); err != nil {
		return leaseID, 0, err
	}
	if ttl < 0 {
		return leaseID, 0, pqc.ErrInvalidInput
	}
	_, _ = rand.Read(leaseID[:])
	lo, hi := statecore.LeaseToPair(leaseID)

	s.mu.Lock()
	defer s.mu.Unlock()
	err = s.withLockedFile(keyID, func(f *os.File) error {
		rec, active, rErr := s.readActiveSlot(f, keyID)
		if rErr != nil {
			return rErr
		}
		nextSt, ep, ok := statecore.AcquireLeaseState(rec.st, lo, hi)
		if !ok {
			return pqc.ErrStateExhausted
		}
		if rec.seq == ^uint64(0) {
			return pqc.ErrStateExhausted
		}
		if wErr := s.writeNextSlot(f, 1-active, slotRecord{seq: rec.seq + 1, keyID: keyID, st: nextSt}); wErr != nil {
			return wErr
		}
		epoch = ep
		return nil
	})
	return leaseID, epoch, err
}

// RenewLease verifies leaseID matches the active fencing lease without fencing peer epochs.
// It requires ttl > 0; because the GPST v0x01 264-byte dual-slot format does not
// persist ttl or lease deadlines across restarts, renewal validates the active lease
// and returns its monotonic epoch.
func (s *FileStateStore) RenewLease(ctx context.Context, keyID [32]byte, leaseID [16]byte, ttl time.Duration) (epoch uint64, err error) {
	if err := s.validateCtx(ctx); err != nil {
		return 0, err
	}
	if ttl <= 0 {
		return 0, pqc.ErrInvalidInput
	}
	lo, hi := statecore.LeaseToPair(leaseID)

	s.mu.Lock()
	defer s.mu.Unlock()
	err = s.withLockedFile(keyID, func(f *os.File) error {
		rec, _, rErr := s.readActiveSlot(f, keyID)
		if rErr != nil {
			return rErr
		}
		if !statecore.LeaseMatches(rec.st, lo, hi) {
			return ErrInvalidLease
		}
		epoch = rec.st.LeaseEpoch
		return nil
	})
	return epoch, err
}

// Reserve validates leaseID and atomically persists nextIndex += count before returning.
func (s *FileStateStore) Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (Reservation, error) {
	if err := s.validateCtx(ctx); err != nil {
		return Reservation{}, err
	}
	lo, hi := statecore.LeaseToPair(leaseID)
	var out Reservation

	s.mu.Lock()
	defer s.mu.Unlock()
	err := s.withLockedFile(keyID, func(f *os.File) error {
		rec, active, rErr := s.readActiveSlot(f, keyID)
		if rErr != nil {
			return rErr
		}
		if !statecore.LeaseMatches(rec.st, lo, hi) {
			return ErrInvalidLease
		}
		nextSt, start, ep, ok := statecore.ReserveRangeState(rec.st, lo, hi, count)
		if !ok {
			return pqc.ErrStateExhausted
		}
		if rec.seq == ^uint64(0) {
			return pqc.ErrStateExhausted
		}
		if wErr := s.writeNextSlot(f, 1-active, slotRecord{seq: rec.seq + 1, keyID: keyID, st: nextSt}); wErr != nil {
			return wErr
		}
		out = Reservation{Start: start, Count: count, Epoch: ep}
		return nil
	})
	return out, err
}

// SplitRange shrinks parent maxIndex and persists the shrunk parent BEFORE creating the child
// state file, serialized across processes via .create.lock to prevent TOCTOU races.
//
//nolint:complexity // StateStore.SplitRange interface requires 5 parameters
func (s *FileStateStore) SplitRange(ctx context.Context, parentKeyID [32]byte, leaseID [16]byte, childKeyID [32]byte, splitCount uint64) (childStart, childMax uint64, err error) {
	if err := s.validateCtx(ctx); err != nil {
		return 0, 0, err
	}
	if subtleext.Equal32(&parentKeyID, &childKeyID) == 1 {
		return 0, 0, pqc.ErrInvalidInput
	}
	lo, hi := statecore.LeaseToPair(leaseID)

	s.mu.Lock()
	defer s.mu.Unlock()
	err = s.withCreateLock(func() error {
		if _, statErr := os.Stat(s.statePath(childKeyID)); statErr == nil {
			return pqc.ErrStateExists
		} else if !errors.Is(statErr, os.ErrNotExist) {
			return statErr
		}
		childSt, sErr := s.shrinkParentSlot(parentKeyID, lo, hi, splitCount)
		if sErr != nil {
			return sErr
		}
		if cErr := s.createInitialStateFile(childKeyID, childSt); cErr != nil {
			return cErr
		}
		childStart = childSt.NextIndex
		childMax = childSt.MaxIndex
		return nil
	})
	return childStart, childMax, err
}

func (s *FileStateStore) shrinkParentSlot(parentKeyID [32]byte, lo, hi, splitCount uint64) (statecore.RangeState, error) {
	var childSt statecore.RangeState
	err := s.withLockedFile(parentKeyID, func(f *os.File) error {
		rec, active, rErr := s.readActiveSlot(f, parentKeyID)
		if rErr != nil {
			return rErr
		}
		if !statecore.LeaseMatches(rec.st, lo, hi) {
			return ErrInvalidLease
		}
		newParent, ch, ok := statecore.SplitRangeState(rec.st, lo, hi, splitCount)
		if !ok {
			return pqc.ErrStateExhausted
		}
		if rec.seq == ^uint64(0) {
			return pqc.ErrStateExhausted
		}
		if wErr := s.writeNextSlot(f, 1-active, slotRecord{seq: rec.seq + 1, keyID: parentKeyID, st: newParent}); wErr != nil {
			return wErr
		}
		childSt = ch
		return nil
	})
	return childSt, err
}

// Current reads the active persisted (nextIndex, maxIndex) for keyID.
func (s *FileStateStore) Current(ctx context.Context, keyID [32]byte) (nextIndex, maxIndex uint64, err error) {
	if err := s.validateCtx(ctx); err != nil {
		return 0, 0, err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	err = s.withLockedFile(keyID, func(f *os.File) error {
		rec, _, rErr := s.readActiveSlot(f, keyID)
		if rErr != nil {
			return rErr
		}
		ni, mi, ok := statecore.CurrentRangeState(rec.st)
		if !ok {
			return pqc.ErrStateNotFound
		}
		nextIndex, maxIndex = ni, mi
		return nil
	})
	return nextIndex, maxIndex, err
}
