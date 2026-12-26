package statecore

import (
	"encoding/binary"
	"os"
)

// ForkDetected reports whether the current process PID differs from createdPID.
func ForkDetected(createdPID int64) bool {
	return int64(os.Getpid()) != createdPID
}

// LeaseToPair unpacks a 16-byte lease identifier into two uint64 halves for reservation_core.
func LeaseToPair(leaseID [16]byte) (lo, hi uint64) {
	return binary.LittleEndian.Uint64(leaseID[:8]), binary.LittleEndian.Uint64(leaseID[8:])
}
