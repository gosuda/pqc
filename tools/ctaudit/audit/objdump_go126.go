//go:build !go1.27

package audit

// Go 1.26's go tool objdump x86asm table lacks VPBROADCASTW mem, ymm, causing stream
// desynchronization when disassembling AVX2 NTT assembly leaves. Go 1.27+ decodes them cleanly.
const go126ObjdumpVexBug = true
