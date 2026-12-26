package cpu

import "golang.org/x/sys/cpu"

// Read-once hardware capability flags isolated from cryptographic packages.
//
// globals:allow-cpu-init
var (
	hasAVX2       bool
	hasAVX512     bool
	hasAESNI      bool
	hasARM64SHA3  bool
	hasARM64AES   bool
	hasARM64ASIMD bool
)

func init() {
	hasAVX2 = cpu.X86.HasAVX2
	hasAVX512 = cpu.X86.HasAVX512F && cpu.X86.HasAVX512BW && cpu.X86.HasAVX512VL
	hasAESNI = cpu.X86.HasAES
	hasARM64SHA3 = cpu.ARM64.HasSHA3
	hasARM64AES = cpu.ARM64.HasAES
	hasARM64ASIMD = cpu.ARM64.HasASIMD
}

// HasAVX2 reports whether x86 AVX2 instructions are available.
func HasAVX2() bool { return hasAVX2 }

// HasAVX512 reports whether x86 AVX-512 F/BW/VL instructions are available.
func HasAVX512() bool { return hasAVX512 }

// HasAESNI reports whether x86 AES-NI instructions are available.
func HasAESNI() bool { return hasAESNI }

// HasARM64SHA3 reports whether ARM64 SHA3 instructions are available.
func HasARM64SHA3() bool { return hasARM64SHA3 }

// HasARM64AES reports whether ARM64 AES instructions are available.
func HasARM64AES() bool { return hasARM64AES }

// HasARM64ASIMD reports whether ARM64 ASIMD instructions are available.
func HasARM64ASIMD() bool { return hasARM64ASIMD }
