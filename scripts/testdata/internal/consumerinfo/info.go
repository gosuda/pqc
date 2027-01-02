// Package consumerinfo reports the executing binary's public build settings.
package consumerinfo

import (
	"crypto/fips140"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
)

// Current identifies the running consumer, not the compiler on the controller's PATH.
func Current() map[string]any {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return nil
	}
	pure := false
	for _, setting := range info.Settings {
		if setting.Key == "-tags" {
			tags := strings.FieldsFunc(setting.Value, func(r rune) bool { return r == ',' || r == ' ' })
			pure = slices.Contains(tags, "purego")
		}
	}
	return map[string]any{
		"go": info.GoVersion, "os": runtime.GOOS, "arch": runtime.GOARCH,
		"purego": pure, "fips": fips140.Enabled(),
	}
}
