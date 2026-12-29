package emit

import "go/token"

func binarySliceGetHelper(order, method string) (string, bool) {
	prefix := "sGetLE"
	if order == "BigEndian" {
		prefix = "sGetBE"
	}
	switch method {
	case "Uint16":
		return prefix + "16", true
	case "Uint32":
		return prefix + "32", true
	case "Uint64":
		return prefix + "64", true
	default:
		return "", false
	}
}

func binarySlicePutHelper(order, method string) (string, bool) {
	prefix := "sPutLE"
	if order == "BigEndian" {
		prefix = "sPutBE"
	}
	switch method {
	case "PutUint16":
		return prefix + "16", true
	case "PutUint32":
		return prefix + "32", true
	case "PutUint64":
		return prefix + "64", true
	default:
		return "", false
	}
}

func bitsUnaryHelper(name string) string {
	switch name {
	case "LeadingZeros32":
		return "leadingZeros32"
	case "LeadingZeros64":
		return "leadingZeros64"
	case "TrailingZeros32":
		return "trailingZeros32"
	case "TrailingZeros64":
		return "trailingZeros64"
	case "OnesCount32":
		return "onesCount32"
	default:
		return "onesCount64"
	}
}

var bitNotMap = map[string]string{
	"UInt8":  "bitNotU8",
	"UInt16": "bitNotU16",
	"UInt32": "bitNotU32",
	"UInt64": "bitNotU64",
	"Int8":   "bitNotI8",
	"Int16":  "bitNotI16",
	"Int32":  "bitNotI32",
	"Int64":  "bitNotI64",
}

func bitNotHelper(lt string) string {
	if h, ok := bitNotMap[lt]; ok {
		return h
	}
	return "bitNotI64"
}

var andNotMap = map[string]string{
	"UInt8":  "andNotU8",
	"UInt16": "andNotU16",
	"UInt32": "andNotU32",
	"UInt64": "andNotU64",
	"Int8":   "andNotI8",
	"Int16":  "andNotI16",
	"Int32":  "andNotI32",
	"Int64":  "andNotI64",
}

func andNotHelper(lt string) string {
	if h, ok := andNotMap[lt]; ok {
		return h
	}
	return "andNotI64"
}

func shiftHelper(lt string, op token.Token) string {
	if op == token.SHL {
		return shlHelper(lt)
	}
	return shrHelper(lt)
}

var shlMap = map[string]string{
	"UInt8":  "shlU8",
	"UInt16": "shlU16",
	"UInt32": "shlU32",
	"UInt64": "shlU64",
	"Int8":   "shlI8",
	"Int16":  "shlI16",
	"Int32":  "shlI32",
	"Int64":  "shlI64",
}

func shlHelper(lt string) string {
	if h, ok := shlMap[lt]; ok {
		return h
	}
	return "shlI64"
}

var shrMap = map[string]string{
	"UInt8":  "shrU8",
	"UInt16": "shrU16",
	"UInt32": "shrU32",
	"UInt64": "shrU64",
	"Int8":   "sarI8",
	"Int16":  "sarI16",
	"Int32":  "sarI32",
	"Int64":  "sarI64",
}

func shrHelper(lt string) string {
	if h, ok := shrMap[lt]; ok {
		return h
	}
	return "sarI64"
}

func divRemHelper(lt string, isDiv bool) string {
	prefix := "rem"
	if isDiv {
		prefix = "div"
	}
	switch lt {
	case "UInt8":
		return prefix + "U8"
	case "UInt16":
		return prefix + "U16"
	case "UInt32":
		return prefix + "U32"
	case "UInt64":
		return prefix + "U64"
	case "Int32":
		return prefix + "I32"
	case "Int64":
		return prefix + "I64"
	default:
		return prefix + "Int"
	}
}
