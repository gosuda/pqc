package audit

import "go/ast"

func isSecretFieldType(expr ast.Expr) bool {
	if isStdlibOpaqueKeyField(expr) {
		return true
	}
	switch t := expr.(type) {
	case *ast.ArrayType:
		return isSecretElemType(t.Elt)
	case *ast.StarExpr:
		return isSecretPtrTarget(t.X)
	case *ast.Ident:
		switch t.Name {
		case "signatureKey", "expandedSK", "benesScratch", "State", "StreamState", "Cipher", "stdPrivateBackend",
			"basisFFT", "pendingRatchet", "transcriptState", "classicalEph", "PSK",
			"sendState", "recvState", "epochSlot", "segCipher", "inboundRatchet", "outboundRatchet":
			return true
		}
	case *ast.SelectorExpr:
		switch t.Sel.Name {
		case "PrivateKey", "SigningKey", "RecipientPrivateKey", "Key", "DeterministicKey",
			"Scalar", "State", "StreamState", "Cipher", "ChunkWriter", "ChunkReader", "PSK",
			"Decapsulator", "KEMDecapsulator", "Signer", "AEAD", "Sponge", "State4x", "Sponge4x":
			return true
		}
	}
	return false
}

func isSecretElemType(elt ast.Expr) bool {
	switch e := elt.(type) {
	case *ast.Ident:
		switch e.Name {
		case "byte", "uint8", "int8", "uint16", "int16", "uint32", "int32", "uint64", "int64":
			return true
		}
	case *ast.ArrayType:
		return isSecretElemType(e.Elt)
	case *ast.SelectorExpr:
		return e.Sel.Name == "KEMDecapsulator" || e.Sel.Name == "AEAD" || e.Sel.Name == "Uint64"
	}
	return false
}

var (
	secretLocalPtrTypes = map[string]bool{
		"hpkeCtx": true, "PrivateKey": true, "SigningKey": true, "RecipientPrivateKey": true,
		"Key": true, "DeterministicKey": true, "PSK": true,
		"Identity": true, "Handshake": true, "Session": true, "CookieGuard": true,
		"StreamState": true, "Cipher": true, "ChunkWriter": true, "ChunkReader": true,
		"stdPrivateBackend": true, "localKeyMaterial": true, "privateMaterial": true,
		"ldlTree": true, "basisFFT": true,
		"pendingRatchet": true, "transcriptState": true, "classicalEph": true, "Scalar": true,
		"sendState": true, "recvState": true, "epochSlot": true, "segCipher": true,
		"inboundRatchet": true, "outboundRatchet": true,
	}
	secretSelectorPtrTypes = map[string]bool{
		"PrivateKey": true, "SigningKey": true, "RecipientPrivateKey": true, "DeterministicKey": true,
		"Identity": true, "Handshake": true, "Session": true, "CookieGuard": true,
		"DecapsulationKey768": true, "DecapsulationKey1024": true,
		"StreamState": true, "ChunkWriter": true, "ChunkReader": true,
		"Cipher": true, "State": true, "PSK": true, "Sponge": true, "State4x": true, "Sponge4x": true,
		"Scalar": true,
	}
)

func isSecretPtrTarget(x ast.Expr) bool {
	switch t := x.(type) {
	case *ast.ArrayType:
		return isSecretElemType(t.Elt)
	case *ast.Ident:
		return secretLocalPtrTypes[t.Name]
	case *ast.SelectorExpr:
		return secretSelectorPtrTypes[t.Sel.Name]
	}
	return false
}
