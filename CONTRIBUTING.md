# Contributing to `gosuda.org/pqc`

Thank you for contributing to `gosuda.org/pqc`. Every contribution must preserve the library's constant-time, memory-safety, zeroization, module-isolation, and formal-verification guarantees.

## Development Prerequisites

- Go 1.26+ (Go 1.27 recommended for full stdlib `crypto/mldsa` and `crypto/hpke` interop tests)
- `gglint` (`v0.1.5+`) and `sloplint` (`v0.2.0+`) for strict static hygiene
- Optional formal-verification tools for local reproduction: Lean 4 (`lake`), `bitwuzla`, `z3`, `clang`, `proverif`

## Build and Test Standards

Always build and test with privacy flags and the default Go build cache:

```sh
make build
make test
make test-purego
make test-race
make ctaudit
make gobra
make proverif
```

All Go build commands must include `-trimpath -buildvcs=false -ldflags="-buildid="`.

## Module Boundaries

- `gosuda.org/pqc` (Tier 1 root) must never import `gosuda.org/pqc/conservative` or `gosuda.org/pqc/exp`, and its only `golang.org/x/crypto` import is `golang.org/x/crypto/chacha20poly1305`.
- `gosuda.org/pqc/conservative` (Tier 2) and `gosuda.org/pqc/exp` (Tier 3 / `v0`) must never import `gosuda.org/pqc/internal/*`.
- Production code must never import test helpers (`internal/kemtest`, `conservative/internal/kemtest`, `statefultest`, `exp/internal/sigtest`).
- Public packages must pass `ctaudit nopanic` (zero caller-reachable `panic(` calls outside annotated `crypto.Encapsulator.Encapsulate()` methods and `sign/mldsa/pack.go` internal BCE guards).

## Protocol and Kernel Codegen

Never hand-edit generated files. Update the declarative specs and regenerate:

```sh
make pqcgen
```

## Licensing

By contributing, you agree that your contributions are dual-licensed under **MIT OR Apache-2.0** (see `LICENSE-MIT` and `LICENSE-APACHE`).
