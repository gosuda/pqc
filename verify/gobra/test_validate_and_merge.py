import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import validate_and_merge as vm

REPO_ROOT = Path(__file__).resolve().parents[2]


def _write_files(root: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


def _build_fixture_manifest(entrypoints: list[dict], extra_files: list[str] | None = None) -> dict:
    files = ["pkg/demo/core_verified.go"]
    if extra_files:
        files.extend(extra_files)
    return {
        "schema_version": 1,
        "generated_from": ["verify/gobra/shards/core.json"],
        "targets": [
            {
                "id": "demo_core",
                "pkg": f"{vm.MODULE_PATH}/pkg/demo",
                "shard": "core",
                "module": vm.MODULE_PATH,
                "include_dirs": [],
                "files": files,
                "stubs": [],
                "mirrors": [],
                "required_core_symbols": ["demoEntry"],
                "min_funcs": 1,
                "min_loops": 0,
                "entrypoints": entrypoints,
            }
        ],
    }


class TestValidateAndMergeLiveRepo(unittest.TestCase):
    def test_live_repo_passes_all_rules(self) -> None:
        manifest = vm.build_merged_manifest(REPO_ROOT)
        vm.validate_repo_invariants(REPO_ROOT)
        vm.validate_all_targets(REPO_ROOT, manifest, check_manifest_sync=True)


class TestRule1UnregisteredGobraCalls(unittest.TestCase):
    def _base_files(self) -> dict[str, str]:
        return {
            "pkg/demo/core_verified.go": """package demo

/*@
pure
decreases
@*/
func demoPure(x uint8) bool {
	return x < 4
}

/*@
requires true
ensures res == x
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}

/*@
requires true
ensures res == x
@*/
func demoInternalHelper(x uint8) (res uint8) {
	return x
}

type DemoBox struct {
	v uint8
}

/*@
requires true
ensures res == b.v
@*/
func (b DemoBox) demoMethod() (res uint8) {
	return b.v
}

/*@
requires true
ensures res == b.v
@*/
func (b DemoBox) ExportedMethod() (res uint8) {
	return b.v
}

/*@
requires true
ensures res == x
@*/
func ExportedUnreg(x uint8) (res uint8) {
	return x
}
""",
            "pkg/demo/wrapper.go": """package demo

func Wrapper(x uint8) uint8 {
	if !demoPure(x) {
		return 0
	}
	return demoEntry(x)
}
""",
        }

    def _default_entrypoints(self) -> list[dict]:
        return [
            {
                "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                "self_validates_scalars": True,
                "caller_preconds": [],
            }
        ]

    def test_registered_and_pure_calls_pass(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(root, self._base_files())
            manifest = _build_fixture_manifest(self._default_entrypoints())
            vm.validate_all_targets(root, manifest, check_manifest_sync=False)

    def test_unregistered_same_pkg_func_call_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            files = self._base_files()
            files["pkg/demo/wrapper.go"] = """package demo

func Wrapper(x uint8) uint8 {
	return demoInternalHelper(x)
}
"""
            _write_files(root, files)
            manifest = _build_fixture_manifest(self._default_entrypoints())
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("unregistered Gobra entrypoint", str(ctx.exception))
            self.assertIn("demoInternalHelper", str(ctx.exception))

    def test_unregistered_same_pkg_func_value_ref_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            files = self._base_files()
            files["pkg/demo/wrapper.go"] = """package demo

func Wrapper(x uint8) uint8 {
	fn := demoInternalHelper
	return fn(x)
}
"""
            _write_files(root, files)
            manifest = _build_fixture_manifest(self._default_entrypoints())
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("unregistered Gobra entrypoint", str(ctx.exception))
            self.assertIn("demoInternalHelper", str(ctx.exception))

    def test_unregistered_same_pkg_method_call_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            files = self._base_files()
            files["pkg/demo/wrapper.go"] = """package demo

func Wrapper(x uint8) uint8 {
	b := DemoBox{v: x}
	return b.demoMethod()
}
"""
            _write_files(root, files)
            manifest = _build_fixture_manifest(self._default_entrypoints())
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("unregistered Gobra entrypoint", str(ctx.exception))
            self.assertIn("demoMethod", str(ctx.exception))

    def test_unregistered_cross_pkg_exported_call_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            files = self._base_files()
            files["pkg/caller/caller.go"] = f"""package caller

import d "{vm.MODULE_PATH}/pkg/demo"

func Run(x uint8) uint8 {{
	return d.ExportedUnreg(x)
}}
"""
            _write_files(root, files)
            manifest = _build_fixture_manifest(self._default_entrypoints())
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("unregistered exported Gobra entrypoint", str(ctx.exception))
            self.assertIn("ExportedUnreg", str(ctx.exception))

    def test_unregistered_cross_pkg_exported_method_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            files = self._base_files()
            files["pkg/caller/caller.go"] = f"""package caller

import ( "{vm.MODULE_PATH}/pkg/demo" )

func Run(b demo.DemoBox) uint8 {{
	return b.ExportedMethod()
}}
"""
            _write_files(root, files)
            manifest = _build_fixture_manifest(self._default_entrypoints())
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("unregistered exported Gobra method", str(ctx.exception))
            self.assertIn("ExportedMethod", str(ctx.exception))

    def test_comment_and_string_mentions_do_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            files = self._base_files()
            files["pkg/demo/wrapper.go"] = """package demo

// demoInternalHelper(1) should not trigger inside a comment.
func Wrapper(x uint8) uint8 {
	_ = "demoInternalHelper(2)"
	return demoEntry(x)
}
"""
            _write_files(root, files)
            manifest = _build_fixture_manifest(self._default_entrypoints())
            vm.validate_all_targets(root, manifest, check_manifest_sync=False)


class TestRule2EntrypointRequires(unittest.TestCase):
    def test_trivial_unsigned_signed_array_and_covered_preconds_pass(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

const maxRows = 4

type row = [8]int32

type demoState struct {
	A, B uint8
	K    int
	M    [maxRows]row
}

/*@
requires 0 <= st.A && st.B <= 255
requires st.K == 2 || st.K == 3
requires 64 >= len(buf)
requires forall i int :: 0 <= i && i < len(buf) ==> acc(&buf[i], 1/2)
requires forall r int, c int :: 0 <= r && r < maxRows && 0 <= c && c < 8 ==> -2147483648 <= st.M[r][c] && st.M[r][c] <= 2147483647
ensures res == st.A
@*/
func demoEntry(st demoState, buf []byte) (res uint8) {
	return st.A
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": False,
                        "caller_preconds": [
                            {
                                "param": 0,
                                "field": "K",
                                "kind": "scalar_enum",
                                "values": [2, 3],
                            },
                            {"param": 1, "kind": "len_le", "max": 64},
                        ],
                    }
                ]
            )
            vm.validate_all_targets(root, manifest, check_manifest_sync=False)

    def test_narrower_signed_array_bound_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

const maxRows = 4

type row = [8]int32

type demoState struct {
	M [maxRows]row
}

/*@
requires forall r int, c int :: 0 <= r && r < maxRows && 0 <= c && c < 8 ==> -8380416 <= st.M[r][c] && st.M[r][c] <= 8380416
ensures res == 0
@*/
func demoEntry(st demoState) (res int) {
	return 0
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": True,
                        "caller_preconds": [],
                    }
                ]
            )
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))

    def test_forall_nontrivial_antecedent_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

/*@
pure
decreases
@*/
func customInv(x uint8) bool { return x < 3 }

/*@
requires forall i int :: customInv(x) && 0 <= i && i < len(buf) ==> acc(&buf[i], 1/2)
ensures res == x
@*/
func demoEntry(x uint8, buf []byte) (res uint8) {
	return x
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": True,
                        "caller_preconds": [],
                    }
                ]
            )
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))

    def test_forall_constant_slice_bound_and_indexed_acc_rejected(self) -> None:
        for req_line in (
            "requires forall i int :: 0 <= i && i < 256 ==> acc(&buf[i], 1/2)",
            "requires acc(&buf[5], 1/2)",
        ):
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                _write_files(
                    root,
                    {
                        "pkg/demo/core_verified.go": f"""package demo

/*@
{req_line}
ensures res == len(buf)
@*/
func demoEntry(buf []byte) (res int) {{
	return len(buf)
}}
""",
                    },
                )
                manifest = _build_fixture_manifest(
                    [
                        {
                            "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                            "self_validates_scalars": True,
                            "caller_preconds": [],
                        }
                    ]
                )
                with self.assertRaises(SystemExit) as ctx:
                    vm.validate_all_targets(root, manifest, check_manifest_sync=False)
                self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))

    def test_requires_tab_paren_multiline_sig_and_single_line_at_rejected(self) -> None:
        for src, want in (
            (
                """package demo

/*@
requires\tx < 10
ensures res == x
@*/
func demoEntry(
	x uint8,
) (res uint8) {
	return x
}
""",
                "uncovered non-trivial requires clause",
            ),
            (
                """package demo

/*@
requires(x < 10)
ensures res == x
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}
""",
                "uncovered non-trivial requires clause",
            ),
            (
                """package demo

//@ requires x < 10
/*@
requires true
ensures res == x
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}
""",
                "single-line //@ requires/preserves forbidden",
            ),
        ):
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                _write_files(root, {"pkg/demo/core_verified.go": src})
                manifest = _build_fixture_manifest(
                    [
                        {
                            "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                            "self_validates_scalars": True,
                            "caller_preconds": [],
                        }
                    ]
                )
                with self.assertRaises(SystemExit) as ctx:
                    vm.validate_all_targets(root, manifest, check_manifest_sync=False)
                self.assertIn(want, str(ctx.exception))

    def test_signed_nonnegative_without_caller_precond_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

/*@
requires 0 <= n
ensures res == n
@*/
func demoEntry(n int) (res int) {
	return n
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": True,
                        "caller_preconds": [],
                    }
                ]
            )
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))
            self.assertIn("0 <= n", str(ctx.exception))

    def test_multiline_uncovered_requires_with_blank_line_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

/*@
requires true &&

	x < 10
ensures res == x
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": True,
                        "caller_preconds": [],
                    }
                ]
            )
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))
            self.assertIn("x < 10", str(ctx.exception))

    def test_len_precond_mismatch_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

/*@
requires 32 == len(buf)
requires forall i int :: 0 <= i && i < len(buf) ==> acc(&buf[i], 1/2)
ensures res == len(buf)
@*/
func demoEntry(buf []byte) (res int) {
	return len(buf)
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": True,
                        "caller_preconds": [
                            {"param": 0, "kind": "len_eq", "len": 16}
                        ],
                    }
                ]
            )
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))
            self.assertIn("32 == len(buf)", str(ctx.exception))

    def test_unregistered_pure_with_requires_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_files(
                root,
                {
                    "pkg/demo/core_verified.go": """package demo

/*@
pure
requires x < 10
@*/
func constrainedPure(x uint8) bool {
	return x > 0
}

/*@
requires true
ensures res == x
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}
""",
                    "pkg/demo/wrapper.go": """package demo

func Wrapper(x uint8) bool {
	return constrainedPure(x)
}
""",
                },
            )
            manifest = _build_fixture_manifest(
                [
                    {
                        "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                        "self_validates_scalars": True,
                        "caller_preconds": [],
                    }
                ]
            )
            with self.assertRaises(SystemExit) as ctx:
                vm.validate_all_targets(root, manifest, check_manifest_sync=False)
            self.assertIn("unregistered Gobra entrypoint", str(ctx.exception))
            self.assertIn("constrainedPure", str(ctx.exception))

    def test_stacked_blocks_semicolon_and_ptr_field_acc_rejected(self) -> None:
        cases = [
            (
                "stacked",
                """package demo

/*@
requires x < 10
@*/
/*@
requires true
ensures res == x
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}
""",
                [],
                "x < 10",
            ),
            (
                "semicolon",
                """package demo

/*@
ensures res == x; requires x < 10
@*/
func demoEntry(x uint8) (res uint8) {
	return x
}
""",
                [],
                "x < 10",
            ),
            (
                "ptr_field_acc",
                """package demo

type box struct {
	Ptr *uint8
}

/*@
requires acc(b, 1/2) && acc(b.Ptr, 1/2)
ensures res == 0
@*/
func demoEntry(b *box) (res uint8) {
	return 0
}
""",
                [{"param": 0, "kind": "non_nil"}],
                "acc(b.Ptr, 1/2)",
            ),
        ]
        for label, src, preconds, want in cases:
            with self.subTest(label=label), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                _write_files(root, {"pkg/demo/core_verified.go": src})
                manifest = _build_fixture_manifest(
                    [
                        {
                            "symbol": f"{vm.MODULE_PATH}/pkg/demo.demoEntry",
                            "self_validates_scalars": True,
                            "caller_preconds": preconds,
                        }
                    ]
                )
                with self.assertRaises(SystemExit) as ctx:
                    vm.validate_all_targets(root, manifest, check_manifest_sync=False)
                self.assertIn("uncovered non-trivial requires clause", str(ctx.exception))
                self.assertIn(want, str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
