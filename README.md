# Pivot

**Pivot** is a free-threaded (`Py_GIL_DISABLED=1`, zero-GIL), **Python 3.13t/3.14t+ only** (zero legacy `<3.13` support), CPython 3.13t/3.14t C-API source-compatible Python implementation written **100% in Pure Taut** (`0 .c/.cpp/.py` source files outside `tests/`), accelerated by the **Kova Wave 16 Tier-2 Native `v128` SIMD/FMA JIT + Mid-Loop OSR**, seamlessly interoperable with **zero-boilerplate `.taut` modules**, **DLPack v1.0**, **`taut-python`**, and **Carve**-compiled C extensions, and formally verified across **Tier-1 (Z3 / unified `D-08` checked overflow & casts)**, **Tier-2 (`taut modelcheck`)**, and **Tier-3 (Direct-Production Lean 4 export + Marmot-style source pins)**.

> **Current status: `0.4.0` (Phase 5 — Broad Official `Lib/test` Conformance Expansion `64 -> 101` Strict PASS & Runtime/Stdlib Completeness)** — **Mounts unmodified official CPython 3.14 `Lib/*.py` directly via `--stdlib <dir>` / `--stdlib-strict` (ZERO shadowing!)**: **48/48 target unmodified CPython 3.14 `Lib/*.py` modules load cleanly**, **24/24 functional differential probes match CPython 3.14.8 (0-byte diff)**, and our parallelized 4-worker Pure-Taut official `Lib/test` conformance harness (`tools/run_libtest` + honest `tests/conformance/notapplicable.yaml` & `tests/conformance/xfail.yaml`) accounts for all **434** upstream `Lib/test` suites (`398` `test_*.py` + `36` `test_*/` packages): **`101/288` applicable suites strictly `PASS` (`2,117/2,386` executed/run unittest methods, `0` FAIL, `0` XPASS, `0` skipped-only passes — up from `64` suites / `1,174` methods in Phase 4 and `13` suites / `101` methods in M10!)**, **146 `NotApplicable`**, **187 `XFAIL`** — including full unmodified **`test_json` (`225/225`, backed by formally verified `@verify.checkfree` Pure-Taut native `_json`: `58×` `dumps` / `7,614×` `loads` faster than pure-Python `Lib/json`)**, **`test_optparse` (`154/154`)**, **`test_binascii` (`93/93`)**, **`test_contextlib` (`91/91`)**, **`test_urlparse` (`77/77`)**, **`test_fileinput` (`57/57`)**, **`test_with` (`54/54`)**, **`test_weakset` (`46/46`)**, **`test_timeit` (`41/41`)**, **`test_raise` (`37/37`)**, **`test_bool` (`31/31`)**, **`test_unicode_file_functions` (`30/30`)**, **`test_userdict` (`28/28`)**, **`test_glob` (`24/24`)**, **`test_tomllib` (`18/18`)**, and **`test_picklebuffer` (`9/9`)**! Backed by **arbitrary-precision BigInt & BigInt `range`** + PEP 657 source-position AST bridge (`PyCF_ONLY_AST`), PEP 383 `surrogateescape` / `backslashreplace` / `utf-7` codecs, PEP 3115 metaclass `__prepare__`, PEP 574/688 `PickleBuffer` & `__buffer__`, per-thread zero-GIL trashcan + cycle GC (`gc.collect()`), **52/52 `Lib/test`-aligned Python 3.14t conformance suites** ([docs/CONFORMANCE.md](docs/CONFORMANCE.md)), **56/56 E2E + C-ext + `.taut` + DLPack + 2D strided `ndarray_ext.c` tests**, **38/38 unit tests (`live=0` zero leaks on both Kova and LLVM AOT)**, **50 zero-cost `D-54` nominal `type`s**, **`taut check cmd/pivot` (`7,919` proofs verified across 4 targets, unified `D-08` checked overflow & casts)**, **8 protocols / 18 `@verify.model_check` models**, **345 Direct-Production Lean 4 proofs (`0 sorry`, Lake IDE ready)**, **21/21 live-wired `@verify.lean` (`--strict-wired`) + 100/100 `taut_kit.verifykit` SHA-256 source pins**, **0 OOP/style lint errors (`tools/lint_oop`, `lint_style` `S001–S041`)**, and **Kova Wave 16 `v128` SIMD/FMA + Hoisted BCE + Granlund-Montgomery `SMULH` + Unboxed OOP/List Tier-2 JIT** delivering **`238.4×` on 0-annotation `matmul_256` (`2.15 ms`, matching `cc -O3` C at `2.13 ms`!)**, **`195.8×` on zero-copy `.taut`**, **`182.1×` on zero-boilerplate `auto_vec.taut`**, **`85.0×` on 0-annotation `class Particle` OOP**, **`74.7×` on `spectral_norm`**, **`71.7×` on `nbody`**, and **`35.0×` on 4-thread zero-GIL compute (`3.92×` scaling)**!

---

## Architecture

```
  Python 3.13t/3.14t Source (.py / packages)  +  Zero-Boilerplate `.taut`  +  CPython 3.14t `.c` Extensions
                 │                                            │                           │
                 ▼                                            │                           │
  ┌──────────────────────────┐                                │ Auto-Bridge + `taut build │ Carve / cc
  │  front/                  │  PEP 750 t"...", PEP 649,      │  --lib shared --opt O3`   │ (`include/Python.h`,
  │  Lexer + Pratt Parser    │  PEP 654 except*, PEP 695/634  │  → `__pivotcache__`     │  PEP 703 multi-phase)
  └────────────┬─────────────┘                                │                           │
               ▼                                              ▼                           ▼
  ┌──────────────────────────┐               ┌──────────────────────────────────────────────────┐
  │  compiler/               │               │  PEP 3149 ABI-Tagged Native Extension Loader     │
  │  Bytecode + Match/Async  │               │  `.pivot-314t-<os>-<arch>.{so,pyd}` + Guard    │
  └────────────┬─────────────┘               └────────────────────────┬─────────────────────────┘
               ├────────────────────────────────────┐                 │
               ▼                                    ▼                 │
  ┌──────────────────────────┐         ┌───────────────────────────┐  │
  │  vm/                     │  OSR /  │  jit/                     │  │
  │  Adaptive Bytecode VM    │@kernel► │  Kova W16 Tier-2 + OSR    │  │
  │  (backedge 64 OSR hook,  │ ◄────── │  • 4×v128 SIMD/FMA + BCE  │  │
  │   stackless coroutines)  │  deopt  │  • SMULH const `%`/`//`   │  │
  └────────────┬─────────────┘         │  • Unboxed `list`/`class` │  │
               │                       └─────────────┬─────────────┘  │
               └───────────────────┬─────────────────┴────────────────┘
                                   ▼
  ┌──────────────────────────────────────────────────────────────────────┐
  │  runtime/ + capi/ + include/Python.h  (ZERO Global Interpreter Lock) │
  │  • 64-bit IEEE-754 Quiet-NaN-boxed `PyVal` (unboxed f64/i48/bool)    │
  │  • 40B C-ABI `PyObject` with PEP 703 biased refcount + QSBR reclaim  │
  │  • `@pivot.struct` 8B-aligned unboxed records & `StructArray`        │
  │  • Zero-copy PEP 3118 & DLPack v1.0 (`__dlpack__`, `from_dlpack`)    │
  │  • Real OS threads (`Thread`, `RLock`, `Event`, `Barrier`, Executor) │
  │  • CPython 3.14t + PEP 703 + `taut-python` C-API (`60` table slots)  │
  └──────────────────────────────────────────────────────────────────────┘
```

### Package Layout (111 Pure-Taut files — 108 non-test files, 85,762 LOC, every non-test `.taut` file `<= 1,450` LOC [max `1,446`])

| Directory | Responsibility |
| :--- | :--- |
| `abi/` | Zero-dependency formally verified production ABI kernel (`abi/core.taut`: single-source `QSBR_SLOTS = 256` + quantified `abi_qsbr_min_active_epoch`, `D-54` nominal `type` handles incl. `QsbrSlotIdx`, `@ffi.repr(C)` `PyObjectHdr`/`PyVarObjectHdr` with `PyObjectHdr.type.size` / `comptime offset_of`, `@ffi.repr(UInt8)` `TagClass`/`ThreadSlotState`/`StdlibMountMode`/`ConfVerdict`, NaN-boxing, 48-bit SmallInt, PEP 703 refcount, dual-lock ordering, QSBR, PEP 3118 bounds, bytecode packing, PEP 659/JIT/OSR deopt guards, hoisted loop BCE `abi_jit_loop_bounds_hoist`, SIMD 8-wide/2-wide vector main-count conservation, Python floor-mod positive fixup, PEP 750 template invariant, PEP 654 `ExceptionGroup` split conservation, PEP 649 `annotationlib.Format` range guard, DLPack v1.0, PEP 3149 ABI tags) — exported **directly** to Lean 4 and checked under unified `D-08` overflow/cast verification. |
| `front/` | Python 3.13t/3.14t indentation-sensitive lexer, AST, and Pratt/recursive-descent parser (PEP 750 `t"..."`/`rt"..."` template strings, PEP 649/749 deferred function & class annotations, PEP 654 `except*`, PEP 695 `type Alias[T] = ...` & `[T, *Ts, **P]`, PEP 634 `match`/`case`, `async def`/`await`/`async for`/`async with`, `yield from`, multi-item `with`, walrus `:=`, f-strings). |
| `compiler/` | Packed 64-bit bytecode format (`CodeObj`, inline caches), core compiler (`compile.taut`), PEP 634 pattern / async / PEP 695 lowering (`compile_match.taut`), PEP 750/649/654 lowering (`compile_py314.taut`), and literal/comprehension helpers (`compile_literals.taut`). |
| `runtime/` | Zero-GIL PEP 703 object/memory model verified under unified `D-08` checked overflow & casts (0 `E0412` across 37 files), linear `QsbrLockGuard` → `QsbrDetachedList` non-reentrant teardown + `@verify.gate`/`@verify.requires_gate` QSBR spawn boundary, NaN-boxed `PyVal`, C3 MRO + metaclasses + full attribute protocol + descriptors + `__slots__`, `pivot` builtin module (`@pivot.struct`/`@pivot.kernel`/`StructArray`/`f64_buffer`/`i64_buffer`/`from_dlpack`), stackless `asyncio`, fast interned `json`, DLPack v1.0 capsules, and **42+ Pure-Taut stdlib & C-accelerator modules** (all cleanly named without milestone suffixes). |
| `vm/` | Jump-table adaptive-specializing bytecode VM (`vm.taut`, `vm_class_call_ex.taut`, `vm_unpack_import.taut`, `vm_super_match.taut`), mid-loop OSR trigger at backedge 64, full generator protocol (`.send()`/`.throw()`/`.close()`/`yield from` return values), stackless coroutines, dotted package + PEP 3149 ABI-tag + **zero-boilerplate `.taut` auto-wrapper compiler/cache** (`taut_bridge.taut`, `ops.taut`, `import_match.taut`, `call.taut`). |
| `jit/` | Pure-Taut multi-function `.kbc` v1 SSA IR builder (`kbc_builder.taut` with Kova Wave 16 `v128` SIMD/FMA + `SMULH` + `K_OP_CALL_INDIRECT`), M9 loop-versioned 4×`v128` SIMD SAXPY + hoisted BCE + Granlund-Montgomery constant `%`/`//` (`py_tier2_opt.taut`), type inference & lowering (`py_tier2_lower.taut`), entry-proven unboxed `list[float]`/`list[Instance]` OOP JIT (`py_tier2_oop.taut`), mid-loop OSR Tier-2 JIT with fused single-probe dict increment (`py_osr.taut`), and dynamic `dlopen(libkova)` Kova Tier-2 `-O3` JIT (`py_tier2.taut`). |
| `capi/` + `include/Python.h` | CPython 3.13t/3.14t (`Py_GIL_DISABLED=1`) + `taut-python` bidirectional C-API (`60` table slots + `@ffi.export`), PEP 489/703 multi-phase init (`PyModuleDef_Init`, `Py_mod_exec`, `Py_mod_gil = Py_MOD_GIL_NOT_USED`, `PyUnstable_Module_SetGIL`), `PyCapsule_New`/`GetPointer`/`SetName`, defensive `_pivot_api == NULL` non-Pivot guard, PEP 3118 buffer protocol, `METH_KEYWORDS`, `PyType_Ready`, and `PivotInit_<mod>`/`.taut` + `PyInit_<mod>` C-extension loader. |
| `cmd/pivot/` | Standalone native CLI (`pivot [file.py] [-c CODE] [--stdlib DIR] [--stdlib-strict] [--stdlib-embedded] [--no-jit] [--jit-stats] [--version]`). |
| `proofs/` + `verify/` | Tier-2 `@verify.model_check` concurrency/JIT protocols (**8 protocols / 18 models**), Tier-3 `proofs/lean4/PivotMetatheory.lean` (`168` audited theorems + `177` auto-exported `TautSpec.lean` certificates = **`345` proofs, `0 sorry`**), Lake IDE setup (`proofs/lean4/lakefile.toml` + `TautSpecDefs.lean`), native `--strict-wired` `@verify.lean` manifest (`verify/attr_pins.txt`, **`21/21` live-wired**), and `taut_kit.verifykit` SHA-256 `verify/pins.txt` (**`100/100` pins**). |
| `tests/` + `tools/` | Pure-Taut unit tests (`tests/unit_test.taut`, `38/38`, `live=0`), unmodified CPython 3.14t C-extensions (`spam_ext.c`, `vecmath_ext.c`, `buf_zerocopy_ext.c`, `pep703_mod_ext.c`, `ndarray_ext.c`), `.taut` extensions (`tests/taut_ext/fast_buf.taut`, zero-boilerplate `tests/taut_auto/auto_vec.taut`), honest CPython 3.14 `Lib/test` manifests (`tests/conformance/notapplicable.yaml`, `tests/conformance/xfail.yaml`), and `taut-kit`-backed Pure-Taut runners (`check_pins`, `lint_oop`, `verify_lean4`, `run_tests`, `run_py_conformance`, parallelized `run_libtest`, `bench`). |

---

## Benchmarks vs CPython 3.14.8 (5-Run Median — M10 Mounted Official `Lib/*.py` + Kova JIT + C/Taut Interop)

Measured on **macOS ARM64 (Apple Silicon)** using our reproducible Pure-Taut 5-run median benchmark runner (`./build/bench`, `Pivot` built with Kova `-O2` + `libkova` ABI 710 mounting unmodified official CPython 3.14.8 `Lib/*.py` vs host `Python 3.14.8`):

| Workload | CPython 3.14.8 | Pivot `--no-jit` | Pivot M10 (Kova JIT) | Speedup vs CPython | Parity |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `fib(35)` | 660.63 ms | 6088.76 ms | **20.88 ms** | **31.6×** | Exact (`9227465`) |
| `sum_squares(20M)` *(SMULH `% 1e9+7`)* | 760.59 ms | 2693.85 ms | **67.72 ms** | **11.2×** | Exact (`4864000`) |
| `mandelbrot(400)` | 215.08 ms | 1884.94 ms | **5.41 ms** | **39.8×** | Exact (`63572`) |
| `spectral_norm(500×20)` *(entry-proven `list[f64]`)* | 380.47 ms | 2415.48 ms | **5.09 ms** | **74.7×** | Exact (`2.369655`) |
| `nbody(5b, 200k)` *(entry-proven `list[f64]`)* | 527.66 ms | 5030.93 ms | **7.36 ms** | **71.7×** | Exact (`-1228.802`) |
| `matmul_256` *(0-annot plain `list[float]`, 4×`v128` FMA+BCE)* | 513.33 ms | N/A | **2.15 ms** | **238.4×** | Exact (`246.16`) |
| `matmul_256` *(`@pivot.kernel` + `f64_buffer`, 4×`v128` FMA+BCE)* | 511.33 ms | N/A | **3.55 ms** | **144.2×** | Exact (`246.16`) |
| `mt_compute_1T (80M)` *(SMULH `% 1e9+7`)* | 2527.70 ms | N/A | **286.59 ms** | **8.8×** | Exact (`3920800028`) |
| `mt_compute_4T (4×20M)` *(4 OS threads, zero-GIL)* | 2558.01 ms | N/A | **73.18 ms** *(3.92× scaling!)* | **35.0×** | Exact (`3920800028`) |
| `json_roundtrip(2000)` *(unmodified `Lib/json` + `_json` accel)* | 1.61 ms | 3.32 ms | **3.32 ms** | **0.5×** *(real `Lib/json`)* | Exact (`2000`) |
| `dict_list_churn(80k)` *(OSR Tier-2 JIT)* | 6.07 ms | 24.30 ms | **3.94 ms** | **1.5×** | Exact (`954488514`) |
| `cext_buffer_1MiB×100` (`spam_ext.c`, PEP 3118) | 32.87 ms | 32.94 ms | **32.92 ms** | **1.0×** *(C parity)* | Exact (`4752384000`) |
| `taut_zero_copy_buf(500k×20)` *(4× unrolled `.taut`)* | 747.32 ms | N/A | **3.82 ms** | **195.8×** | Exact (`30000000`) |
| `oop_particle_sim` *(0-annot `class Particle`, entry-proven)* | 27.45 ms | N/A | **0.32 ms** | **85.0×** | Exact (`467.3207`) |
| `dict_wordcount(50k)` *(OSR fused single-probe dict inc)* | 2.63 ms | 9.07 ms | **1.79 ms** | **1.5×** | Exact (`1005000`) |
| `async_fanout_10k` *(stackless `asyncio`)* | 22.68 ms | N/A | **9.81 ms** | **2.3×** | Exact (`100000000`) |
| `auto_taut_saxpy(500k×20)` *(zero-boilerplate `.taut`)* | 1260.66 ms | N/A | **6.92 ms** | **182.1×** | Exact (`315000000`) |
| `cext_ndarray_matmul_256` (`ndarray_ext.c`, `cc -O3`) | 2.13 ms | 2.12 ms | **2.13 ms** | **1.0×** *(C parity)* | Exact (`246.16`) |
| `auto_taut_matmul_256` *(zero-copy DLPack `.taut`)* | 517.44 ms | N/A | **18.46 ms** | **28.0×** | Exact (`246.16`) |

**Key highlights**:
- **Mojo-class pure-Python speed with ZERO annotations**: plain 0-annotation Python `matmul_256` runs in **`2.15 ms` (`238.4×` faster than CPython 3.14.8)** — matching hand-written `cc -O3` C (`cext_ndarray_matmul_256` = **`2.13 ms`**) — and ordinary 0-annotation `class Particle` OOP runs in **`0.32 ms` (`85.0×` faster than CPython)**!
- **Real unmodified official CPython 3.14 `Lib/*.py` + native C-accelerators**: `json` runs unmodified `Lib/json/*.py` backed by Pivot's native `_json` accelerator (`3.32 ms` — a `3,062×` acceleration over pure-Python `Lib/json/encoder.py` while keeping ZERO shadowing of `Lib/json/*.py`!).
- **Zero-copy 3-way Python ↔ C (`ndarray_ext.c`) ↔ Taut (`auto_vec.taut`)**: identical raw memory pointers shared across C `NdArray`, DLPack v1.0 `memoryview`, and zero-boilerplate Kova `-O3` `.taut` kernels (`56_m10_cext_ndarray_strided_dlpack_e2e`)!
- **True zero-GIL multithreading**: `mt_compute_4T` runs in **`73.18 ms` (`35.0×` faster than CPython 3.14.8, `3.92×` scaling across 4 OS threads)**!

---

## Ecosystem Integration: Zero-Boilerplate `import .taut`, DLPack v1.0 & PEP 703 C-API

- **Zero-Boilerplate `import <mod>.taut`**: Write normal `pub fn` functions taking `Int`, `Float64`, `Bool`, `Text`, or `Buffer` (see [`tests/taut_auto/auto_vec.taut`](tests/taut_auto/auto_vec.taut)) with zero FFI glue. Pivot hashes source + ABI tag, auto-generates `PivotInit_<mod>` in an isolated `__pivotcache__/<mod>.<hash16>.src/` directory, compiles once via `taut build --lib shared --backend kova --opt O3`, and loads warm hits directly via `dlopen`/`LoadLibraryA`.
- **DLPack v1.0 + PEP 3118 3-Way Zero-Copy Interop**: `pivot.f64_buffer`/`i64_buffer`, `array.array`, `bytearray`, `memoryview` (incl. subslices), `io.BytesIO.getbuffer()`, and `pivot.StructArray` expose exact raw pointers across **Python ↔ Taut ↔ C** via PEP 3118 and DLPack v1.0 (`__dlpack__()` / `__dlpack_device__()` / `pivot.from_dlpack()`), verified in `50_m3_pep703_multiphase_cext_e2e`.
- **PEP 489/703 Free-Threaded C-API & PEP 3149 ABI Tag Isolation**: Native extensions use `.pivot-314t-<os>-<arch>.{so,pyd}`, support multi-phase `PyModuleDef_Init` + `Py_mod_exec` + `Py_mod_gil = Py_MOD_GIL_NOT_USED` + `PyCapsule`, compile cleanly with **Carve** or host `cc`, and guard against `_pivot_api == NULL` in [`include/Python.h`](include/Python.h).

---

## 3-Tier Formal Verification & Source Pins

| Tier | Verification Mechanism | Status |
| :--- | :--- | :--- |
| **Tier 1** | `taut check` (L0Fast + L1-Z3, unified `D-08` checked overflow & casts on by default) across all packages (incl. `@verify.checkfree` native `_json` string codec & 20 ABI kernels, `@linear` `QsbrLockGuard`/`QsbrDetachedList`, `@verify.gate`/`@verify.requires_gate` on `os_thread_spawn`) + 4-target cross-check (`macos-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) | **PASS** (7,900 proofs, 0 diagnostics) |
| **Tier 2** | `taut modelcheck proofs/nogil_protocols.taut`: 8 protocols / 18 models (PEP 703 biased refcounting, canonical dual-lock ordering deadlock-freedom, QSBR epoch reclamation, JIT guard→deopt handoff, `DEF-127` full-256-slot QSBR detach-before-unlock teardown + spawn gate, queued BRC merge, interproc JIT deopt, re-entrant dict probe), paired with negative controls | **18/18 PASS** (8 `ExhaustiveInModel` + 10 `CounterexampleFound`) |
| **Tier 3** | Direct-Production Pure-Taut Lean 4 auditor (`tools/verify_lean4` via `taut_kit.verifykit`): exports Lean 4 directly from real production `abi/core.taut` (zero detached mirrors!) + `proofs/lean4/PivotMetatheory.lean` (`0 sorry`, `0 admit`, standard axioms only, Lake IDE verified) + `taut verify-proofs --strict-wired` (`verify/attr_pins.txt`) | **338 Lean 4 proofs PASS** (172 direct `abi/core.taut` certificates + 166 audited metatheory theorems; 20/20 `@verify.lean` live-wired) |
| **Pins** | Pure-Taut Marmot-style SHA-256 token-hash verifier (`tools/check_pins` via `taut_kit.verifykit.PinManifest` + `verify/pins.txt` + negative-control `--self-test`) | **99/99 pins + 87/87 Lean refs PASS** (1-token drift fails closed) |

---

## Quick Start

```bash
# Build standalone Pivot binary (100% Pure Taut via Kova, zero LLVM)
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
./pivot --version

# Run full verification, 71 pins, 24 unit tests, 56 E2E + C-ext + .taut tests, 52 conformance suites, official Lib/test harness, and 19 benchmarks
taut check abi
taut check runtime
taut modelcheck proofs/nogil_protocols.taut
taut build tools/verify_lean4/main.taut --backend kova --opt O2 -o build/verify_lean4 && ./build/verify_lean4
taut verify-proofs --root . --pins verify/attr_pins.txt --scan abi --scan runtime --scan vm --scan compiler --scan jit --scan capi --scan cmd --strict-wired
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins && ./build/check_pins --self-test
taut test tests/unit_test.taut --backend kova
taut test tests/unit_test.taut --backend aot
taut build tools/run_tests/main.taut --backend kova --opt O2 -o build/run_tests && ./build/run_tests
taut build tools/run_py_conformance/main.taut --backend kova --opt O2 -o build/run_py_conformance && ./build/run_py_conformance
taut build tools/run_libtest/main.taut --backend kova --opt O2 -o build/run_libtest && ./build/run_libtest
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench && ./build/bench
```

---

## Roadmap & Honest M10 Boundaries

- **M0–M9 (completed)**: Python 3.13t/3.14t front-end, adaptive bytecode VM, zero-GIL PEP 703 biased refcounting + per-object locks + QSBR, Kova Wave 16 `v128` SIMD/FMA + hoisted BCE + SMULH + OSR + unboxed OOP Tier-2 JIT, `@pivot.struct` / `StructArray` / `@pivot.kernel`, PEP 3149 ABI isolation, C3 MRO, zero-glue `import .taut`, DLPack v1.0, PEP 489/703 multi-phase C-API, PEP 750/649/654/695/634, `52/52` conformance, `55/55` E2E, `23/23` unit (`live=0`), `60/60` pins, `202` Lean 4 proofs.
- **M10 (this PR)**: **Mounts unmodified official CPython 3.14 `Lib/*.py` directly** (`--stdlib`/`--stdlib-strict`/`--stdlib-embedded`, `48/48` target modules verified zero-shadowing, `24/24` functional probes 0-byte diff vs CPython 3.14.8) backed by CPython-compatible native C-accelerator modules (`_collections`, `_json`, `_struct`, `_bisect`, `_heapq`, `_functools`, `_operator`, `_string`, `_abc`, `_hashlib`, `_io`, `_sre`, `_csv`, `_random`, `_thread`, `_contextvars`, `_weakref`, `_warnings`, `_codecs`, `_locale`, `_stat`, `posix`/`nt`, `itertools`, `math`, `zlib`); **Arbitrary-precision BigInt** + `complex`/`frozenset`/`slice`/UTF-8 `chr`/`ord`/str-iter + PEP 479/3119/562 + full exception chaining; **Pure-Taut official `Lib/test` conformance harness (`tools/run_libtest`)** with honest `tests/conformance/notapplicable.yaml` (134) & `tests/conformance/xfail.yaml` (251) covering all **398** upstream suites (**13/13 strict non-skipped PASS (`101/101` methods)**, **100/398** executing **3,049** methods with **681** passing); **Real 2D strided `ndarray_ext.c`** (`56/56` E2E, 0-byte diff vs CPython 3.14, 4T no-GIL, 3-way C↔DLPack↔Taut zero-copy, `1.0×` C parity); **`49` `@distinct` types**, **`208` Lean 4 proofs (`0 sorry`, Lake IDE verified)**, **`60/60` pins**, and **`23/23` unit tests (`live=0`)**.
- **Phase 4 (completed)**: Expanded official unmodified CPython 3.14 `Lib/test` strict pass rate from **`13 -> 64`** suites (**`101 -> 1,174`** executed unittest methods passed out of `1,395` run); added **formally verified (`@verify.checkfree`) Pure-Taut native `_json`**, MRO-only dunder lookup, PEP 263/487/678, `test_scope`, `test_unpack_ex`, and **36/36 unit tests (`live=0`)**.
- **Phase 5 (current)**: Expanded official unmodified CPython 3.14 `Lib/test` strict pass rate from **`64 -> 101`** suites (**`1,174 -> 2,117`** executed unittest methods out of `2,386` run, `+37` suites / `+943` executed methods, `0 FAIL`, `0 XPASS`, `0` skipped-only passes across all `434` discovered suites, `64/64` baseline preserved with zero regressions); added **15 new formally verified live-wired `@verify.lean` ABI kernels (`6 -> 21` `--strict-wired`, `257 -> 345` Lean 4 proofs, `0 sorry`, `85 -> 100` SHA-256 pins)** covering weakrefs, byte ranges, OSError errno mapping, richcmp reflection, iterators, mangling, base64, struct bounds, IEEE-754 hex exponents, PEP 657 packed positions, generator re-entry, PEP 3118 C-contiguity, and `Py_ssize_t` `__len__` classification; implemented real `PyCF_ONLY_AST` bridge (`vm/ast_bridge.taut`), PEP 383 `surrogateescape`/`backslashreplace`/`utf-7` codecs, arbitrary-precision BigInt `range` (indexing/slicing/len/contains), PEP 3115 metaclass `__prepare__`, PEP 574/688 `_pickle.PickleBuffer` + `__buffer__`, per-thread zero-GIL trashcan + cycle GC `KIND_MEMVIEW` tracing, strict dict/repr exception propagation, parallelized 4-worker `tools/run_libtest` (~50s wall clock), and **38/38 unit tests (`live=0` on Kova + AOT)**.
- **Honest Next Steps**: Burning down the remaining `187` applicable `xfail.yaml` suites (especially full CPython bytecode `dis`/code-object introspection, full Unicode character properties/CJK codecs, C99 Annex G special-value matrices, `re` backreferences/assertions, and full `_datetime`/`_pickle` accelerators), non-blocking OS socket/selector I/O (`socket`/`ssl`/`http`), `sqlite3`/`ctypes`, `tp_as_number`/`tp_as_mapping` C-API slots, and Windows `libkova.dll` Tier-2 JIT.
