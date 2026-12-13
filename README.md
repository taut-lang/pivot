# Spindle

**Spindle** is a free-threaded (`Py_GIL_DISABLED=1`, zero-GIL), **Python 3.13t/3.14t+ only** (zero legacy `<3.13` support), CPython 3.13t/3.14t C-API source-compatible Python implementation written **100% in Pure Taut** (`0 .c/.cpp/.py` source files outside `tests/`), accelerated by the **Kova Tier-2 Native JIT**, seamlessly interoperable with **`.taut` modules**, **`taut-python`**, and **Anvil**-compiled C extensions, and formally verified across **Tier-1 (Z3 / `--strict-overflow`)**, **Tier-2 (`taut modelcheck`)**, and **Tier-3 (Direct-Production Lean 4 export + Marmot-style source pins)**.

> **Current status: M2 (`0.2.0`)** — Automatic 0-annotation Tier-2 Kova JIT widening (unboxed `list[float]`/`list[int]`/`array('d'|'q')`/`bytearray`/`memoryview`, `min`/`max`/`abs`/`math.*`, `** 2`/`** 0.5`, negative-step `range`, and **direct intra-module multi-function JIT-to-JIT calls with Kova `-O3` inlining**), optional **`@spindle.struct` / `StructArray` / `@spindle.kernel`**, **zero-glue `import <mod>.taut`** with content-addressed `__spindlecache__` + zero-copy PEP 3118 buffers, full PEP 634 `match`/`case`, `async`/`await`/`async for`/`async with` + `asyncio`, `yield from`, multi-item `with` + suppression, custom descriptors + `__slots__` + `__init_subclass__`, Pure-Taut `dataclasses`/`enum`/`contextlib`/`io`/`random`/`concurrent.futures`/`threading.{Event,Barrier,RLock}`, **18/18 `Lib/test`-aligned conformance suites** (`docs/CONFORMANCE.md`), **43/43 E2E + C-ext + `.taut` tests**, and **136 Direct-Production Lean 4 proofs** (`0 sorry`). See [docs/CONFORMANCE.md](docs/CONFORMANCE.md) and [Roadmap & Honest M2 Boundaries](#roadmap--honest-m2-boundaries).

---

## Architecture

```
  Python 3.13t/3.14t Source (.py / packages)  +  Zero-Glue `.taut` Modules  +  CPython 3.14t `.c` Extensions
                 │                                            │                           │
                 ▼                                            │                           │
  ┌──────────────────────────┐                                │ `taut build --lib shared  │ Anvil / cc
  │  front/                  │  INDENT/DEDENT lexer, f-strings,│  --backend kova --opt O3` │ (`include/Python.h`)
  │  Lexer + Pratt Parser    │  PEP 634 match/case, async/await│  → `__spindlecache__`     │
  └────────────┬─────────────┘                                │                           │
               ▼                                              ▼                           ▼
  ┌──────────────────────────┐               ┌──────────────────────────────────────────────────┐
  │  compiler/               │               │  PEP 3149 ABI-Tagged Native Extension Loader     │
  │  Bytecode + Match/Async  │               │  `.spindle-314t-<os>-<arch>.{so,pyd}` + Guard    │
  └────────────┬─────────────┘               └────────────────────────┬─────────────────────────┘
               ├────────────────────────────────────┐                 │
               ▼                                    ▼                 │
  ┌──────────────────────────┐         ┌───────────────────────────┐  │
  │  vm/                     │  hot /  │  jit/                     │  │
  │  Adaptive Bytecode VM    │@kernel► │  Kova Tier-2 Multi-Fn JIT │  │
  │  (`OP_ADD_INT`,          │ ◄────── │  `dlopen(libkova)` `.kbc` │  │
  │   `OP_FOR_ITER_RANGE`)   │  deopt  │  → W^X `-O3` + inlining   │  │
  └────────────┬─────────────┘         └─────────────┬─────────────┘  │
               └───────────────────┬─────────────────┴────────────────┘
                                   ▼
  ┌──────────────────────────────────────────────────────────────────────┐
  │  runtime/ + capi/ + include/Python.h  (ZERO Global Interpreter Lock) │
  │  • 64-bit IEEE-754 Quiet-NaN-boxed `PyVal` (unboxed f64/i48/bool)    │
  │  • 40B C-ABI `PyObject` with PEP 703 biased refcount + QSBR reclaim  │
  │  • `@spindle.struct` 8B-aligned unboxed records & `StructArray`      │
  │  • Zero-copy PEP 3118 buffers (`memoryview` slices, `BytesIO`, array)│
  │  • Real OS threads (`Thread`, `RLock`, `Event`, `Barrier`, Executor) │
  │  • CPython 3.14t + `taut-python` bidirectional C-API (`55` slots)    │
  └──────────────────────────────────────────────────────────────────────┘
```

### Package Layout (42 Pure-Taut files, 26,800+ LOC, every `.taut` file `<= 1,500` LOC)

| Directory | Responsibility |
| :--- | :--- |
| `abi/` | Zero-dependency formally verified production ABI kernel (`abi/core.taut`: NaN-boxing, 48-bit SmallInt, PEP 703 refcount, dual-lock ordering, QSBR, PEP 3118 slice & element bounds, bytecode packing, PEP 659/JIT deopt guards, `@spindle.struct` 8B alignment, PEP 3149 ABI tag disjointness & Python 3.13t/3.14t+ gate) — exported **directly** to Lean 4 and checked with `--strict-overflow`. |
| `front/` | Python 3.13t/3.14t indentation-sensitive lexer, AST, and Pratt/recursive-descent parser (full PEP 634 `match`/`case`, `async def`/`await`/`async for`/`async with`, `yield from`, multi-item `with`, class kwargs, annotations, walrus `:=`, f-strings). |
| `compiler/` | Packed 64-bit bytecode format (`CodeObj`, inline caches), core compiler (`compile.taut`), and PEP 634 pattern & async statement lowering (`compile_match.taut`). |
| `runtime/` | Zero-GIL PEP 703 object/memory model, NaN-boxed `PyVal`, C3 MRO + full descriptors (`__get__`/`__set__`/`__set_name__`) + `__slots__`, `spindle` builtin module (`@spindle.struct`/`@spindle.kernel`/`StructArray`/`f64_buffer`/`i64_buffer`), and 23 Pure-Taut stdlib modules (`sys`, `math`, `time`, `threading`, `concurrent.futures`, `asyncio`, `contextlib`, `dataclasses`, `enum`, `io`, `random`, `json`, `os`/`os.path`, `array`, `collections`, `itertools`, `functools`, `struct`, `hashlib`, `pathlib`, `re`, `importlib.machinery`). |
| `vm/` | Jump-table adaptive-specializing bytecode VM, resumable coroutines/generators, full PEP 634 match ops, dotted package + PEP 3149 ABI-tag + **zero-glue `.taut` auto-compiler/cache** loader. |
| `jit/` | Pure-Taut multi-function `.kbc` v1 SSA IR builder (`kbc_builder.taut`), type inference & lowering (`py_tier2_lower.taut`), and dynamic `dlopen(libkova)` Kova Tier-2 `-O3` JIT (`py_tier2.taut`) with intra-module helper inlining, hardware bounds/NaN-tag guards, `@spindle.struct`/`StructArray` unboxed field ops, and clean interpreter deopt. |
| `capi/` + `include/Python.h` | CPython 3.13t/3.14t (`Py_GIL_DISABLED=1`) + `taut-python` bidirectional C-API (`55` table slots + `@ffi.export`), defensive `_spindle_api == NULL` non-Spindle guard, dual-layout `PyModule_Create2`, `PyObject_GetBuffer`/`PyObject_CheckBuffer`/`PyMemoryView_FromMemory`, `METH_KEYWORDS`, `PyType_Ready`, `PyMem_*`, `PySequence_*`, and `SpindleInit_<mod>`/`.taut` + `PyInit_<mod>` C-extension loader. |
| `cmd/spindle/` | Standalone native CLI (`spindle [file.py] [-c CODE] [--no-jit] [--jit-stats] [--version]`). |
| `proofs/` + `verify/` | Tier-2 `@verify.model_check` concurrency/JIT protocols, Tier-3 `proofs/lean4/SpindleMetatheory.lean` (`73` theorems, `0 sorry`), and Marmot-style `verify/pins.txt` (`39` pins). |
| `tests/` + `tools/` | Pure-Taut unit tests (`tests/unit_test.taut`), unmodified CPython 3.14t C-extensions (`spam_ext.c`, `vecmath_ext.c`, `buf_zerocopy_ext.c`), zero-glue `.taut` extension (`tests/taut_ext/fast_buf.taut`), and Pure-Taut runners (`check_pins`, `verify_lean4`, `run_tests`, `run_py_conformance`, `bench`). |

---

## Benchmarks vs CPython 3.14.8 (5-Run Median)

Measured on **macOS ARM64 (Apple Silicon)** using our reproducible Pure-Taut 5-run median benchmark runner (`./build/bench`, `Spindle` built with Kova `-O3` + `libkova` ABI 710 vs host `Python 3.14.8`, peak RSS across entire benchmark suite = `247.2 MiB <= 512 MiB`):

| Workload | CPython 3.14.8 | Spindle `--no-jit` | Spindle Kova JIT | Speedup vs CPython | Parity |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `fib(35)` | 2064.98 ms | 18752.24 ms | **138.26 ms** | **14.9×** | Exact (`9227465`) |
| `sum_squares(20M)` | 1921.63 ms | 9123.92 ms | **371.66 ms** | **5.2×** | Exact (`4864000`) |
| `mandelbrot(400)` | 608.37 ms | 6440.70 ms | **5.36 ms** | **113.6×** | Exact (`63572`) |
| `spectral_norm(500×20)` *(JIT-to-JIT helper inline)* | 1081.26 ms | 8308.08 ms | **33.11 ms** | **32.7×** | Exact (`2.369655`) |
| `nbody(5b, 200k)` *(0-annot `list[float]`)* | 1511.81 ms | 16941.93 ms | **12.32 ms** | **122.8×** | Exact (`-1228.802`) |
| `matmul_256` *(0-annotation plain `list[float]`)* | 1396.78 ms | N/A | **13.00 ms** | **107.5×** | Exact (`246.16`) |
| `matmul_256` *(`@spindle.kernel` + `f64_buffer`)* | 1376.07 ms | N/A | **10.68 ms** | **128.9×** | Exact (`246.16`) |
| `mt_compute_1T (80M)` | 6682.81 ms | N/A | **1037.95 ms** | **6.4×** | Exact (`3920800028`) |
| `mt_compute_4T (4×20M)` *(4 OS threads, zero-GIL)* | 10669.70 ms *(GIL 0.63×)* | N/A | **291.95 ms** *(3.56× scaling!)* | **36.5×** | Exact (`3920800028`) |
| `json_roundtrip(2000)` | 1.52 ms | 4.69 ms | 4.61 ms | **0.3×** *(pure-Taut interp)* | Exact (`2000`) |
| `dict_list_churn(80k)` | 26.58 ms | 141.39 ms | 81.47 ms | **0.3×** *(interp)* | Exact (`954488514`) |
| `cext_buffer_1MiB×100` (`spam_ext.c`, PEP 3118) | 52.79 ms | 57.81 ms | 127.52 ms | **0.4×–0.9×** | Exact (`4752384000`) |
| `taut_zero_copy_buf(500k×20)` *(`import fast_buf`)* | 2043.37 ms | N/A | **9.15 ms** | **223.3×** | Exact (`30000000`) |

**Key honest takeaways**:
- **Automatic 0-annotation Python** gets **32.7×–122.8×** speedups on `spectral_norm` (with automatic multi-function JIT-to-JIT helper inlining!), `matmul_256` on plain `list[float]` (**107.5×**), `mandelbrot` (**113.6×**), and `nbody` (**122.8×**) with zero syntax changes and full deopt safety.
- **Opt-in systems path** (`@spindle.kernel` + `spindle.f64_buffer`, or zero-glue `import fast_buf` `.taut` zero-copy PEP 3118 extensions) delivers **128.9×–223.3×** over CPython 3.14 with zero data copying.
- **True zero-GIL multithreading**: `mt_compute_4T` scales **3.56×** across 4 OS threads while CPython 3.14.8 degrades under GIL contention (`0.63×`), yielding a **36.5×** speedup.
- **Honest gaps**: pure interpreter dynamic allocation/JSON workloads (`json_roundtrip`, `dict_list_churn`) currently run at `0.3×` vs CPython's C implementation and are targeted for Tier-2 container/str specialization in M3.

---

## Ecosystem Integration: Zero-Glue `import .taut`, Zero-Copy PEP 3118 & Anvil C-API

- **Zero-Glue `import <mod>.taut`**: Drop any `.taut` extension (e.g., [`tests/taut_ext/fast_buf.taut`](tests/taut_ext/fast_buf.taut)) on `sys.path` and run `import fast_buf` from Python. Spindle hashes the source + ABI tag, compiles once with `taut build --lib shared --backend kova --opt O3` into `__spindlecache__/<mod>.<hash16>.spindle-314t-<os>-<arch>.{so,pyd}`, and loads warm cache hits directly via `dlopen`/`LoadLibraryA`.
- **Zero-Copy PEP 3118 Buffer Interop**: `bytearray`, `array.array`, `memoryview` (including contiguous `mv[a:b]` subslices!), `io.BytesIO.getbuffer()`, and `spindle.StructArray` share exact raw memory pointers across Python, `.taut` extensions (`fast_buf.taut`), and unmodified CPython 3.14t C extensions (`buf_zerocopy_ext.c`) — verified across **Anvil**, host **`cc`**, and host **CPython 3.14**.
- **PEP 3149 ABI Tag Isolation & Defensive Guard**: Native extensions are tagged `.spindle-314t-<os>-<arch>.{so,pyd}`, and every C-API entry point in [`include/Python.h`](include/Python.h) guards against `_spindle_api == NULL` (zero SIGSEGV if pointed at host CPython).

---

## 3-Tier Formal Verification & Source Pins

| Tier | Verification Mechanism | Status |
| :--- | :--- | :--- |
| **Tier 1** | `taut check` (L0Fast + L1-Z3) across all packages + `--strict-overflow` on production `abi/core.taut` + 4-target cross-check (`macos-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) | **PASS** (2,947+ proofs, 0 diagnostics) |
| **Tier 2** | `taut modelcheck proofs/nogil_protocols.taut`: 4 protocols / 8 models (PEP 703 biased refcounting, canonical dual-lock ordering deadlock-freedom, QSBR epoch reclamation, JIT guard→deopt handoff), each paired with a fault-injected negative control | **8/8 PASS** (4 `ExhaustiveInModel` + 4 `CounterexampleFound`) |
| **Tier 3** | Direct-Production Pure-Taut Lean 4 auditor (`tools/verify_lean4`): exports Lean 4 directly from real production `abi/core.taut` (zero detached mirrors!) + `proofs/lean4/SpindleMetatheory.lean` (`0 sorry`, `0 admit`, standard axioms only) | **136 Lean 4 proofs PASS** (63 direct `abi/core.taut` certificates + 73 metatheory theorems) |
| **Pins** | Pure-Taut Marmot-style source token-hash verifier (`tools/check_pins` + `verify/pins.txt` + negative-control `--self-test`) | **39/39 pins PASS** (1-token drift fails closed) |

---

## Quick Start

```bash
# Build standalone Spindle binary (100% Pure Taut via Kova -O3, zero LLVM)
taut build cmd/spindle/main.taut --backend kova --opt O3 -o spindle
./spindle --version

# Run full verification, pins, unit tests, 43 E2E + C-ext + .taut tests, 18 conformance suites, and benchmarks
taut check abi/core.taut --strict-overflow
taut modelcheck proofs/nogil_protocols.taut
taut run tools/verify_lean4/main.taut --backend kova
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins && ./build/check_pins --self-test
taut test tests/unit_test.taut --backend kova
taut test tests/unit_test.taut --backend aot
taut build tools/run_tests/main.taut --backend kova --opt O2 -o build/run_tests && ./build/run_tests
taut build tools/run_py_conformance/main.taut --backend kova --opt O2 -o build/run_py_conformance && ./build/run_py_conformance
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench && ./build/bench
```

---

## Roadmap & Honest M2 Boundaries

- **M0 (completed)**: Python 3.13t/3.14t front-end, adaptive bytecode VM, zero-GIL PEP 703 biased refcounting + per-object locks + QSBR, foundational Kova Tier-2 JIT, CPython C-API + PEP 3118 buffer protocol, 3-tier formal proofs.
- **M1 (completed)**: PEP 3149 ABI tag isolation & non-Spindle guard, multi-file packages, C3 MRO + `super()` + descriptors + user exception hierarchies, 8 stdlib modules (`collections`, `itertools`, `functools`, `struct`, `hashlib`, `pathlib`, `re`, `importlib.machinery`), expanded C-API (`METH_KEYWORDS`, `PyType_Ready`), Direct-Production Lean 4 export (`119` proofs).
- **M2 (this release — `0.2.0`)**: Widened automatic 0-annotation Tier-2 Kova JIT (unboxed `array('d'|'q')`, `bytearray`/`memoryview` stores, `min`/`max`/`math.*`, `** 2`/`** 0.5`, negative-step `range`, intra-module multi-function JIT-to-JIT calls with Kova `-O3` inlining), optional `@spindle.struct` / `StructArray` / `@spindle.kernel`, zero-glue `import <mod>.taut` with `__spindlecache__` + zero-copy PEP 3118 buffers, `taut-python` bidirectional C-API exports, full PEP 634 `match`/`case`, `async`/`await`/`async for`/`async with` + `asyncio`, `yield from`, multi-item `with`, custom descriptors + `__slots__` + `__init_subclass__`, `dataclasses`/`enum`/`contextlib`/`io`/`random`/`concurrent.futures`, `18/18` `Lib/test`-aligned conformance suites ([docs/CONFORMANCE.md](docs/CONFORMANCE.md)), `43/43` E2E tests, and `136` Direct-Production Lean 4 proofs (`39/39` source pins).
- **M3 (next)**: Arbitrary-precision BigInt (>64-bit), stop-the-world cycle collector on top of QSBR, non-blocking OS socket/selector I/O for `asyncio`, Tier-2 JIT specialization for dynamic `dict`/`str`/JSON hot paths, `tp_as_number`/`tp_as_mapping`/`PyCapsule` C-API slots, broader stdlib (`urllib`, `sqlite3`, `ctypes`, `typing`), and Windows `libkova.dll` Tier-2 JIT.
