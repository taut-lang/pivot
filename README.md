# Spindle

**Spindle** is a free-threaded (`Py_GIL_DISABLED=1`, zero-GIL), **Python 3.13t/3.14t+ only** (zero legacy `<3.13` support), CPython 3.13t/3.14t C-API source-compatible Python implementation written **100% in Pure Taut** (`0 .c/.cpp/.py` source files outside `tests/`), accelerated by the **Kova Tier-2 Native JIT**, compatible with **Anvil**-compiled C extensions, and formally verified across **Tier-1 (Z3 / `--strict-overflow`)**, **Tier-2 (`taut modelcheck`)**, and **Tier-3 (Direct-Production Lean 4 export + Marmot-style source pins)**.

> **Current status: M1 (`0.1.0`)** — PEP 3149 ABI tag isolation (`spindle-314t-<os>-<arch>`) & defensive non-Spindle C-extension guard, multi-file packages (`pkg/__init__.py`, `import pkg.sub`, `sys.modules`), full OOP (C3 MRO multiple inheritance, `super()`, `@property`/`@classmethod`/`@staticmethod`, rich dunders, user exception hierarchies & `except (A, B) as e:`), expanded Pure-Taut stdlib (`collections`, `itertools`, `functools`, `struct`, `hashlib`, `pathlib`, `re`, `importlib.machinery`), expanded CPython 3.14t C-API (`METH_KEYWORDS`, `PyArg_ParseTupleAndKeywords`, `PyType_Ready` custom C types, `PyMem_*`, `PySequence_*`, `PyObject_GetAttrString`/`SetAttrString`), Kova Tier-2 JIT, and **Direct-Production Lean 4 export** (`119` Lean 4 proofs, zero detached proof mirrors). See [Roadmap & Honest M1 Boundaries](#roadmap--honest-m1-boundaries) below.

---

## Architecture

```
  Python 3.13t/3.14t Source (.py / multi-file packages)
               │
               ▼
  ┌──────────────────────────┐
  │  front/                  │  Indentation lexer (INDENT/DEDENT), f-strings, walrus `:=`,
  │  Lexer + Pratt Parser    │  `match`/`case`, annotations, comprehensions, generators
  └────────────┬─────────────┘
               ▼
  ┌──────────────────────────┐
  │  compiler/               │  Scope/cell analysis → packed 64-bit bytecode (`CodeObj`)
  │  Bytecode Compiler       │  with PEP 659 inline-cache & quickening slots
  └────────────┬─────────────┘
               ├────────────────────────────────────┐
               ▼                                    ▼
  ┌──────────────────────────┐         ┌───────────────────────────────┐
  │  vm/                     │  hot    │  jit/                         │
  │  Adaptive Bytecode VM    │ ──────► │  Kova Tier-2 Native JIT       │
  │  (`OP_ADD_INT`,          │ ◄────── │  `dlopen(libkova)` `.kbc` v1  │
  │   `OP_FOR_ITER_RANGE`)   │  deopt  │  → W^X native code + guards   │
  └────────────┬─────────────┘         └───────────────┬───────────────┘
               └───────────────────┬───────────────────┘
                                   ▼
  ┌────────────────────────────────────────────────────────────────────┐
  │  runtime/ + capi/ + include/Python.h  (ZERO Global Interpreter Lock)│
  │  • 64-bit IEEE-754 Quiet-NaN-boxed `PyVal` (unboxed f64/i48/bool)  │
  │  • 40B C-ABI `PyObject` with PEP 703 biased refcount (`ob_tid`,    │
  │    `ob_ref_local`, `ob_mutex`, `ob_ref_shared`) + QSBR reclamation │
  │  • Per-object critical-section locks with canonical lock ordering  │
  │  • C3 MRO, `super()`, descriptors, multi-file packages, PEP 3149   │
  │  • Real OS-thread `threading.Thread` + `Lock` + PEP 3118 buffers   │
  │  • CPython 3.14t C-API (`METH_KEYWORDS`, `PyType_Ready`, `PyMem_*`,│
  │    `PySequence_*`, `PyObject_GetBuffer`) — Anvil or cc compatible  │
  └────────────────────────────────────────────────────────────────────┘
```

### Package Layout (34 Pure-Taut files, 21,345 LOC, every `.taut` file `<= 1,500` LOC)

| Directory | Responsibility |
| :--- | :--- |
| `abi/` | Zero-dependency formally verified production ABI kernel (`abi/core.taut`: NaN-boxing, 48-bit SmallInt, PEP 703 refcount, dual-lock ordering, QSBR, PEP 3118 slice bounds, bytecode packing, PEP 659/JIT guards, PEP 3149 ABI tag disjointness & Python 3.13t/3.14t+ gate) — exported **directly** to Lean 4 and checked with `--strict-overflow`. |
| `front/` | Python 3.13t/3.14t indentation-sensitive lexer, AST, and Pratt/recursive-descent parser. |
| `compiler/` | Packed 64-bit bytecode format (`CodeObj`, inline caches) and full AST → bytecode compiler (closures/cells, comprehensions, generators, classes, packages, `match`/`case`, `try`/`except`/`finally`, `with`). |
| `runtime/` | Zero-GIL PEP 703 object/memory model, NaN-boxed `PyVal`, C3 MRO + descriptors (`@property`/`@classmethod`/`@staticmethod`/`super`), core types, 52+ builtins, and Pure-Taut stdlib (`sys`, `math`, `time`, `threading`, `json`, `os`/`os.path`, `array`, `collections`, `itertools`, `functools`, `struct`, `hashlib`, `pathlib`, `re`, `importlib.machinery`). |
| `vm/` | Jump-table adaptive-specializing bytecode VM (`OP_ADD_INT`, `OP_SUB_INT`, `OP_MUL_INT`, `OP_LT_INT`, `OP_FOR_ITER_RANGE`, `OP_LOAD_ATTR_CACHED`), dotted package & PEP 3149 ABI-tag-first loader, and zero-allocation positional call fast path. |
| `jit/` | Pure-Taut `.kbc` v1 SSA IR builder + dynamic `dlopen(libkova)` Kova Tier-2 `-O3` native JIT + W^X code publisher (`MAP_JIT`/`mprotect`) with hardware bounds/NaN-tag guards and clean interpreter deopt. |
| `capi/` + `include/Python.h` | CPython 3.13t/3.14t (`Py_GIL_DISABLED=1`) C-API (`51` table slots + `@ffi.export`), defensive `_spindle_api == NULL` non-Spindle guard, `METH_KEYWORDS` + `PyArg_ParseTupleAndKeywords`, custom C types (`PyType_Ready`), `PyMem_*`, `PySequence_*`, `PyObject_GetAttrString`/`SetAttrString`, and dynamic C-extension loader (`PyInit_<mod>`). |
| `cmd/spindle/` | Standalone native CLI (`spindle [file.py] [-c CODE] [--no-jit] [--jit-stats] [--version]`). |
| `proofs/` + `verify/` | Tier-2 `@verify.model_check` concurrency/JIT protocols, Tier-3 `proofs/lean4/SpindleMetatheory.lean` (`64` theorems incl. C3 MRO termination & PEP 3149 ABI tag disjointness, `0 sorry`), and Marmot-style `verify/pins.txt` (`36` pins). |
| `tests/` + `tools/` | Pure-Taut unit tests (`tests/unit_test.taut`), unmodified CPython 3.14t C-extensions (`tests/cext/spam_ext.c`, `tests/cext/vecmath_ext.c`), and Pure-Taut runners (`check_pins`, `verify_lean4`, `run_tests`, `bench`). |

---

## Benchmarks vs CPython 3.14.8

Measured on **macOS ARM64 (Apple Silicon)** using our reproducible Pure-Taut benchmark runner (`./build/bench`, `Spindle 0.1.0` built with Kova `-O2` + `libkova` ABI 710 vs host `Python 3.14.8`, peak RSS across entire benchmark suite = `246.9 MiB`):

| Workload | CPython 3.14.8 | Spindle `--no-jit` | Spindle Kova JIT | Speedup vs CPython | Parity |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `fib(35)` | 623.32 ms | 5643.99 ms | **57.75 ms** | **10.8×** | Exact (`9227465`) |
| `sum_squares(20M)` | 742.67 ms | 2332.58 ms | **84.51 ms** | **8.8×** | Exact (`4864000`) |
| `mandelbrot(400)` | 215.62 ms | 1665.63 ms | **5.28 ms** | **40.8×** | Exact (`63572`) |
| `nbody(5 bodies, 200k steps)` | 535.13 ms | 5177.51 ms | **10.85 ms** | **49.3×** | Exact (`-1228.802`) |
| `mt_compute_1T` (80M iters, 1 thread) | 2550.41 ms | N/A | **346.89 ms** | **7.4×** | Exact (`3920800028`) |
| `mt_compute_4T` (4×20M iters, 4 OS threads) | 2609.50 ms *(GIL: 0.98×)* | N/A | **91.07 ms** *(3.81× scaling!)* | **28.7×** | Exact (`3920800028`) |
| `dict_list_churn(80k)` | 6.17 ms | 42.96 ms | 42.97 ms | **0.1×** *(interp in M1)* | Exact (`954488514`) |
| `cext_buffer_1MiB×100` (`spam_ext.c`, PEP 3118) | 32.98 ms | 32.88 ms | **32.95 ms** | **1.0×** | Exact (`4752384000`) |

**Key honest takeaways**:
- On numeric loops, recursion, and `list[float]`/`math.sqrt` physics kernels, Kova Tier-2 JIT delivers **8.8×–49.3×** speedups over CPython 3.14 with automatic deopt fallback (`jit_deopts >= 1` verified on mixed-type lists).
- On 4-thread CPU-bound Python (`threading.Thread`), CPython 3.14.8's GIL serializes execution (`2550 ms → 2610 ms`, `0.98×`), whereas Spindle's zero-GIL runtime scales **3.81×** across 4 cores (`346.9 ms → 91.1 ms`), finishing **28.7× faster than CPython**.
- Dynamic container-churn workloads (`dict_list_churn`) currently run in the bytecode interpreter (`0.1×` vs CPython's mature C interpreter); M2 adds Tier-2 container/attribute/method specialization and BigInt.

---

## PEP 3149 ABI Isolation, CPython 3.14t C-API & Anvil Compatibility

- **PEP 3149 ABI Tag Isolation (Zero Legacy `<3.13`)**: Spindle tags native extensions with `.spindle-314t-<os>-<arch>.so` on Unix and `.spindle-314t-win-amd64.pyd` on Windows, exposes `sys.implementation.cache_tag`, `sys._spindle_ext_suffix`, and `importlib.machinery.EXTENSION_SUFFIXES`, and resolves ABI-tagged binaries before generic `.so`/`.pyd` fallbacks so host CPython never accidentally picks up a Spindle binary.
- **Defensive Non-Spindle Runtime Guard**: Every C-API entry point in [`include/Python.h`](include/Python.h) guards against `_spindle_api == NULL`, printing an actionable `ImportError` diagnostic to `stderr` and returning `NULL` cleanly instead of segfaulting if a Spindle `.so`/`.pyd` is forced into host CPython (verified by E2E negative test `40_cext_non_spindle_guard_e2e`).
- **Two Real Unmodified CPython 3.14t C Extensions** ([`tests/cext/spam_ext.c`](tests/cext/spam_ext.c) and [`tests/cext/vecmath_ext.c`](tests/cext/vecmath_ext.c) — covering `METH_KEYWORDS`, `PyArg_ParseTupleAndKeywords`, PEP 3118 `y*`/`w*`, `PySequence_*`, `PyMem_*`, `PyObject_GetAttrString`/`SetAttrString`, custom C type `Vec2` via `PyType_Ready`, and 4-thread no-GIL calls) compile and produce **100% bit-for-bit identical output** across:
  1. **Anvil C compiler** (`anvil -c -O2 -Iinclude ...`) → linked ABI-tagged → executed by `./spindle`
  2. **Host C compiler** (`cc -shared -O2 -fPIC -Iinclude ...`) → executed by `./spindle`
  3. **Host CPython 3.14** (`cc -shared -O2 $(python3-config --includes) ...`) → executed by `python3`

---

## 3-Tier Formal Verification & Source Pins

| Tier | Verification Mechanism | Status |
| :--- | :--- | :--- |
| **Tier 1** | `taut check` (L0Fast + L1-Z3) across all packages + `--strict-overflow` on production `abi/core.taut` + 4-target cross-check (`macos-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) | **PASS** (2,541+ proofs, 0 diagnostics) |
| **Tier 2** | `taut modelcheck proofs/nogil_protocols.taut`: 4 protocols / 8 models (PEP 703 biased refcounting, canonical dual-lock ordering deadlock-freedom, QSBR epoch reclamation, JIT guard→deopt handoff), each paired with a fault-injected negative control | **8/8 PASS** (4 `ExhaustiveInModel` + 4 `CounterexampleFound`) |
| **Tier 3** | Direct-Production Pure-Taut Lean 4 auditor (`tools/verify_lean4`): exports Lean 4 directly from real production `abi/core.taut` (zero detached mirrors!) + `proofs/lean4/SpindleMetatheory.lean` (`0 sorry`, `0 admit`, standard axioms only) | **119 Lean 4 proofs PASS** (55 direct `abi/core.taut` certificates + 64 metatheory theorems) |
| **Pins** | Pure-Taut Marmot-style source token-hash verifier (`tools/check_pins` + `verify/pins.txt` + negative-control `--self-test`) | **36/36 pins PASS** (1-token drift fails closed) |

---

## Quick Start

```bash
# Build standalone Spindle binary (100% Pure Taut via Kova -O2, zero LLVM)
taut build cmd/spindle/main.taut --backend kova --opt O2 -o spindle
./spindle --version

# Run Python code with Kova Tier-2 JIT stats
./spindle --jit-stats -c "import sys; print('GIL enabled:', sys._is_gil_enabled(), 'ABI:', sys.implementation.cache_tag)"

# Run full verification, pins, unit tests, 40 E2E + C-ext tests, and benchmarks
taut check abi/core.taut --strict-overflow
taut modelcheck proofs/nogil_protocols.taut
taut run tools/verify_lean4/main.taut --backend kova
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins && ./build/check_pins --self-test
taut test tests/unit_test.taut --backend kova
taut test tests/unit_test.taut --backend aot
taut build tools/run_tests/main.taut --backend kova --opt O2 -o build/run_tests && ./build/run_tests
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench && ./build/bench
```

---

## Roadmap & Honest M1 Boundaries

- **M0 (completed)**: Python 3.13t/3.14t front-end, adaptive bytecode VM, zero-GIL PEP 703 biased refcounting + per-object locks + QSBR, Kova Tier-2 JIT for numeric/`list`/`bytearray` kernels, foundational CPython C-API + PEP 3118 buffer protocol, 3-tier formal proofs.
- **M1 (this release — `0.1.0`)**: PEP 3149 ABI tag isolation & defensive non-Spindle runtime guard, multi-file package imports (`__init__.py`, `pkg.sub`, `sys.modules`), C3 MRO + `super()` + `@property`/`@classmethod`/`@staticmethod` + rich dunders + user exception hierarchies, 7 new Pure-Taut stdlib modules (`collections`, `itertools`, `functools`, `struct`, `hashlib`, `pathlib`, `re`, `importlib.machinery`), expanded CPython 3.14t C-API (`METH_KEYWORDS`, `PyType_Ready` custom C types, `PyMem_*`, `PySequence_*`, `PyObject_GetAttrString`/`SetAttrString` validated with `vecmath_ext.c`), and Direct-Production Lean 4 export from `abi/core.taut` (`119` proofs, `0` mirrors).
  - *Known M1 scope limits*: arbitrary-precision `int` (> 64-bit) is not yet implemented (48-bit unboxed SmallInt + 64-bit boxed `Int64`); `async`/`await`, cycle-collecting GC for cyclic reference graphs, `tp_as_number`/`tp_as_mapping`/`PyCapsule` C-API slots, and Tier-2 JIT specialization for dynamic `dict`/`str`/method calls (and Windows `libkova.dll`) are planned for M2–M3.
- **M2**: Arbitrary-precision BigInt, Tier-2 JIT container/attribute/method specialization (`dict`/`list`/`str` fast paths), stop-the-world cycle collector on top of QSBR, `async`/`await` event loop, and `tp_as_number`/`tp_as_mapping`/`PyCapsule` C-API coverage.
- **M3**: Windows `libkova.dll` Tier-2 JIT, broader `stdlib` (`urllib`, `ctypes`, `sqlite3`, `typing`), and wheel/packaging ergonomics for free-threaded Python 3.14t C extensions.
