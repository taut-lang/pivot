# Spindle

**Spindle** is a free-threaded (`Py_GIL_DISABLED=1`, zero-GIL), CPython 3.13t/3.14t C-API source-compatible Python implementation written **100% in Pure Taut** (`0 .c/.cpp/.py` source files outside `tests/`), accelerated by the **Kova Tier-2 Native JIT**, compatible with **Anvil**-compiled C extensions, and formally verified across **Tier-1 (Z3 / `--strict-overflow`)**, **Tier-2 (`taut modelcheck`)**, and **Tier-3 (Lean 4 + Marmot-style source pins)**.

> **Current status: M0 (`0.1.0`)** — Full Python 3.13t/3.14t front-end, adaptive-specializing bytecode VM, PEP 703-inspired zero-GIL runtime (`threading.Thread` / `Lock` true multi-core execution), Kova Tier-2 JIT (`libkova` ABI 710, zero link-time dependency), CPython C-API + PEP 3118 buffer protocol (`include/Python.h`), and 3-tier formal verification. See [Roadmap & Honest M0 Boundaries](#roadmap--honest-m0-boundaries) below.

---

## Architecture

```
  Python 3.13t/3.14t Source (.py)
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
  │  • Real OS-thread `threading.Thread` + `Lock` + PEP 3118 buffers   │
  │  • CPython 3.13t/3.14t C-API (`PyModule_Create`, `PyArg_ParseTuple`,│
  │    `PyObject_GetBuffer`) — loads C extensions built by Anvil or cc │
  └────────────────────────────────────────────────────────────────────┘
```

### Package Layout (32 Pure-Taut files, 16,896 LOC, every `.taut` file `<= 1,500` LOC)

| Directory | Responsibility |
| :--- | :--- |
| `abi/` | Zero-dependency formally verified ABI math (NaN-boxing, 48-bit SmallInt, PEP 703 refcount, dual-lock ordering, PEP 3118 slice bounds, bytecode packing) — checked with `--strict-overflow`. |
| `front/` | Python 3.13t/3.14t indentation-sensitive lexer, AST, and Pratt/recursive-descent parser. |
| `compiler/` | Packed 64-bit bytecode format (`CodeObj`, inline caches) and full AST → bytecode compiler (closures/cells, comprehensions, generators, classes, `match`/`case`, `try`/`except`/`finally`, `with`). |
| `runtime/` | Zero-GIL PEP 703 object/memory model, NaN-boxed `PyVal`, core types (`str`, `bytes`, `bytearray`, `list`, `tuple`, `dict`, `set`, `range`, `slice`, `memoryview`, `array`), 48+ builtins, and stdlib (`sys`, `math`, `time`, `threading`, `json`, `os`/`os.path`, `array`). |
| `vm/` | Jump-table adaptive-specializing bytecode VM (`OP_ADD_INT`, `OP_SUB_INT`, `OP_MUL_INT`, `OP_LT_INT`, `OP_FOR_ITER_RANGE`, `OP_LOAD_ATTR_CACHED`) with zero-allocation positional call fast path. |
| `jit/` | Pure-Taut `.kbc` v1 SSA IR builder + dynamic `dlopen(libkova)` Kova Tier-2 `-O3` native JIT + W^X code publisher (`MAP_JIT`/`mprotect`) with hardware bounds/NaN-tag guards and clean interpreter deopt. |
| `capi/` + `include/Python.h` | CPython 3.13t/3.14t (`Py_GIL_DISABLED=1`) C-API exports (`@ffi.export`), `SpindleCApi` table binding, and dynamic C-extension loader (`PyInit_<mod>`). |
| `cmd/spindle/` | Standalone native CLI (`spindle [file.py] [-c CODE] [--no-jit] [--jit-stats] [--version]`). |
| `proofs/` + `verify/` | Tier-2 `@verify.model_check` concurrency/JIT protocols, Tier-3 Lean 4 export core + `SpindleMetatheory.lean` (`0 sorry`), and Marmot-style `verify/pins.txt`. |
| `tests/` + `tools/` | Pure-Taut unit tests (`tests/unit_test.taut`), unmodified CPython C-extension E2E test (`tests/cext/spam_ext.c`), and Pure-Taut runners (`check_pins`, `verify_lean4`, `run_tests`, `bench`). |

---

## Benchmarks vs CPython 3.14.8

Measured on **macOS ARM64 (Apple Silicon)** using our reproducible Pure-Taut benchmark runner (`./build/bench`, `Spindle 0.1.0` built with Kova `-O2` + `libkova` ABI 710 vs host `Python 3.14.8`, peak RSS across entire benchmark suite = `246.8 MiB`, `fib(35)` JIT RSS = `4.5 MiB`):

| Workload | CPython 3.14.8 | Spindle `--no-jit` | Spindle Kova JIT | Speedup vs CPython | Parity |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `fib(35)` | 623.53 ms | 4599.43 ms | **64.96 ms** | **9.6×** | Exact (`9227465`) |
| `sum_squares(20M)` | 725.80 ms | 1777.83 ms | **83.04 ms** | **8.7×** | Exact (`4864000`) |
| `mandelbrot(400)` | 217.90 ms | 1377.96 ms | **4.85 ms** | **44.9×** | Exact (`63572`) |
| `nbody(5 bodies, 200k steps)` | 544.30 ms | 4187.61 ms | **10.43 ms** | **52.2×** | Exact (`-1228.802`) |
| `mt_compute_1T` (80M iters, 1 thread) | 2560.62 ms | N/A | **353.64 ms** | **7.2×** | Exact (`3920800028`) |
| `mt_compute_4T` (4×20M iters, 4 OS threads) | 2567.44 ms *(GIL: 1.00×)* | N/A | **93.97 ms** *(3.76× scaling!)* | **27.3×** | Exact (`3920800028`) |
| `dict_list_churn(80k)` | 6.27 ms | 34.82 ms | 35.43 ms | **0.2×** *(interp in M0)* | Exact (`954488514`) |
| `cext_buffer_1MiB×100` (`spam_ext.c`, PEP 3118) | 66.00 ms | 32.77 ms | **32.50 ms** | **2.0×** | Exact (`4752384000`) |

**Key honest takeaways**:
- On numeric loops, recursion, and `list[float]`/`math.sqrt` physics kernels, Kova Tier-2 JIT delivers **8.7×–52.2×** speedups over CPython 3.14 with automatic deopt fallback (`jit_deopts >= 1` verified on mixed-type lists).
- On 4-thread CPU-bound Python (`threading.Thread`), CPython 3.14.8's GIL serializes execution (`2560 ms → 2567 ms`, `1.00×`), whereas Spindle's zero-GIL runtime scales **3.76×** across 4 cores (`353.6 ms → 94.0 ms`), finishing **27.3× faster than CPython**.
- Dynamic container-churn workloads (`dict_list_churn`) currently run in the M0 bytecode interpreter (`0.2×` vs CPython's mature C interpreter); M1 adds Tier-2 inline caches and container specialization for `dict`/`list`/`str` operations.

---

## CPython 3.13t/3.14t C-API & Anvil Compatibility

Spindle ships [`include/Python.h`](include/Python.h) defining `Py_GIL_DISABLED = 1`, `PyObject`, `PyVarObject`, `PyTypeObject`, `PyModuleDef`, `PyMethodDef`, `Py_buffer` (PEP 3118), `PyArg_ParseTuple`, `PyModule_Create`, `PyLong_*`, `PyFloat_*`, `PyUnicode_*`, `PyList_*`, `PyTuple_*`, `PyDict_*`, and `PyObject_GetBuffer`/`PyBuffer_Release`.

Unmodified [`tests/cext/spam_ext.c`](tests/cext/spam_ext.c) compiles and passes **100% bit-for-bit identical output** across all three paths:
1. **Anvil C compiler** (`anvil -c -O2 -Iinclude tests/cext/spam_ext.c`) → loaded & executed by `./spindle`
2. **Host C compiler** (`cc -shared -O2 -fPIC -Iinclude tests/cext/spam_ext.c`) → loaded & executed by `./spindle`
3. **Host CPython 3.14** (`cc -shared -O2 $(python3-config --includes) tests/cext/spam_ext.c`) → loaded & executed by `python3`

---

## 3-Tier Formal Verification & Source Pins

| Tier | Verification Mechanism | Status |
| :--- | :--- | :--- |
| **Tier 1** | `taut check` (L0Fast + L1-Z3) across all packages + `--strict-overflow` on `abi/` & `proofs/spindle_lean_core.taut` + 4-target cross-check (`macos-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) | **PASS** (2,190+ proofs, 0 diagnostics) |
| **Tier 2** | `taut modelcheck proofs/nogil_protocols.taut`: 4 protocols / 8 models (PEP 703 biased refcounting, canonical dual-lock ordering deadlock-freedom, QSBR epoch reclamation, JIT guard→deopt handoff), each paired with a fault-injected negative control | **8/8 PASS** (4 `ExhaustiveInModel` + 4 `CounterexampleFound`) |
| **Tier 3** | Pure-Taut Lean 4 auditor (`tools/verify_lean4`): `TautSpec.lean` exported Taut certificates + `proofs/lean4/SpindleMetatheory.lean` (`0 sorry`, `0 admit`, standard axioms only) | **96 Lean 4 proofs PASS** (45 exported + 51 metatheory theorems) |
| **Pins** | Pure-Taut Marmot-style source token-hash verifier (`tools/check_pins` + `verify/pins.txt` + negative-control `--self-test`) | **31/31 pins PASS** (1-token drift fails closed) |

---

## Quick Start

```bash
# Build standalone Spindle binary (100% Pure Taut via Kova -O2, zero LLVM)
taut build cmd/spindle/main.taut --backend kova --opt O2 -o spindle
./spindle --version

# Run Python code with Kova Tier-2 JIT stats
./spindle --jit-stats -c "import sys; print('GIL enabled:', sys._is_gil_enabled())"

# Run full verification, pins, unit tests, 28 E2E + C-ext tests, and benchmarks
taut check abi --strict-overflow
taut modelcheck proofs/nogil_protocols.taut
taut run tools/verify_lean4/main.taut --backend kova
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins && ./build/check_pins --self-test
taut test tests/unit_test.taut --backend kova
taut test tests/unit_test.taut --backend aot
taut build tools/run_tests/main.taut --backend kova --opt O2 -o build/run_tests && ./build/run_tests
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench && ./build/bench
```

---

## Roadmap & Honest M0 Boundaries

- **M0 (this release — `0.1.0`)**: Python 3.13t/3.14t front-end, adaptive bytecode VM, zero-GIL PEP 703 biased refcounting + per-object locks + QSBR, Kova Tier-2 JIT for numeric/`list`/`bytearray` kernels, foundational CPython C-API + PEP 3118 buffer protocol (tested with Anvil, `cc`, and CPython 3.14), 3-tier formal proofs + 31 source pins.
  - *Known M0 scope limits*: arbitrary-precision `int` (> 64-bit) is not yet implemented (48-bit unboxed SmallInt + 64-bit boxed `Int64`); `async`/`await`, full CPython stdlib (`re`, `urllib`, `ctypes`), and cycle-collecting GC for cyclic reference graphs are planned for M1–M2; Tier-2 JIT currently falls back cleanly to interpreter on dynamic `dict`/`str`/method calls and on Windows (`libkova.dll`).
- **M1**: Arbitrary-precision BigInt, Tier-2 JIT container/attribute/method specialization (`dict`/`list`/`str` fast paths), stop-the-world cycle collector on top of QSBR, and `async`/`await` event loop.
- **M2**: Expanded CPython 3.14t C-API coverage (`PyType_Ready`, `tp_as_number`/`tp_as_mapping`, `PyCapsule`, NumPy-class C-extension compatibility compiled natively with Anvil).
- **M3**: Windows `libkova.dll` Tier-2 JIT, full `stdlib` expansion, and production packaging (`pip` / wheel loader).
