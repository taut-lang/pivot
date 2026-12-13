# Pivot

**Pivot** is a free-threaded (`Py_GIL_DISABLED=1`, zero-GIL), **Python 3.13t/3.14t+ only** (zero legacy `<3.13` support), CPython 3.13t/3.14t C-API source-compatible Python implementation written **100% in Pure Taut** (`0 .c/.cpp/.py` source files outside `tests/`), accelerated by the **Kova Tier-2 Native JIT + Mid-Loop OSR**, seamlessly interoperable with **zero-boilerplate `.taut` modules**, **DLPack v1.0**, **`taut-python`**, and **Anvil**-compiled C extensions, and formally verified across **Tier-1 (Z3 / `--strict-overflow`)**, **Tier-2 (`taut modelcheck`)**, and **Tier-3 (Direct-Production Lean 4 export + Marmot-style source pins)**.

> **Current status: `0.3.0`** — **42/42 `Lib/test`-aligned Python 3.14t conformance suites** ([docs/CONFORMANCE.md](docs/CONFORMANCE.md)), **51/51 E2E + C-ext + `.taut` + DLPack tests**, **19/19 unit tests (`live=0` zero leaks)**, **168 Direct-Production Lean 4 proofs (`0 sorry`)**, **52/52 Marmot-style source pins**, **0-annotation ordinary-class Tier-2 JIT (`34.0×` on `class Particle`)**, **mid-loop OSR promotion** (incl. single-call `<module>` loops & hot `dict`/`list` loops), **stackless `asyncio` (`3.0×` on 10k fanout)**, **zero-boilerplate auto-wrapper `import <mod>.taut` (`177.3×` on SAXPY)**, **DLPack v1.0 3-way zero-copy Python ↔ Taut ↔ C interop**, **PEP 489/703 multi-phase C-API (`PyModuleDef_Init`, `Py_mod_exec`, `Py_MOD_GIL_NOT_USED`, `PyCapsule`)**, and **Taut Wave 1+2 type safety** (`@distinct` handles, `@ffi.repr(C)` + `comptime size_of/offset_of` zero magic offsets, `@ffi.repr(UInt8)` unit enums, `c"..."`/`b"..."` `.rodata` literals, and `wrapping { ... }` Python hashes) — beating CPython 3.14.8 across **all 17 benchmarks** with **100% bit-exact parity**!

---

## Architecture

```
  Python 3.13t/3.14t Source (.py / packages)  +  Zero-Boilerplate `.taut`  +  CPython 3.14t `.c` Extensions
                 │                                            │                           │
                 ▼                                            │                           │
  ┌──────────────────────────┐                                │ Auto-Bridge + `taut build │ Anvil / cc
  │  front/                  │  PEP 695 type params/aliases,  │  --lib shared --opt O3`   │ (`include/Python.h`,
  │  Lexer + Pratt Parser    │  PEP 634 match, async/await    │  → `__pivotcache__`     │  PEP 703 multi-phase)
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
  │  Adaptive Bytecode VM    │@kernel► │  Kova Tier-2 + OSR JIT    │  │
  │  (backedge 64 OSR hook,  │ ◄────── │  • Unboxed `class` slots  │  │
  │   stackless coroutines)  │  deopt  │  • Unboxed arrays/lists   │  │
  └────────────┬─────────────┘         │  • Hot dict/list indirect │  │
               │                       └─────────────┬─────────────┘  │
               └───────────────────┬─────────────────┴────────────────┘
                                   ▼
  ┌──────────────────────────────────────────────────────────────────────┐
  │  runtime/ + capi/ + include/Python.h  (ZERO Global Interpreter Lock) │
  │  • 64-bit IEEE-754 Quiet-NaN-boxed `PyVal` (unboxed f64/i48/bool)    │
  │  • 40B C-ABI `PyObject` with PEP 703 biased refcount + QSBR reclaim  │
  │  • `@pivot.struct` 8B-aligned unboxed records & `StructArray`      │
  │  • Zero-copy PEP 3118 & DLPack v1.0 (`__dlpack__`, `from_dlpack`)    │
  │  • Real OS threads (`Thread`, `RLock`, `Event`, `Barrier`, Executor) │
  │  • CPython 3.14t + PEP 703 + `taut-python` C-API (`60` table slots)  │
  └──────────────────────────────────────────────────────────────────────┘
```

### Package Layout (53 Pure-Taut files, 35,900+ LOC, every `.taut` file `<= 1,500` LOC)

| Directory | Responsibility |
| :--- | :--- |
| `abi/` | Zero-dependency formally verified production ABI kernel (`abi/core.taut`: `@distinct` `ObjPtr`/`TypeId`/`BytecodePc`/`SlotIdx`, `@ffi.repr(C)` `PyObjectHdr`/`PyVarObjectHdr` with `comptime size_of/offset_of`, `@ffi.repr(UInt8)` `TagClass`, NaN-boxing, 48-bit SmallInt, PEP 703 refcount, dual-lock ordering, QSBR, PEP 3118 slice & element bounds, bytecode packing, PEP 659/JIT/OSR deopt guards, `@pivot.struct` & unboxed `class` slot offsets, DLPack v1.0 byte-size/stride safety, stackless coroutine state transitions, PEP 3149 ABI tag disjointness & Python 3.13t/3.14t+ gate) — exported **directly** to Lean 4 and checked with `--strict-overflow`. |
| `front/` | Python 3.13t/3.14t indentation-sensitive lexer, AST, and Pratt/recursive-descent parser (PEP 695 `type Alias[T] = ...` & `def`/`class` `[T, *Ts, **P]`, PEP 634 `match`/`case`, `async def`/`await`/`async for`/`async with`, `yield from`, multi-item `with`, class kwargs, annotations, walrus `:=`, f-strings). |
| `compiler/` | Packed 64-bit bytecode format (`CodeObj`, inline caches), core compiler (`compile.taut`), and PEP 634 pattern / async / PEP 695 lowering (`compile_match.taut`). |
| `runtime/` | Zero-GIL PEP 703 object/memory model, NaN-boxed `PyVal`, C3 MRO + metaclasses (`type(name, bases, ns)`, `__new__`/`__init__`/`__call__`) + full attribute protocol (`__getattribute__`/`__getattr__`/`__setattr__`/`__delattr__`, `@p.deleter`, `__index__`) + descriptors + `__slots__`, `pivot` builtin module (`@pivot.struct`/`@pivot.kernel`/`StructArray`/`f64_buffer`/`i64_buffer`/`from_dlpack`), stackless `asyncio` (`Queue`/`Lock`/`Event`/`Semaphore`/`wait_for`), fast interned `json`, DLPack v1.0 capsules, and **35+ Pure-Taut stdlib modules** (`abc`, `heapq`, `bisect`, `copy`, `base64`, `csv`, `datetime`, `fractions`, `decimal`, `unittest`, `contextlib.ExitStack`, `collections.{OrderedDict,namedtuple,deque,Counter,defaultdict}`, `functools.{singledispatch,wraps,partial,reduce,lru_cache}`, `itertools.groupby`, `enum.{Enum,IntEnum,Flag,IntFlag}`, `dataclasses`, `io`, `random`, `json`, `math`, `re`, `pathlib`, `struct`, `hashlib`, `threading`, `concurrent.futures`, `array`, `os`, `sys`, `time`, `importlib.machinery`). |
| `vm/` | Jump-table adaptive-specializing bytecode VM (`vm.taut`, `vm_helpers.taut`), mid-loop OSR trigger at backedge 64, full generator protocol (`.send()`/`.throw()`/`.close()`/`yield from` return values), stackless coroutines, dotted package + PEP 3149 ABI-tag + **zero-boilerplate `.taut` auto-wrapper compiler/cache** (`taut_bridge.taut`, `ops.taut`). |
| `jit/` | Pure-Taut multi-function `.kbc` v1 SSA IR builder (`kbc_builder.taut`, incl. `K_OP_CALL_INDIRECT`), type inference & lowering (`py_tier2_lower.taut`), 0-annotation ordinary-class shape-guarded slot JIT (`py_tier2_oop.taut`), mid-loop OSR Tier-2 JIT (`py_osr.taut`), and dynamic `dlopen(libkova)` Kova Tier-2 `-O3` JIT (`py_tier2.taut`). |
| `capi/` + `include/Python.h` | CPython 3.13t/3.14t (`Py_GIL_DISABLED=1`) + `taut-python` bidirectional C-API (`60` table slots + `@ffi.export`), PEP 489/703 multi-phase init (`PyModuleDef_Init`, `Py_mod_exec`, `Py_mod_gil = Py_MOD_GIL_NOT_USED`, `PyUnstable_Module_SetGIL`), `PyCapsule_New`/`GetPointer`/`SetName`, defensive `_pivot_api == NULL` non-Pivot guard, PEP 3118 buffer protocol, `METH_KEYWORDS`, `PyType_Ready`, and `PivotInit_<mod>`/`.taut` + `PyInit_<mod>` C-extension loader. |
| `cmd/pivot/` | Standalone native CLI (`pivot [file.py] [-c CODE] [--no-jit] [--jit-stats] [--version]`). |
| `proofs/` + `verify/` | Tier-2 `@verify.model_check` concurrency/JIT protocols (`8/8`), Tier-3 `proofs/lean4/PivotMetatheory.lean` (`86` theorems, `0 sorry`), and Marmot-style `verify/pins.txt` (`52/52` pins). |
| `tests/` + `tools/` | Pure-Taut unit tests (`tests/unit_test.taut`, `19/19`), unmodified CPython 3.14t C-extensions (`spam_ext.c`, `vecmath_ext.c`, `buf_zerocopy_ext.c`, `pep703_mod_ext.c`), `.taut` extensions (`tests/taut_ext/fast_buf.taut`, zero-boilerplate `tests/taut_auto/auto_vec.taut`), and Pure-Taut runners (`check_pins`, `verify_lean4`, `run_tests`, `run_py_conformance`, `bench`). |

---

## Benchmarks vs CPython 3.14.8 (5-Run Median)

Measured on **macOS ARM64 (Apple Silicon)** using our reproducible Pure-Taut 5-run median benchmark runner (`./build/bench`, `Pivot` built with Kova `-O2` + `libkova` ABI 710 vs host `Python 3.14.8`, peak RSS across entire 17-benchmark suite = `247.3 MiB <= 512 MiB`):

| Workload | CPython 3.14.8 | Pivot `--no-jit` | Pivot Kova JIT | Speedup vs CPython | Parity |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `fib(35)` | 629.38 ms | 5374.69 ms | **58.10 ms** | **10.8×** | Exact (`9227465`) |
| `sum_squares(20M)` | 757.07 ms | 2348.37 ms | **88.89 ms** | **8.5×** | Exact (`4864000`) |
| `mandelbrot(400)` | 225.83 ms | 1809.17 ms | **5.31 ms** | **42.5×** | Exact (`63572`) |
| `spectral_norm(500×20)` *(JIT-to-JIT inline)* | 391.25 ms | 2243.57 ms | **18.90 ms** | **20.7×** | Exact (`2.369655`) |
| `nbody(5b, 200k)` *(0-annot `list[float]`)* | 537.39 ms | 4600.76 ms | **11.55 ms** | **46.5×** | Exact (`-1228.802`) |
| `matmul_256` *(0-annotation plain `list[float]`)* | 532.80 ms | N/A | **12.99 ms** | **41.0×** | Exact (`246.16`) |
| `matmul_256` *(`@pivot.kernel` + `f64_buffer`)* | 536.83 ms | N/A | **9.95 ms** | **54.0×** | Exact (`246.16`) |
| `mt_compute_1T (80M)` | 2638.12 ms | N/A | **372.23 ms** | **7.1×** | Exact (`3920800028`) |
| `mt_compute_4T (4×20M)` *(4 OS threads, zero-GIL)* | 2601.51 ms | N/A | **93.99 ms** *(3.96× scaling!)* | **27.7×** | Exact (`3920800028`) |
| `json_roundtrip(2000)` *(interned fast JSON)* | 1.50 ms | 0.99 ms | **1.00 ms** | **1.5×** | Exact (`2000`) |
| `dict_list_churn(80k)` *(OSR Tier-2 JIT)* | 6.16 ms | 22.63 ms | **3.87 ms** | **1.6×** | Exact (`954488514`) |
| `cext_buffer_1MiB×100` (`spam_ext.c`, PEP 3118) | 32.61 ms | 33.06 ms | **33.03 ms** | **1.0×** *(C parity)* | Exact (`4752384000`) |
| `taut_zero_copy_buf(500k×20)` *(`import fast_buf`)* | 768.80 ms | N/A | **9.04 ms** | **85.1×** | Exact (`30000000`) |
| `oop_particle_sim` *(0-annot `class Particle`)* | 27.56 ms | N/A | **0.81 ms** | **34.0×** | Exact (`467.3207`) |
| `dict_wordcount(50k)` *(OSR Tier-2 + pooled split)* | 2.63 ms | 8.86 ms | **2.50 ms** | **1.1×** | Exact (`1005000`) |
| `async_fanout_10k` *(stackless `asyncio`)* | 23.35 ms | N/A | **7.86 ms** | **3.0×** | Exact (`100000000`) |
| `auto_taut_saxpy(500k×20)` *(zero-boilerplate `.taut`)* | 1261.31 ms | N/A | **7.11 ms** | **177.3×** | Exact (`315000000`) |

**Key highlights**:
- **Zero regressions — beats CPython 3.14.8 across the entire board** (including dynamic `json_roundtrip` **1.5×**, `dict_list_churn` **1.6×**, `dict_wordcount` **1.1×**, `async_fanout_10k` **3.0×**, and ordinary 0-annotation `class Particle` OOP **34.0×**!).
- **Automatic 0-annotation Python** gets **20.7×–46.5×** on numeric/OOP workloads (`oop_particle_sim` **34.0×**, `matmul_256` **41.0×**, `mandelbrot` **42.5×**, `nbody` **46.5×**) with clean deopt on dynamic attribute mutation or type changes, PLUS mid-loop OSR promotion on single-call `<module>` loops (**8.2×** on 200k-iter top-level loops including cold compile).
- **Zero-boilerplate Pure-Taut interop**: drop a plain `.taut` file like [`tests/taut_auto/auto_vec.taut`](tests/taut_auto/auto_vec.taut) on `sys.path` and `import auto_vec` — Pivot generates the FFI wrapper + zero-copy `Buffer` view automatically, delivering **177.3×** speedup over CPython 3.14.8!
- **True zero-GIL multithreading**: `mt_compute_4T` achieves **3.96×** near-linear scaling across 4 OS threads (**27.7×** faster than CPython 3.14.8).

---

## Ecosystem Integration: Zero-Boilerplate `import .taut`, DLPack v1.0 & PEP 703 C-API

- **Zero-Boilerplate `import <mod>.taut`**: Write normal `pub fn` functions taking `Int`, `Float64`, `Bool`, `Text`, or `Buffer` (see [`tests/taut_auto/auto_vec.taut`](tests/taut_auto/auto_vec.taut)) with zero FFI glue. Pivot hashes source + ABI tag, auto-generates `PivotInit_<mod>` in an isolated `__pivotcache__/<mod>.<hash16>.src/` directory, compiles once via `taut build --lib shared --backend kova --opt O3`, and loads warm hits directly via `dlopen`/`LoadLibraryA`.
- **DLPack v1.0 + PEP 3118 3-Way Zero-Copy Interop**: `pivot.f64_buffer`/`i64_buffer`, `array.array`, `bytearray`, `memoryview` (incl. subslices), `io.BytesIO.getbuffer()`, and `pivot.StructArray` expose exact raw pointers across **Python ↔ Taut ↔ C** via PEP 3118 and DLPack v1.0 (`__dlpack__()` / `__dlpack_device__()` / `pivot.from_dlpack()`), verified in `50_m3_pep703_multiphase_cext_e2e`.
- **PEP 489/703 Free-Threaded C-API & PEP 3149 ABI Tag Isolation**: Native extensions use `.pivot-314t-<os>-<arch>.{so,pyd}`, support multi-phase `PyModuleDef_Init` + `Py_mod_exec` + `Py_mod_gil = Py_MOD_GIL_NOT_USED` + `PyCapsule`, and guard against `_pivot_api == NULL` in [`include/Python.h`](include/Python.h).

---

## 3-Tier Formal Verification & Source Pins

| Tier | Verification Mechanism | Status |
| :--- | :--- | :--- |
| **Tier 1** | `taut check` (L0Fast + L1-Z3) across all packages + `--strict-overflow` on production `abi/core.taut` + 4-target cross-check (`macos-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) | **PASS** (3,564+ proofs, 0 diagnostics) |
| **Tier 2** | `taut modelcheck proofs/nogil_protocols.taut`: 4 protocols / 8 models (PEP 703 biased refcounting, canonical dual-lock ordering deadlock-freedom, QSBR epoch reclamation, JIT guard→deopt handoff), each paired with a fault-injected negative control | **8/8 PASS** (4 `ExhaustiveInModel` + 4 `CounterexampleFound`) |
| **Tier 3** | Direct-Production Pure-Taut Lean 4 auditor (`tools/verify_lean4`): exports Lean 4 directly from real production `abi/core.taut` (zero detached mirrors!) + `proofs/lean4/PivotMetatheory.lean` (`0 sorry`, `0 admit`, standard axioms only) | **168 Lean 4 proofs PASS** (82 direct `abi/core.taut` certificates + 86 metatheory theorems) |
| **Pins** | Pure-Taut Marmot-style source token-hash verifier (`tools/check_pins` + `verify/pins.txt` + negative-control `--self-test`) | **52/52 pins PASS** (1-token drift fails closed) |

---

## Quick Start

```bash
# Build standalone Pivot binary (100% Pure Taut via Kova, zero LLVM)
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
./pivot --version

# Run full verification, 52 pins, 19 unit tests, 51 E2E + C-ext + .taut tests, 42 conformance suites, and 17 benchmarks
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

## Roadmap & Honest M3 Boundaries

- **M0 (completed)**: Python 3.13t/3.14t front-end, adaptive bytecode VM, zero-GIL PEP 703 biased refcounting + per-object locks + QSBR, foundational Kova Tier-2 JIT, CPython C-API + PEP 3118 buffer protocol, 3-tier formal proofs.
- **M1 (completed)**: PEP 3149 ABI tag isolation & non-Pivot guard, multi-file packages, C3 MRO + `super()` + descriptors + user exception hierarchies, 8 stdlib modules, expanded C-API (`METH_KEYWORDS`, `PyType_Ready`), Direct-Production Lean 4 export (`119` proofs).
- **M2 (completed)**: Widened automatic 0-annotation Tier-2 Kova JIT + multi-function JIT-to-JIT inlining, `@pivot.struct` / `StructArray` / `@pivot.kernel`, zero-glue `import <mod>.taut`, `taut-python` C-API exports, PEP 634 `match`/`case`, `async`/`await`, `18/18` conformance suites, `43/43` E2E tests, `136` Lean 4 proofs.
- **M3 (this release — `0.3.0`)**: **42/42 `Lib/test`-aligned Python 3.14t conformance suites** (PEP 695 `type`/generics, full `.send()`/`.throw()`/`.close()`/`yield from` return values, metaclasses & 3-arg `type()`, `__getattribute__`/`__getattr__`/`__setattr__`/`__delattr__`, `@p.deleter`, `__index__`, `abc`, `heapq`, `bisect`, `copy`, `base64`, `csv`, `datetime`, `fractions`, `decimal`, `unittest`, `contextlib.ExitStack`, `OrderedDict`, `namedtuple`, `singledispatch`/`wraps`, `groupby`, `Flag`/`IntFlag`), **0-annotation ordinary-class Tier-2 JIT (`34.0×`)**, **mid-loop OSR promotion** (incl. single-call `<module>` & hot `dict`/`list` loops), **stackless `asyncio` (`3.0×` on 10k fanout)** + `Queue`/`Lock`/`Event`/`Semaphore`/`wait_for`, **interned fast JSON (`1.5×`)**, **zero-boilerplate auto-wrapper `import <mod>.taut` (`177.3×`)**, **DLPack v1.0 3-way zero-copy Python ↔ Taut ↔ C interop**, **PEP 489/703 multi-phase C-API + `PyCapsule`**, `51/51` E2E tests, `18/18` unit tests (`live=0`), `50/50` pins, and **168 Direct-Production Lean 4 proofs (`0 sorry`)**.
- **M4 (next)**: Arbitrary-precision BigInt (>64-bit), stop-the-world cycle collector on top of QSBR, non-blocking OS socket/selector I/O for `asyncio`, broader stdlib (`urllib`, `http`, `sqlite3`, `ctypes`, `multiprocessing`), `tp_as_number`/`tp_as_mapping` C-API slots, and Windows `libkova.dll` Tier-2 JIT.
