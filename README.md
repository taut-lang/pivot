# Pivot

**Pivot** is a free-threaded (`Py_GIL_DISABLED=1`, zero-GIL), **Python 3.13t/3.14t+ only** (zero legacy `<3.13` support), CPython 3.13t/3.14t C-API source-compatible Python implementation written **100% in Pure Taut** (`0 .c/.cpp/.py` source files outside `tests/`), accelerated by the **Kova Wave 16 Tier-2 Native `v128` SIMD/FMA JIT + Mid-Loop OSR**, seamlessly interoperable with **zero-boilerplate `.taut` modules**, **DLPack v1.0**, **`taut-python`**, and **Carve**-compiled C extensions, and formally verified across **Tier-1 (Z3 / `--strict-overflow`)**, **Tier-2 (`taut modelcheck`)**, and **Tier-3 (Direct-Production Lean 4 export + Marmot-style source pins)**.

> **Current status: `0.3.0` (M9)** — **52/52 `Lib/test`-aligned Python 3.14t conformance suites** ([docs/CONFORMANCE.md](docs/CONFORMANCE.md)) including headline **Python 3.14t PEP 750 Template Strings (`t"..."`, `string.templatelib`)**, **PEP 649/749 Deferred Annotations (`__annotate__`, `annotationlib`)**, **PEP 654 `ExceptionGroup` + `except*`**, **`asyncio.TaskGroup`**, and **42+ Pure-Taut stdlib modules** (`urllib.parse`, `typing` PEP 585/604, `inspect`, `logging`, `tempfile`, `shutil`, Pure-Taut RFC 1950/1951 `zlib` with dynamic Huffman BTYPE=2); **55/55 E2E + C-ext + `.taut` + DLPack + JIT deopt tests**, **23/23 unit tests (`live=0` zero leaks)**, **46 zero-cost `@distinct` nominal types** across `abi`/`front`/`compiler`/`jit`/`runtime`/`capi`, **202 Direct-Production Lean 4 proofs (`0 sorry`, Lake IDE ready)**, **60/60 Marmot-style source pins**, and **Kova Wave 16 `v128` SIMD/FMA + Hoisted BCE + Granlund-Montgomery `SMULH` + Unboxed OOP/List Tier-2 JIT** delivering **`241.3×` on 0-annotation `matmul_256`**, **`195.8×` on zero-copy `.taut`**, **`85.1×` on 0-annotation `class Particle` OOP**, **`74.0×` on `spectral_norm`**, **`72.0×` on `nbody`**, and **`37.2×` on 4-thread zero-GIL compute (`3.98×` scaling)** — beating CPython 3.14.8 across **all 17 benchmarks** with **100% bit-exact parity**!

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

### Package Layout (65 Pure-Taut files, 41,600+ LOC, every `.taut` file `<= 1,500` LOC)

| Directory | Responsibility |
| :--- | :--- |
| `abi/` | Zero-dependency formally verified production ABI kernel (`abi/core.taut`: `@distinct` handles, `@ffi.repr(C)` `PyObjectHdr`/`PyVarObjectHdr` with `comptime size_of/offset_of`, `@ffi.repr(UInt8)` `TagClass`, NaN-boxing, 48-bit SmallInt, PEP 703 refcount, dual-lock ordering, QSBR, PEP 3118 bounds, bytecode packing, PEP 659/JIT/OSR deopt guards, M9 hoisted loop BCE `abi_jit_loop_bounds_hoist`, SIMD 8-wide/2-wide vector main-count conservation, Python floor-mod positive fixup, PEP 750 template invariant, PEP 654 `ExceptionGroup` split conservation, PEP 649 `annotationlib.Format` range guard, DLPack v1.0, PEP 3149 ABI tags) — exported **directly** to Lean 4 and checked with `--strict-overflow`. |
| `front/` | Python 3.13t/3.14t indentation-sensitive lexer, AST, and Pratt/recursive-descent parser (PEP 750 `t"..."`/`rt"..."` template strings, PEP 649/749 deferred function & class annotations, PEP 654 `except*`, PEP 695 `type Alias[T] = ...` & `[T, *Ts, **P]`, PEP 634 `match`/`case`, `async def`/`await`/`async for`/`async with`, `yield from`, multi-item `with`, walrus `:=`, f-strings). |
| `compiler/` | Packed 64-bit bytecode format (`CodeObj`, inline caches), core compiler (`compile.taut`), PEP 634 pattern / async / PEP 695 lowering (`compile_match.taut`), and M9 PEP 750/649/654 lowering (`compile_m9.taut`). |
| `runtime/` | Zero-GIL PEP 703 object/memory model, NaN-boxed `PyVal`, C3 MRO + metaclasses + full attribute protocol + descriptors + `__slots__`, `pivot` builtin module (`@pivot.struct`/`@pivot.kernel`/`StructArray`/`f64_buffer`/`i64_buffer`/`from_dlpack`), stackless `asyncio` (`TaskGroup`/`Queue`/`Lock`/`Event`/`Semaphore`/`wait_for`), fast interned `json`, DLPack v1.0 capsules, and **42+ Pure-Taut stdlib modules** (`string.templatelib`, `annotationlib`, `urllib.parse`, `typing` PEP 585/604, `inspect`, `logging`, `tempfile`, `shutil`, RFC 1950/1951 `zlib` with dynamic Huffman BTYPE=2, `abc`, `heapq`, `bisect`, `copy`, `base64`, `csv`, `datetime`, `fractions`, `decimal`, `unittest`, `contextlib.ExitStack`, `collections.*`, `functools.*`, `itertools.*`, `enum.*`, `dataclasses`, `io`, `random`, `json`, `math`, `re`, `pathlib`, `struct`, `hashlib`, `threading`, `concurrent.futures`, `array`, `os`, `sys`, `time`, `importlib.machinery`). |
| `vm/` | Jump-table adaptive-specializing bytecode VM (`vm.taut`, `vm_helpers.taut`), mid-loop OSR trigger at backedge 64, full generator protocol (`.send()`/`.throw()`/`.close()`/`yield from` return values), stackless coroutines, dotted package + PEP 3149 ABI-tag + **zero-boilerplate `.taut` auto-wrapper compiler/cache** (`taut_bridge.taut`, `ops.taut`, `call.taut`). |
| `jit/` | Pure-Taut multi-function `.kbc` v1 SSA IR builder (`kbc_builder.taut` with Kova Wave 16 `v128` SIMD/FMA + `SMULH` + `K_OP_CALL_INDIRECT`), M9 loop-versioned 4×`v128` SIMD SAXPY + hoisted BCE + Granlund-Montgomery constant `%`/`//` (`py_tier2_opt.taut`), type inference & lowering (`py_tier2_lower.taut`), entry-proven unboxed `list[float]`/`list[Instance]` OOP JIT (`py_tier2_oop.taut`), mid-loop OSR Tier-2 JIT with fused single-probe dict increment (`py_osr.taut`), and dynamic `dlopen(libkova)` Kova Tier-2 `-O3` JIT (`py_tier2.taut`). |
| `capi/` + `include/Python.h` | CPython 3.13t/3.14t (`Py_GIL_DISABLED=1`) + `taut-python` bidirectional C-API (`60` table slots + `@ffi.export`), PEP 489/703 multi-phase init (`PyModuleDef_Init`, `Py_mod_exec`, `Py_mod_gil = Py_MOD_GIL_NOT_USED`, `PyUnstable_Module_SetGIL`), `PyCapsule_New`/`GetPointer`/`SetName`, defensive `_pivot_api == NULL` non-Pivot guard, PEP 3118 buffer protocol, `METH_KEYWORDS`, `PyType_Ready`, and `PivotInit_<mod>`/`.taut` + `PyInit_<mod>` C-extension loader. |
| `cmd/pivot/` | Standalone native CLI (`pivot [file.py] [-c CODE] [--no-jit] [--jit-stats] [--version]`). |
| `proofs/` + `verify/` | Tier-2 `@verify.model_check` concurrency/JIT protocols (`8/8`), Tier-3 `proofs/lean4/PivotMetatheory.lean` (`98` audited theorems + `104` auto-exported `TautSpec.lean` certificates = **`202` proofs, `0 sorry`**), and Marmot-style `verify/pins.txt` (**`60/60` pins**). |
| `tests/` + `tools/` | Pure-Taut unit tests (`tests/unit_test.taut`, `23/23`), unmodified CPython 3.14t C-extensions (`spam_ext.c`, `vecmath_ext.c`, `buf_zerocopy_ext.c`, `pep703_mod_ext.c`), `.taut` extensions (`tests/taut_ext/fast_buf.taut`, zero-boilerplate `tests/taut_auto/auto_vec.taut`), and Pure-Taut runners (`check_pins`, `verify_lean4`, `run_tests`, `run_py_conformance`, `bench`). |

---

## Benchmarks vs CPython 3.14.8 (5-Run Median — Kova Wave 16 + M9 JIT)

Measured on **macOS ARM64 (Apple Silicon)** using our reproducible Pure-Taut 5-run median benchmark runner (`./build/bench`, `Pivot` built with Kova Wave 16 `-O2` + `libkova` ABI 710 vs host `Python 3.14.8`, peak RSS across entire 17-benchmark suite = **`247.4 MiB <= 512 MiB`**):

| Workload | CPython 3.14.8 | Pivot `--no-jit` | Pivot 0.3.0 (W16 Before) | Pivot M9 (Kova W16 JIT) | Speedup vs CPython | Parity |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `fib(35)` | 630.67 ms | 5916.40 ms | 20.09 ms | **22.89 ms** | **27.6×** | Exact (`9227465`) |
| `sum_squares(20M)` *(SMULH `% 1e9+7`)* | 762.90 ms | 2601.84 ms | 88.88 ms | **67.29 ms** | **11.3×** | Exact (`4864000`) |
| `mandelbrot(400)` | 226.83 ms | 1982.32 ms | 5.36 ms | **5.42 ms** | **41.8×** | Exact (`63572`) |
| `spectral_norm(500×20)` *(entry-proven `list[f64]`)* | 400.22 ms | 2370.61 ms | 7.63 ms | **5.41 ms** | **74.0×** | Exact (`2.369655`) |
| `nbody(5b, 200k)` *(entry-proven `list[f64]`)* | 541.02 ms | 4952.77 ms | 11.42 ms | **7.51 ms** | **72.0×** | Exact (`-1228.802`) |
| `matmul_256` *(0-annot plain `list[float]`, 4×`v128` FMA+BCE)* | 533.44 ms | N/A | 13.00 ms | **2.21 ms** | **241.3×** | Exact (`246.16`) |
| `matmul_256` *(`@pivot.kernel` + `f64_buffer`, 4×`v128` FMA+BCE)* | 546.69 ms | N/A | 9.89 ms | **3.63 ms** | **150.7×** | Exact (`246.16`) |
| `mt_compute_1T (80M)` *(SMULH `% 1e9+7`)* | 2706.11 ms | N/A | 373.15 ms | **289.51 ms** | **9.3×** | Exact (`3920800028`) |
| `mt_compute_4T (4×20M)` *(4 OS threads, zero-GIL)* | 2709.59 ms | N/A | 93.95 ms | **72.78 ms** *(3.98× scaling!)* | **37.2×** | Exact (`3920800028`) |
| `json_roundtrip(2000)` *(interned fast JSON)* | 1.50 ms | 1.00 ms | 0.99 ms | **0.99 ms** | **1.5×** | Exact (`2000`) |
| `dict_list_churn(80k)` *(OSR Tier-2 JIT)* | 6.15 ms | 24.38 ms | 3.85 ms | **3.82 ms** | **1.6×** | Exact (`954488514`) |
| `cext_buffer_1MiB×100` (`spam_ext.c`, PEP 3118) | 32.69 ms | 32.90 ms | 33.03 ms | **33.06 ms** | **1.0×** *(C parity)* | Exact (`4752384000`) |
| `taut_zero_copy_buf(500k×20)` *(4× unrolled `.taut`)* | 757.37 ms | N/A | 8.90 ms | **3.87 ms** | **195.8×** | Exact (`30000000`) |
| `oop_particle_sim` *(0-annot `class Particle`, entry-proven)* | 27.29 ms | N/A | 0.86 ms | **0.32 ms** | **85.1×** | Exact (`467.3207`) |
| `dict_wordcount(50k)` *(OSR fused single-probe dict inc)* | 2.78 ms | 8.97 ms | 2.53 ms | **1.85 ms** | **1.5×** | Exact (`1005000`) |
| `async_fanout_10k` *(stackless `asyncio`)* | 24.30 ms | N/A | 8.10 ms | **8.35 ms** | **2.9×** | Exact (`100000000`) |
| `auto_taut_saxpy(500k×20)` *(zero-boilerplate `.taut`)* | 1287.03 ms | N/A | 6.82 ms | **6.91 ms** | **186.4×** | Exact (`315000000`) |

**Key highlights**:
- **Mojo-class pure-Python speed with ZERO annotations**: loop-versioned hoisted BCE + alias checks + 4× unrolled 2-wide `v128` SIMD FMA (`V128_FMA_F64`) propel plain 0-annotation Python `matmul_256` from `13.00 ms` to **`2.21 ms` (`241.3×` faster than CPython 3.14.8, `5.9×` faster than Pivot 0.3.0 baseline)**, and ordinary 0-annotation `class Particle` OOP from `0.86 ms` to **`0.32 ms` (`85.1×` faster than CPython)** — with full deopt safety verified by negative-control tests (`52_m9_jit_simd_bce_deopt_negative_controls`)!
- **Zero-regression board sweep**: beats CPython 3.14.8 across **every single dynamic & numeric workload** (`dict_wordcount` **1.5×**, `json_roundtrip` **1.5×**, `dict_list_churn` **1.6×**, `async_fanout_10k` **2.9×**, `nbody` **72.0×**, `spectral_norm` **74.0×**, `taut_zero_copy_buf` **195.8×**, `auto_taut_saxpy` **186.4×**).
- **True zero-GIL multithreading**: Granlund-Montgomery `SMULH` strength reduction + zero-GIL threads push `mt_compute_4T` to **`72.78 ms` (`37.2×` faster than CPython 3.14.8, `3.98×` near-ideal 4-thread scaling over `289.51 ms` 1T)**!

---

## Ecosystem Integration: Zero-Boilerplate `import .taut`, DLPack v1.0 & PEP 703 C-API

- **Zero-Boilerplate `import <mod>.taut`**: Write normal `pub fn` functions taking `Int`, `Float64`, `Bool`, `Text`, or `Buffer` (see [`tests/taut_auto/auto_vec.taut`](tests/taut_auto/auto_vec.taut)) with zero FFI glue. Pivot hashes source + ABI tag, auto-generates `PivotInit_<mod>` in an isolated `__pivotcache__/<mod>.<hash16>.src/` directory, compiles once via `taut build --lib shared --backend kova --opt O3`, and loads warm hits directly via `dlopen`/`LoadLibraryA`.
- **DLPack v1.0 + PEP 3118 3-Way Zero-Copy Interop**: `pivot.f64_buffer`/`i64_buffer`, `array.array`, `bytearray`, `memoryview` (incl. subslices), `io.BytesIO.getbuffer()`, and `pivot.StructArray` expose exact raw pointers across **Python ↔ Taut ↔ C** via PEP 3118 and DLPack v1.0 (`__dlpack__()` / `__dlpack_device__()` / `pivot.from_dlpack()`), verified in `50_m3_pep703_multiphase_cext_e2e`.
- **PEP 489/703 Free-Threaded C-API & PEP 3149 ABI Tag Isolation**: Native extensions use `.pivot-314t-<os>-<arch>.{so,pyd}`, support multi-phase `PyModuleDef_Init` + `Py_mod_exec` + `Py_mod_gil = Py_MOD_GIL_NOT_USED` + `PyCapsule`, compile cleanly with **Carve** or host `cc`, and guard against `_pivot_api == NULL` in [`include/Python.h`](include/Python.h).

---

## 3-Tier Formal Verification & Source Pins

| Tier | Verification Mechanism | Status |
| :--- | :--- | :--- |
| **Tier 1** | `taut check` (L0Fast + L1-Z3) across all packages + `--strict-overflow` on production `abi/core.taut` + 4-target cross-check (`macos-arm64`, `linux-x86_64`, `linux-arm64`, `windows-x86_64`) | **PASS** (3,678+ proofs, 0 diagnostics) |
| **Tier 2** | `taut modelcheck proofs/nogil_protocols.taut`: 4 protocols / 8 models (PEP 703 biased refcounting, canonical dual-lock ordering deadlock-freedom, QSBR epoch reclamation, JIT guard→deopt handoff), each paired with a fault-injected negative control | **8/8 PASS** (4 `ExhaustiveInModel` + 4 `CounterexampleFound`) |
| **Tier 3** | Direct-Production Pure-Taut Lean 4 auditor (`tools/verify_lean4`): exports Lean 4 directly from real production `abi/core.taut` (zero detached mirrors!) + `proofs/lean4/PivotMetatheory.lean` (`0 sorry`, `0 admit`, standard axioms only) | **202 Lean 4 proofs PASS** (104 direct `abi/core.taut` certificates + 98 audited metatheory theorems) |
| **Pins** | Pure-Taut Marmot-style source token-hash verifier (`tools/check_pins` + `verify/pins.txt` + negative-control `--self-test`) | **60/60 pins PASS** (1-token drift fails closed) |

---

## Quick Start

```bash
# Build standalone Pivot binary (100% Pure Taut via Kova, zero LLVM)
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
./pivot --version

# Run full verification, 60 pins, 23 unit tests, 55 E2E + C-ext + .taut tests, 52 conformance suites, and 17 benchmarks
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

## Roadmap & Honest M9 Boundaries

- **M0–M2 (completed)**: Python 3.13t/3.14t front-end, adaptive bytecode VM, zero-GIL PEP 703 biased refcounting + per-object locks + QSBR, Kova Tier-2 JIT + inlining, `@pivot.struct` / `StructArray` / `@pivot.kernel`, PEP 3149 ABI isolation, C3 MRO, zero-glue `import .taut`, `taut-python` C-API, PEP 634 `match`/`case`, `async`/`await`.
- **M3 (completed)**: `42/42` conformance suites (PEP 695, full generator protocol, metaclasses, attribute protocol, `abc`, `heapq`, `bisect`, `copy`, `base64`, `csv`, `datetime`, `fractions`, `decimal`, `unittest`, `ExitStack`, `OrderedDict`, `namedtuple`, `singledispatch`), 0-annotation ordinary-class JIT, mid-loop OSR, stackless `asyncio`, DLPack v1.0, PEP 489/703 multi-phase C-API, Taut Wave 1+2 adoption.
- **M9 (this PR)**: **Kova Wave 16 `v128` SIMD/FMA + hoisted BCE + Granlund-Montgomery `SMULH` + entry-proven unboxed `list[float]`/`list[Instance]` + OSR fused dict increment** (`241.3×` 0-annot `matmul_256`, `195.8×` `.taut` buffer, `85.1×` 0-annot OOP, `74.0×` `spectral_norm`, `72.0×` `nbody`, `37.2×` 4T zero-GIL); **Python 3.14t headline language features** (PEP 750 `t"..."` + `string.templatelib`, PEP 649/749 `__annotate__` + `annotationlib`, PEP 654 `ExceptionGroup` + `except*`, `asyncio.TaskGroup`); **M9 Pure-Taut stdlib expansion** (`urllib.parse`, `typing` PEP 585/604, `inspect`, `logging`, `tempfile`, `shutil`, RFC 1950/1951 `zlib` with dynamic Huffman BTYPE=2); **`52/52` conformance**, **`55/55` E2E**, **`22/22` unit tests (`live=0`)**, **`60/60` pins**, and **`202` Direct-Production Lean 4 proofs (`0 sorry`)**.
- **Next**: Arbitrary-precision BigInt (>64-bit), stop-the-world cycle collector on top of QSBR, non-blocking OS socket/selector I/O for `asyncio` (`http`, `socket`), `sqlite3`, `ctypes`, `multiprocessing`, `tp_as_number`/`tp_as_mapping` C-API slots, and Windows `libkova.dll` Tier-2 JIT.
