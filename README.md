# Pivot

**A formally verified, free-threaded (`Py_GIL_DISABLED=1`) Python 3.13t/3.14t+ runtime & Tier-2 native JIT written in 100% Pure Taut + Kova — zero GIL, zero LLVM, zero C runtime.**

[![CI](https://github.com/taut-lang/pivot/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/pivot/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.3.0)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-2%2C529%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/PivotMetatheory.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-100.00%25%20%C2%B7%2019%2F19%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![Free-Threaded 3.14t](https://img.shields.io/badge/Python-3.14t%20Zero--GIL-3776ab)](docs/CONFORMANCE.md)

Pivot targets **Python 3.13t/3.14t+ free-threading exclusively** (PEP 703 biased refcounting + QSBR, PEP 750 `t"..."`, PEP 649 lazy annotations, PEP 654 `except*`, PEP 695 type params), accelerates ordinary 0-annotation Python up to **409× faster than CPython 3.14.8** via its Kova Tier-2/OSR JIT, mounts unmodified official CPython 3.14 `Lib/*.py`, and certifies **100.00%** of its safe runtime and JIT functions.

---

## Why Pivot?

- **True Zero-GIL Python 3.14t+ in Pure Taut**: Built from scratch with 64-bit quiet-NaN-boxed `PyVal`, 40 B C-ABI `PyObject` with PEP 703 biased refcounting + QSBR epoch reclamation, per-object locks, compact inline `__slots__` (`-53%` Peak RSS on `float_bench`), and borrow-free SWAR64 UTF-8/lexer/JSON scanners (`bytes.decode("utf-8")` **`1.53×` faster** than CPython's C decoder).
- **Mojo-Class Speed on Plain Unmodified Python**: Kova Tier-2 `v128` SIMD/FMA + hoisted BCE + Granlund-Montgomery `SMULH` + 4-way PIC OOP + mid-loop OSR beats CPython 3.14.8 on **10 / 10** external leaderboard workloads (**`409.9×`** on 0-annotation `matmul_256`, **`94.4×`** on `nbody`, **`20.5×`** on `spectral_norm`, **`9.4×`** on `fannkuch`, **`6.4×`** on 5,000-post `related_post_gen`) with **`0` deopts** and **4.2× faster cold startup** (`4.73 ms` vs `19.94 ms`).
- **Mounts Unmodified CPython 3.14 `Lib/*.py` Directly**: `--stdlib` / `--stdlib-strict` loads **48 / 48** target official `Lib/*.py` modules with zero shadowing (`24 / 24` 0-byte diff probes) and passes **171** official `Lib/test` unittest suites (`9,120` executed methods, `0 FAIL`, `0 XPASS`) plus **52 / 52** differential Python 3.14t suites.
- **3-Way Zero-Copy Interop (`Python <-> C <-> .taut`)**: Supports PEP 489/703 multi-phase CPython 3.14t C extensions ([`include/Python.h`](include/Python.h)), DLPack v1.0 (`__dlpack__` / `pivot.from_dlpack`), PEP 3118 `memoryview`, and zero-boilerplate `import <mod>.taut` auto-compiled via Kova `-O3` ([`tests/taut_auto/auto_vec.taut`](tests/taut_auto/auto_vec.taut)).
- **Full-Repo 100.00% Formal Certification**: **`19 / 19 LOCKED_100`** (`4,268+` safe functions, `0 ALLOWLIST`), **`2,529`** `0-sorry` Lean 4.36.0 theorems (`1,138` direct-exported + `1,391` metatheory, **`297`** `@verify.unique_result` ABI kernels), **`22 / 22`** `@verify.model_check` zero-GIL/QSBR/JIT models, and **`257 / 257`** live-wired `@verify.lean` + **`500 / 500`** SHA-256 pins.

---

## 30-Second Quickstart

**Prerequisites**: [Taut](https://github.com/taut-lang/taut) (`>= 0.6.1`), [Kova](https://github.com/taut-lang/kova) (`kova`, `libkova`), and optionally Lean 4 (`v4.36.0`) / `python3` (3.14t for differential tests).

```bash
# 1. Build standalone Pivot binary (100% Pure Taut via Kova -O2, ~4.2 MiB, zero LLVM)
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
./pivot --version

# 2. Run unmodified Python 3.14t scripts (Tier-2 JIT + OSR enabled by default)
./pivot -c 'print(sum(i * i for i in range(1000)))'
./pivot --jit-stats tests/benchmarks/nbody.py

# 3. Run unit tests (live=0), E2E/conformance, and formal verification gates
taut test tests/unit_test.taut --backend kova
taut modelcheck proofs/nogil_protocols.taut
taut modelcheck proofs/parallel_protocols.taut
taut build tools/verify_lean4/main.taut --backend kova --opt O2 -o build/verify_lean4 && ./build/verify_lean4
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench && ./build/bench --leaderboard
```

### Zero-Boilerplate `import <mod>.taut` & Zero-Copy DLPack v1.0

Write ordinary Pure-Taut functions over `Buffer` with zero `PyModuleDef` / `extern "C"` glue — Pivot hashes source + PEP 3149 ABI tag, auto-generates the bridge, compiles once at Kova `-O3` into `__pivotcache__/`, and shares exact raw memory pointers across **Python <-> `.taut` <-> C**:

```taut
// Zero-boilerplate .taut kernel (see tests/taut_auto/auto_vec.taut) — imported directly via `import auto_vec`
pub fn saxpy(a Float64, x Buffer, y Buffer) Float64 {
    let n = if x.count_f64() < y.count_f64() { x.count_f64() } else { y.count_f64() }
    var acc = 0.0
    for i in 0..n {
        let v = a * x.f64_at(i) + y.f64_at(i)
        y.set_f64(i, v)
        acc = acc + v
    }
    acc
}
```

### Core CLI Flags

| Flag | Purpose |
|---|---|
| `pivot [file.py] [-c CODE]` | Execute Python 3.13t/3.14t+ with Kova Tier-2 SIMD/FMA JIT + OSR enabled |
| `--stdlib <dir>` / `--stdlib-strict` | Mount unmodified official CPython 3.14 `Lib/*.py` directly (zero shadowing) |
| `--no-jit` / `--jit-stats` | Force register-hot adaptive bytecode VM or print JIT compilation & deopt counters |

---

## Verified Performance & Footprint Scorecard

Measured on **Apple M4 Max (`arm64`, macOS)** via Pure-Taut `./build/bench --leaderboard` (interleaved 5-run median alternating order, `/usr/bin/time -l`, **100% exact / 0-byte JSON output parity**, `0` JIT deopts) against **CPython 3.14.8**. Full Tier-3 SWAR64, `--no-jit`, and microbenchmark tables live in **[`docs/LEADERBOARDS.md`](docs/LEADERBOARDS.md)**.

| Benchmark (Unmodified Python) | CPython 3.14.8 | Pivot `-O2` (Kova JIT) | Speedup | Peak RSS (CPython vs Pivot) | Parity |
|---|---:|---:|---:|---:|---|
| `matmul_256` (0-annot dense FP64) | 571.45 ms | **1.39 ms** | **409.9×** | 22.0 vs **14.5 MiB** | Exact |
| `nbody (50k)` (`bm_nbody`) | 285.35 ms | **3.02 ms** | **94.4×** | 15.0 vs **12.7 MiB** | Exact |
| `hw_bitmanip (4M)` (`bit_count`/`bit_length`) | 485.69 ms | **5.43 ms** | **89.5×** | 14.6 vs **11.6 MiB** | Exact |
| `hw_fp_intrinsics (2M)` (`sqrt`/`fma`/`floor`) | 486.92 ms | **6.50 ms** | **74.9×** | 14.6 vs **11.7 MiB** | Exact |
| `spectral_norm (130)` (`bm_spectral_norm`) | 93.10 ms | **4.54 ms** | **20.5×** | 14.7 vs **11.7 MiB** | Exact |
| `fannkuch (9)` (`bm_fannkuch`) | 227.38 ms | **24.25 ms** | **9.4×** | 14.6 vs **12.7 MiB** | Exact |
| `related_post_gen` (5,000 posts) | 501.14 ms | **78.06 ms** | **6.4×** | **29.8** vs 41.6 MiB | **0-byte JSON diff** |
| `richards (3)` (`bm_richards`) | 87.13 ms | **22.09 ms** | **3.9×** | **15.5** vs 23.0 MiB | Exact |
| `float_bench (100k)` (inline `__slots__`) | 37.72 ms | **9.98 ms** | **3.8×** | 31.5 vs **23.5 MiB** | Exact |
| Cold startup (`-c "pass"`) | 19.94 ms | **4.73 ms** | **4.2×** | 14.3 vs **5.8 MiB** | Exact |

> **Honest Pre-1.0 Gaps**: Pivot is pre-1.0 (`v0.3.0`). When JIT is disabled (`--no-jit`), CPython 3.14's computed-goto C interpreter remains `~6–10×` faster (`fib(32)`: `2,452 ms` vs `365 ms`); `json.loads` throughput (`50.4 MB/s` vs CPython's C `_json.c` `203.3 MB/s`) still pays per-object allocation overhead; remaining `Lib/test` `xfail` suites (bytecode `dis`, full Unicode/CJK tables, `re` backreferences, `socket`/`ssl`/`sqlite3`/`ctypes`) and Windows `libkova.dll` Tier-2 JIT are tracked in [`docs/CONFORMANCE.md`](docs/CONFORMANCE.md).

---

## Formal Verification Architecture

Pivot verifies its zero-GIL memory model, NaN-boxing ABI, SWAR64 codecs, and Tier-2/OSR deoptimization guards directly from production `abi/` kernels under strict `D-53` reporting:

```mermaid
flowchart LR
    PY["Python 3.14t (.py) + .taut + C-Ext"] --> FRONT["front/ + compiler/ (SWAR64 Lexer + Bytecode)"]
    FRONT --> VM["vm/ (Register-Hot Adaptive VM + OSR)"]
    VM --> JIT["jit/ (Kova Tier-2 v128 SIMD/FMA + PIC + OSR)"]
    VM --> RT["runtime/ + capi/ (Zero-GIL PEP 703 + QSBR + DLPack)"]
    JIT --> RT

    ABI["abi/ (297 @verify.unique_result Production Kernels)"] --> VM
    ABI --> JIT
    ABI --> RT

    T1["Tier 1: Taut L0/L1-Z3 (100.00% Safe, 19/19 LOCKED_100)"] -.-> RT
    T2["Tier 2: ModelCheck (22/22 Zero-GIL, QSBR & JIT Models)"] -.-> RT
    T3["Tier 3: Lean 4.36.0 (2,529 Theorems, 0 sorry)"] -.-> ABI
    PINS["Source Pins (257 @verify.lean + 500 SHA-256)"] -.-> T3
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + `tools/check_proof_coverage` | **`100.00%` safe (`4,268+` fns)** · **`19 / 19 LOCKED_100`** · **`0 ALLOWLIST`** | Unified `D-08` overflow/cast checks, `@linear` `QsbrLockGuard`/`QsbrDetachedList`, A-10 unsafe confinement, `0` user `W0466` |
| **Tier 2 · Protocol Model Checking** | `taut modelcheck proofs/{nogil,parallel}_protocols.taut` | **`22 / 22` PASS** (exhaustive safety + fault-injected negative controls) | PEP 703 biased refcount, dual-lock ordering, 256-slot QSBR teardown/spawn gate, JIT guard-to-deopt handoff, parallel `prange` |
| **Tier 3 · Direct-Production Lean 4** | `tools/verify_lean4` (`Lean v4.36.0` + `lake build`) | **`2,529` audited theorems · `0 sorry`** (`1,138` direct-exported + `1,391` metatheory) | Standard axioms `[propext, Classical.choice, Quot.sound]` only; **`297`** `@verify.unique_result` kernels; `72/72` anti-theatre controls rejected |
| **Source-to-Proof Pinning & KIR** | `taut verify-proofs --strict-wired` + `tools/check_pins` | **`257 / 257`** live-wired `@verify.lean` + **`500 / 500`** SHA-256 pins | 1-token tamper fails closed; A-09 `-O0`/`-O2` lock-CFG KIR gate (`57` lock fns, `0` violations) |
| **Conformance & Unit Suites** | `taut test` + `run_tests` + `run_py_conformance` + `run_libtest` | **`72/72`** unit (`live=0`), **`60/60`** E2E, **`52/52`** differential, **`171`** `Lib/test` (`9,120` methods) | Tested across Kova & LLVM AOT on macOS, Linux, and Windows CI |

---

## Documentation & Ecosystem

### Project Docs
- **[External Leaderboards & Tier-3 Velocity (`docs/LEADERBOARDS.md`)](docs/LEADERBOARDS.md)** — Full 10-benchmark CPython 3.14.8 comparison, SWAR64 throughput, and `--no-jit` numbers.
- **[Python 3.14t Conformance Matrix (`docs/CONFORMANCE.md`)](docs/CONFORMANCE.md)** — All 52 differential suites, PEP 3149/489/703 C-API, DLPack v1.0, and official `Lib/test` coverage.
- **[CPython 3.14t Free-Threaded C-API Header (`include/Python.h`)](include/Python.h)** — 60-slot cross-platform C-API with non-Pivot `NULL` guard.
- **[Zero-Boilerplate `.taut` Extension Example (`tests/taut_auto/auto_vec.taut`)](tests/taut_auto/auto_vec.taut)** — Native Kova `-O3` kernel imported directly from Python.

### Taut Ecosystem
- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** — Pure-Taut formally verified systems language & self-hosting compiler.
- **[`taut-lang/kova`](https://github.com/taut-lang/kova)** — Zero-LLVM native codegen & `libkova` Tier-2 JIT engine.
- **[`taut-lang/carve`](https://github.com/taut-lang/carve)** — Verified standalone C/C++ compiler for building C extensions without LLVM.
- **[`taut-lang/taut-kit`](https://github.com/taut-lang/taut-kit)** — Shared zero-dep Pure-Taut compiler and verification foundation libraries.
- **[Live Taut Arena Dashboard](https://taut-lang.github.io/taut-arena/)** · **[Live Taut Leaderboards](https://taut-lang.github.io/taut-leaderboards/)** — Continuous cross-ecosystem verification and benchmark tracking.

---

## Contributing & License

Contributions are welcome — run `taut fmt --check`, `tools/check_proof_coverage`, `tools/check_pins --self-test`, `tools/verify_lean4`, and `taut test tests/unit_test.taut --backend kova` before opening a PR.
All changes must preserve `19/19 LOCKED_100` (`0 ALLOWLIST`) and `0 sorry` Lean 4 proof invariants.
See the [`taut-lang`](https://github.com/taut-lang) organization and repository metadata for licensing details.
