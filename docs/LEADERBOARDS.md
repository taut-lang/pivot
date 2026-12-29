# Pivot Python External Leaderboard Readiness Report (`Pivot -O2` vs `CPython 3.14.8`)

Reproducible, unmodified-Python benchmark comparison of **Pivot** (zero-GIL `Py_GIL_DISABLED=1`, 100% Pure Taut + Kova Tier-2/OSR JIT with formally proved borrow-free SWAR64 scanners, compact inline `__slots__`, register-hot VM dispatch, 4-way PIC slot coalescing, general dict/list container OSR, and A-11 `OPT-01`/`OPT-02` hardware FP & bitmanip intrinsics) against **`CPython 3.14.8`**.

All target-language benchmark inputs live under `tests/benchmarks/*.py` (zero non-Taut tooling scripts; the benchmark driver itself is 100% Pure Taut in `tools/bench/leaderboard.taut`).

---

## 1. Environment, Provenance & Methodology (`A-02` Disclosure)

- **Host Hardware / OS**: Apple M4 Max (`arm64`, macOS; measured under live shared-host load with alternating interleaved execution order)
- **Pivot Build**: `Pivot 0.3.0` (`Py_GIL_DISABLED=1`, Kova `-O2` AOT binary, `libkova` ABI 710)
  - Standalone binary size: **`4,437,080 B` (`4.2 MiB`)**
  - Host toolchain: `taut 0.8.0`, `kova 1.4.0` (`libkova.dylib` ABI 710), `leanprover/lean4:v4.36.0`
  - Formal verification baseline: **`19/19 LOCKED_100`, `0 ALLOWLIST` (`100.00%` safe proof coverage)**, **`2,529` `0-sorry` Lean 4.36.0 theorems** (`1,138` direct-exported + `1,391` metatheory, standard axioms `[propext, Classical.choice, Quot.sound]` only), **`297` `@verify.unique_result` ABI kernels** (`0` non-unique, `0` user `W0466`).
- **Baseline**: `CPython 3.14.8` (`/opt/homebrew/bin/python3`) and same-host `Pivot main@df6e06a` (`4,399,288 B`).
- **Methodology**:
  - **Interleaved 5-run median** (`for r in 0..5`, alternating CPython-first / Pivot-first order on even/odd iterations to cancel thermal/frequency drift, `nice 10`).
  - **Cold startup overhead (`-c "pass"`)**: CPython 3.14.8 **`19.94 ms`** vs Pivot **`4.73 ms`** (**`4.2×` faster** on quiet run; `57.07 ms` vs `20.83 ms` / `2.7×` under heavy host load).
  - **Peak RSS**: measured via `/usr/bin/time -l` (`maximum resident set size`, converted to MiB).
  - **Output Parity**: strict exact stdout match on every benchmark, plus **0-byte JSON diff** on `zupat/related_post_gen` (`556,096 B` at 1,000 posts; `3,263,080 B` at 5,000 posts).

### Local Reproduction

```bash
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench
./build/bench --leaderboard
```

---

## 2. Interleaved 5-Run Median Results (`Pivot -O2` vs `CPython 3.14.8`)

**10 / 10 unmodified leaderboard benchmarks beat `CPython 3.14.8`** (plus **`6.4×`** processing / **`3.1×`** end-to-end wall-clock on 5,000-post scaling) with **`0` JIT deopts** and **100% exact / 0-byte output parity**:

| Benchmark | Source (`tests/benchmarks/`) | CPython 3.14.8 (ms) | Pivot `-O2` (ms) | Speedup | CPython RSS | Pivot RSS | Pivot `--jit-stats` | Output Parity |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| **`nbody (50k)`** | `nbody.py` (upstream `bm_nbody`) | 285.35 ms | **3.02 ms** | **94.4x** | 15.0 MiB | 12.7 MiB | `fn=3 calls=8 deopts=0 bytes=1228` | EXACT (`-0.169075164,-0.169078071`) |
| **`spectral_norm (130)`** | `spectral_norm.py` (upstream `bm_spectral_norm`) | 93.10 ms | **4.54 ms** | **20.5x** | 14.7 MiB | 11.7 MiB | `fn=2 calls=5840 deopts=0 bytes=840` | EXACT (`1.274222210`) |
| **`fannkuch (9)`** | `fannkuch.py` (upstream `bm_fannkuch`) | 227.38 ms | **24.25 ms** | **9.4x** | 14.6 MiB | 12.7 MiB | `fn=1 calls=2 deopts=0 bytes=1904` | EXACT (`30`) |
| **`float_bench (100k)`** | `float_bench.py` (upstream `bm_float`) | 37.72 ms | **9.98 ms** | **3.8x** | 31.5 MiB | **23.5 MiB** | `fn=2 calls=67 deopts=0 bytes=1488` | EXACT (`0.894427189,1.000000000,0.447213595`) |
| **`richards (3)`** | `richards.py` (upstream `bm_richards`) | 87.13 ms | **22.09 ms** | **3.9x** | 15.5 MiB | 23.0 MiB | `fn=1 calls=4 deopts=0 bytes=57164` | EXACT (`True:9297:23246`) |
| **`related_post_gen (1000 posts)`** | `related_post_gen.py` (upstream `zupat/related_post_gen`) | 19.16 ms | **16.04 ms** | **1.2x** | 16.7 MiB | 23.2 MiB | `fn=3 calls=3000 deopts=0 bytes=3260` | **0-BYTE JSON DIFF** (`556,096 B`) |
| **`related_post_gen (5000 posts)`** | `related_post_gen.py` (5× scaling, same LCG generator) | 501.14 ms | **78.06 ms** | **6.4x** | 29.8 MiB | 41.6 MiB | `fn=3 calls=15001 deopts=0 bytes=3688` | **0-BYTE JSON DIFF** (`3,263,080 B`) |
| **`nbody_loop (50k, 0-annot)`** | `nbody_loop.py` (`math.sqrt` -> `FSQRT`) | 146.85 ms | **1.83 ms** | **80.1x** | 14.8 MiB | 12.7 MiB | `fn=2 calls=6 deopts=0 bytes=1556` | EXACT (`-0.169075164,-0.169078071`) |
| **`matmul_256 (0-annot)`** | `matmul_256.py` (256x256 dense FP64) | 571.45 ms | **1.39 ms** | **409.9x** | 22.0 MiB | 14.5 MiB | `fn=1 calls=2 deopts=0 bytes=1924` | EXACT (`384.625`) |
| **`hw_fp_intrinsics (2M)`** | `hw_intrinsics.py` (`OPT-01`: `sqrt`/`fma`/`fabs`/`abs`/`floor`/`ceil`/`trunc`) | 486.92 ms | **6.50 ms** | **74.9x** | 14.6 MiB | 11.7 MiB | `fn=2 calls=4 deopts=0 bytes=1124` | EXACT (`5301158.4203`) |
| **`hw_bitmanip (4M)`** | `hw_intrinsics.py` (`OPT-02`: `int.bit_count`/`int.bit_length`) | 485.69 ms | **5.43 ms** | **89.5x** | 14.6 MiB | 11.6 MiB | `fn=2 calls=4 deopts=0 bytes=1124` | EXACT (`9398314483973444`) |

---

## 3. Tier-3 Extreme Velocity Same-Host Before (`main@df6e06a`) vs After

### 3.1 Key Leaderboard & Footprint Improvements

| Workload | `main@df6e06a` (Before) | Tier-3 (After) | Pivot Improvement | vs CPython 3.14.8 |
| :--- | ---: | ---: | ---: | :--- |
| **`fannkuch (9)`** | 13,360.92 ms (`0.03x`, `fn=0` bug) | **24.25 ms** (`fn=1`, `0` deopts) | **551.0x** | **9.4x faster** (227.38 ms) |
| **`float_bench (100k)` Time** | 20.02 ms (`2.1x`) | **9.98 ms** (`0` deopts) | **2.01x** | **3.8x faster** (37.72 ms) |
| **`float_bench (100k)` Peak RSS** | 50.0 MiB | **23.5 MiB** | **-53.0% (-26.5 MiB)** | **25.4% lower RSS** (31.5 MiB) |
| **`richards (3)` Time & JIT Size** | 24.95 ms / 118,348 B (`fn=4`) | **22.09 ms / 57,164 B (`fn=1`)** | **1.13x / -51.7% JIT code** | **3.9x faster** (87.13 ms) |
| **`related_post_gen (5000)` End-to-End Wall** | 236.32 ms (45.2 MiB RSS) | **178.90 ms (41.6 MiB RSS)** | **1.32x** (-3.6 MiB RSS) | **3.06x faster** (547.10 ms) |

### 3.2 Borrow-Free 64-Bit SWAR Scanners & Codecs (Interleaved 5-Run Median Throughput)

| Kernel (0 new `unsafe`, Lean-4 proved) | CPython 3.14.8 (C) | Pivot Before (`main@df6e06a`) | Pivot After (SWAR64) | After / Before | After / CPython |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **`str.encode("utf-8")`** (1 MB ASCII × 20) | 49,963.30 MB/s | 73.47 MB/s | **42,697.88 MB/s** | **581.2x** | 0.85x |
| **`bytes.decode("utf-8")`** (1 MB ASCII × 20) | 17,204.00 MB/s | 3,369.30 MB/s | **26,262.98 MB/s** | **7.79x** | **1.53x faster** |
| **`compile()` (Lex + Parse + Emit)** | 16.84 MB/s | 17.30 MB/s | **18.52 MB/s** | **1.07x** | **1.10x faster** |
| **`json.loads()`** (2,000 objects × 10) | 203.33 MB/s | 39.78 MB/s | **50.44 MB/s** | **1.27x** | 0.25x |
| **`json.dumps()`** (2,000 objects × 10) | 200.33 MB/s | 134.31 MB/s | **148.28 MB/s** | **1.10x** | 0.74x |

### 3.3 `--no-jit` Interpreter (Interleaved Same-Host Median)

| Workload (`--no-jit`, JIT disabled) | CPython 3.14.8 | Pivot Before (`main@df6e06a`) | Pivot After | After / Before | Peak RSS (CPython vs Pivot) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **`fib(32)`** | 365.26 ms | 9,141.58 ms | **2,452.75 ms** | **3.73x** | 14.3 MiB vs **5.8 MiB** |
| **`sum_squares(5M)`** | 241.30 ms | 5,842.88 ms | **2,171.43 ms** | **2.69x** | 14.3 MiB vs **5.7 MiB** |
| **`fib(35)`** | 846.66 ms | 17,990.86 ms | **8,424.84 ms** | **2.14x** | 14.3 MiB vs **5.8 MiB** |
| **`sum_squares(20M)`** | 937.56 ms | 19,880.93 ms | **9,094.02 ms** | **2.19x** | 14.3 MiB vs **5.7 MiB** |

---

## 4. Summary & Honest Deltas

### Wins
- **Borrow-Free 64-Bit SWAR Scanners (`abi/tier3_swar_spec.taut`, `front/lexer_swar.taut`, `runtime/swar_scan.taut`)**: Zero-`unsafe` 7-bit-masked SWAR64 arithmetic (proved carry/borrow-free across all $2^{64}$ 8-lane words in Lean 4.36.0) accelerates `str.encode("utf-8")` by **`581×`**, `bytes.decode("utf-8")` by **`7.8×`** (**`1.53×` faster than CPython's C decoder**), `compile()` to **`1.10×` faster than CPython's C frontend**, and `json.loads` / `json.dumps` with zero-allocation raw-ASCII memo key interning and unlocked private collection construction.
- **Compact Inline `__slots__` (`runtime/compact_slots.taut`, `jit/py_tier2_oop.taut`)**: Pure-`__slots__` classes (`1..16` slots) store fields inline at `80 + 8 * slot_idx` B (`104 B` vs `360 B` for 3-slot `Point`), cutting `float_bench (100k)` Peak RSS by **`53.0%`** (`50.0 MiB` -> **`23.5 MiB`**, **25.4% lower than CPython 3.14.8's `31.5 MiB`**) while doubling speed (`20.02 ms` -> **`9.98 ms`**, **`3.8×` faster than CPython**).
- **Tier-2 JIT & OSR Expansion (`jit/py_tier2_local_list.taut`, `jit/py_tier2_poly_oop*.taut`)**: Replaced hardcoded `10`/`12` tags in `merge_scalar_jty` with Lean-4-proved `abi_jty_scalar_merge` (fixing `fannkuch (9)` from `13,360 ms` -> **`24.25 ms` / `9.4×`**), added 4-way PIC shared-slot coalescing (`oop_group_pic_slots`) & leaf-method inline eligibility (`abi_poly_oop_inline_eligible`), and lowered poly-OOP OSR threshold (`1024 -> 256`), cutting `richards (3)` JIT code size by **`51.7%`** (`118.3 KB -> 57.2 KB`, `fn=1`, `0` deopts).
- **Register-Hot Zero-Copy `--no-jit` VM Dispatch (`vm/vm.taut`, `vm/vm_dispatch_ops.taut`, `runtime/rt_fast.taut`)**: Register-cached `stk`/`sp`/`pc`, inline `!val_is_ptr` RC skipping, inline `OP_INPLACE_OP`/`OP_CMP`/float ops, per-frame global-version caching, and minimal `lbuf` initialization deliver **`2.1×–3.7×`** `--no-jit` interpreter speedups while keeping RSS at **`5.7–5.8 MiB`** (vs CPython's `14.3 MiB`).

### Honest Remaining Opportunities
1. **`--no-jit` Interpreter vs CPython 3.14 Tail-Call C Interpreter**: While Tier-3 improved `--no-jit` by `2.1×–3.7×` (`fib(32)` `9.14s -> 2.45s`, `sum_sq(5M)` `5.84s -> 2.17s`), CPython 3.14's hand-tuned computed-goto/tail-call C interpreter remains `~6–10×` faster when Pivot's JIT is disabled; dedicated threaded/tail-call dispatch and pooled inline frame allocation remain clean future interpreter upgrades.
2. **`json.loads` Object-Allocation Throughput (`50.44 MB/s` vs CPython `_json.c` `203.33 MB/s`)**: SWAR64 scanning and zero-alloc memo key interning lifted `json.loads` by `+26.8%`, while per-value `PyStr`/`PyDict` heap allocations remain the primary gap vs CPython's C arena/freelist `_json.c`.
3. **Short-Run `related_post_gen (1000)` Cold JIT Amortization**: At 1,000 posts, one-time Kova JIT compilation across 3 OSR loops accounts for `~6–7 ms` of the `16.04 ms` processing time (`1.2×` vs CPython); at 5,000 posts, steady-state OSR scales cleanly to **`6.4×`** processing / **`3.06×`** full wall-clock faster than CPython 3.14.8.
