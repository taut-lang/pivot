# Pivot Python External Leaderboard Readiness Report (`Pivot -O2` vs `CPython 3.14.8`)

Reproducible, unmodified-Python benchmark comparison of **Pivot** (zero-GIL `Py_GIL_DISABLED=1`, 100% Pure Taut + Kova Tier-2/OSR JIT with general dict/list container OSR and A-11 `OPT-01`/`OPT-02` hardware FP & bitmanip intrinsics) against **`CPython 3.14.8`**.

All target-language benchmark inputs live under `tests/benchmarks/*.py` (zero non-Taut tooling scripts; the benchmark driver itself is 100% Pure Taut in `tools/bench/leaderboard.taut`).

---

## 1. Environment, Provenance & Methodology (`A-02` Disclosure)

- **Host Hardware / OS**: Apple M4 Max (`arm64`, macOS; measured under live shared-host load `~30.0`, interleaved order)
- **Pivot Build**: `Pivot 0.3.0` (`Py_GIL_DISABLED=1`, Kova `-O2` AOT binary, `libkova` ABI 710)
  - Standalone binary size: **`3,543,992 B` (`3.4 MiB`)** (down from `4,094,232 B` / `3.9 MiB` on `b6cf7aa`)
  - Host toolchain: `taut 0.6.1`, `kova 1.3.4` (`libkova.dylib` ABI 710), `leanprover/lean4:v4.36.0`
- **Baseline**: `CPython 3.14.8` (`/opt/homebrew/bin/python3`)
- **Methodology**:
  - **Interleaved 5-run median** (`for r in 0..5`, alternating CPython-first / Pivot-first order on even/odd iterations to cancel thermal/frequency drift, `nice 10`).
  - **Cold startup overhead (`-c "pass"`)**: CPython 3.14.8 **`25.43 ms`** vs Pivot **`6.46 ms`** (**`3.9×` faster**; `18.54 ms` vs `4.03 ms` / `4.6×` on an idle host).
  - **Peak RSS**: measured via `/usr/bin/time -l` (`maximum resident set size`, converted to MiB).
  - **Output Parity**: strict exact stdout match on every benchmark, plus **0-byte JSON diff** on `zupat/related_post_gen` (`556,096 B` at 1,000 posts; `2,820,728 B` at 5,000 posts).

### Local Reproduction

```bash
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench
./build/bench --leaderboard
```

---

## 2. Interleaved 5-Run Median Results (`Pivot -O2` vs `CPython 3.14.8`)

**10 / 10 unmodified leaderboard benchmarks beat `CPython 3.14.8`** (plus **`5.7×`** on 5,000-post scaling) with **`0` JIT deopts** and **100% exact / 0-byte output parity**:

| Benchmark | Source (`tests/benchmarks/`) | CPython 3.14.8 (ms) | Pivot `-O2` (ms) | Speedup | CPython RSS | Pivot RSS | Pivot `--jit-stats` | Output Parity |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| **`nbody (50k)`** | `nbody.py` (upstream `bm_nbody`) | 179.87 ms | **3.30 ms** | **54.5x** | 15.0 MiB | 11.8 MiB | `fn=3 calls=8 deopts=0 bytes=1228` | EXACT (`-0.169075164,-0.169078071`) |
| **`spectral_norm (130)`** | `spectral_norm.py` (upstream `bm_spectral_norm`) | 61.93 ms | **4.62 ms** | **13.4x** | 14.5 MiB | 11.0 MiB | `fn=2 calls=5840 deopts=0 bytes=840` | EXACT (`1.274222210`) |
| **`fannkuch (9)`** | `fannkuch.py` (upstream `bm_fannkuch`) | 245.95 ms | **28.84 ms** | **8.5x** | 14.8 MiB | 12.2 MiB | `fn=1 calls=2 deopts=0 bytes=1904` | EXACT (`30`) |
| **`float_bench (100k)`** | `float_bench.py` (upstream `bm_float`) | 43.91 ms | **16.58 ms** | **2.6x** | 31.4 MiB | 49.3 MiB | `fn=2 calls=67 deopts=0 bytes=1576` | EXACT (`0.894427189,1.000000000,0.447213595`) |
| **`richards (3)`** | `richards.py` (upstream `bm_richards`) | 90.22 ms | **39.37 ms** | **2.3x** | 15.6 MiB | 24.5 MiB | `fn=4 calls=728 deopts=0 bytes=110796` | EXACT (`True:9297:23246`) |
| **`related_post_gen (1000 posts)`** | `related_post_gen.py` (upstream `zupat/related_post_gen`) | 27.09 ms | **20.87 ms** | **1.3x** | 16.7 MiB | 23.3 MiB | `fn=3 calls=3000 deopts=0 bytes=3224` | **0-BYTE JSON DIFF** (`556,096 B`) |
| **`related_post_gen (5000 posts)`** | `related_post_gen.py` (5× scaling, same LCG generator) | 511.76 ms | **89.95 ms** | **5.7x** | 27.7 MiB | 41.1 MiB | `fn=3 calls=15001 deopts=0 bytes=3688` | **0-BYTE JSON DIFF** (`2,820,728 B`) |
| **`nbody_loop (50k, 0-annot)`** | `nbody_loop.py` (`math.sqrt` -> `FSQRT`) | 158.99 ms | **2.23 ms** | **71.4x** | 15.0 MiB | 11.8 MiB | `fn=2 calls=6 deopts=0 bytes=1556` | EXACT (`-0.169075164,-0.169078071`) |
| **`matmul_256 (0-annot)`** | `matmul_256.py` (256x256 dense FP64) | 636.28 ms | **1.56 ms** | **407.6x** | 22.0 MiB | 13.7 MiB | `fn=1 calls=2 deopts=0 bytes=1924` | EXACT (`384.625`) |
| **`hw_fp_intrinsics (2M)`** | `hw_intrinsics.py` (`OPT-01`: `sqrt`/`fma`/`fabs`/`abs`/`floor`/`ceil`/`trunc`) | 524.75 ms | **7.49 ms** | **70.1x** | 14.6 MiB | 11.0 MiB | `fn=2 calls=4 deopts=0 bytes=1124` | EXACT (`5301158.4203`) |
| **`hw_bitmanip (4M)`** | `hw_intrinsics.py` (`OPT-02`: `int.bit_count`/`int.bit_length`) | 403.11 ms | **5.43 ms** | **74.2x** | 14.7 MiB | 11.0 MiB | `fn=2 calls=4 deopts=0 bytes=1124` | EXACT (`9398314483973444`) |

### `related_post_gen` Before vs After (`b6cf7aa` -> `feat/dict-list-container-osr`)

| Workload | `b6cf7aa` Baseline | Current (`feat/dict-list-container-osr`) | Pivot Improvement | vs CPython 3.14.8 | Output Parity |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **`related_post_gen (1000 posts)`** (interleaved 5-run median) | 591.72 ms (`0.04x`) | **20.87 ms** (min uncontended: **16.25 ms**) | **28.4x** (36.4x quiet) | **1.3x faster** (27.09 ms CPython) | **0-BYTE JSON DIFF** (`556,096 B`) |
| **`related_post_gen (5000 posts)`** (interleaved 5-run median) | — | **89.95 ms** (min uncontended: **73.85 ms**) | — | **5.7x faster** (511.76 ms CPython) | **0-BYTE JSON DIFF** (`2,820,728 B`) |

---

## 3. Summary & Honest Deltas

### Wins (10/10 Leaderboard Workloads + 5,000-Post Container Scaling)
- **General Dict/List Container OSR (`feat/dict-list-container-osr`) closed the sole remaining leaderboard gap (`591.72 ms` -> `20.87 ms` = `28.4×` faster, beating CPython 3.14.8 by `1.3×` at 1,000 posts and `5.7×` at 5,000 posts)**:
  - Fixed `osr_step_load_subscr` forward-progress regression (`Ok(0)` -> `Ok(1)`, guarded by Lean-4-proved `abi_osr_step_advance`), restoring all `OP_LOAD_SUBSCR` lowering in OSR loops.
  - Added general-purpose nested `for` loop OSR (`jit/py_osr_nested.taut`) with `bb0` pre-mutation validation (`py_osr_precheck_nested_int_lists_st`, Lean-4-proved `abi_osr_nested_int32_safe`), `dict`/`defaultdict` subscripting, `JTY_LIST_ANY` bounds-checked gather/scatter with exact cold `IndexError` exits, per-frame multi-header OSR promotion (`hdr_tbl` + Lean-4-proved `abi_osr_header_next_tier`), fixed `range(..., ..., 2)` quickening (`vm/vm_exec_ops.taut`), zero-alloc `invoke_osr_meta` / `osr_writeback_vars`, tiered OSR opt-levels (`O0` / `O2FastJit` / `O3`), and O(1) homogeneous-scalar list destruction (`runtime/mem_destroy.taut`).
- **All 5 unmodified `python/pyperformance` workloads** (`nbody`, `spectral_norm`, `fannkuch`, `float_bench`, `richards`) beat `CPython 3.14.8` by **`2.3×` to `54.5×`** with **`0` JIT deopts** and **100% exact output parity**.
- **A-11 `OPT-01` & `OPT-02` Hardware Intrinsics**: `hw_fp_intrinsics (2M)` (**`70.1×`**) and `hw_bitmanip (4M)` (**`74.2×`**) compile with zero C/libm fallback calls on ARM64 fast paths.
- **Startup & Footprint**: Cold `-c "pass"` startup is **`3.9×–4.6×` faster** than CPython 3.14.8, standalone binary size is **`3.4 MiB`**, and numeric benchmark peak RSS is lower than CPython (`11.0–13.7 MiB` vs `14.5–22.0 MiB`).

### Honest Remaining Opportunities
1. **Short-Run JIT Compilation Amortization (`related_post_gen` 1,000 posts vs 5,000 posts)**:
   - At 1,000 posts, `related_post_gen` runs in `20.87 ms` (`16.25 ms` uncontended), of which `~6–8 ms` is cold one-time Kova JIT compilation across 3 OSR loops (`pc92`, `pc127`, `pc208`); steady-state execution is `~8–10 ms` (`~2×` faster than CPython), and at 5,000 posts JIT compilation amortizes cleanly to **`5.7×` faster than CPython 3.14.8** (`89.95 ms` vs `511.76 ms`).
2. **Object-Heavy Peak RSS (`float_bench` `49.3 MiB` vs `31.4 MiB`; `richards` `24.5 MiB` vs `15.6 MiB`; `related_post_gen 5000` `41.1 MiB` vs `27.7 MiB`)**:
   - Inline-`sdict` 360-byte instance layout (`float_bench`) and inline-bucket dicts trade higher RSS for `2.3×–5.7×` speedups; compacting `__slots__` instance headers without inline-`sdict` slack remains a clean future RSS optimization.
