# Pivot Python External Leaderboard Readiness Report (`Pivot -O2` vs `CPython 3.14.8`)

Reproducible, unmodified-Python benchmark comparison of **Pivot** (zero-GIL `Py_GIL_DISABLED=1`, 100% Pure Taut + Kova Tier-2/OSR JIT with A-11 `OPT-01`/`OPT-02` hardware FP & bitmanip intrinsics) against **`CPython 3.14.8`**.

All target-language benchmark inputs live under `tests/benchmarks/*.py` (zero non-Taut tooling scripts; the benchmark driver itself is 100% Pure Taut in `tools/bench/leaderboard.taut`).

---

## 1. Environment, Provenance & Methodology (`A-02` Disclosure)

- **Host Hardware / OS**: Apple M4 Max (`arm64`, macOS)
- **Pivot Build**: `Pivot 0.3.0` (`Py_GIL_DISABLED=1`, Kova `-O2` AOT binary, `libkova` ABI 710)
  - Standalone binary size: **`4,094,232 B` (`3.9 MiB`)**
  - Host toolchain: `taut 0.6.1`, `kova 1.3.4` (`libkova.dylib` ABI 710), `leanprover/lean4:v4.36.0`
- **Baseline**: `CPython 3.14.8` (`/opt/homebrew/bin/python3`)
- **Methodology**:
  - **Interleaved 5-run median** (`for r in 0..5`, alternating CPython-first / Pivot-first order on even/odd iterations to cancel thermal/frequency drift) on an uncontended host (`nice 10`).
  - **Cold startup overhead (`-c "pass"`)**: CPython 3.14.8 **`18.54 ms`** vs Pivot **`4.03 ms`** (**`4.6×` faster**).
  - **Peak RSS**: measured via `/usr/bin/time -l` (`maximum resident set size`, converted to MiB).
  - **Output Parity**: strict exact stdout match on every benchmark, plus **0-byte JSON diff** (`556,096 B`) on `zupat/related_post_gen`.

### Local Reproduction

```bash
taut build cmd/pivot/main.taut --backend kova --opt O2 -o pivot
taut build tools/bench/main.taut --backend kova --opt O2 -o build/bench
./build/bench --leaderboard
```

---

## 2. Interleaved 5-Run Median Results (`Pivot -O2` vs `CPython 3.14.8`)

| Benchmark | Source (`tests/benchmarks/`) | CPython 3.14.8 (ms) | Pivot `-O2` (ms) | Speedup | CPython RSS | Pivot RSS | Pivot `--jit-stats` | Output Parity |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| **`nbody (50k)`** | `nbody.py` (upstream `bm_nbody`) | 128.62 ms | **2.81 ms** | **45.9x** | 15.0 MiB | 12.1 MiB | `fn=3 calls=8 deopts=0 bytes=1228` | EXACT (`-0.169075164,-0.169078071`) |
| **`spectral_norm (130)`** | `spectral_norm.py` (upstream `bm_spectral_norm`) | 62.81 ms | **4.54 ms** | **13.8x** | 14.6 MiB | 11.5 MiB | `fn=2 calls=5840 deopts=0 bytes=840` | EXACT (`1.274222210`) |
| **`fannkuch (9)`** | `fannkuch.py` (upstream `bm_fannkuch`) | 218.02 ms | **23.32 ms** | **9.3x** | 14.5 MiB | 12.4 MiB | `fn=1 calls=2 deopts=0 bytes=1904` | EXACT (`30`) |
| **`float_bench (100k)`** | `float_bench.py` (upstream `bm_float`) | 38.44 ms | **16.86 ms** | **2.3x** | 31.3 MiB | 49.8 MiB | `fn=2 calls=67 deopts=0 bytes=1576` | EXACT (`0.894427189,1.000000000,0.447213595`) |
| **`richards (3)`** | `richards.py` (upstream `bm_richards`) | 88.97 ms | **34.92 ms** | **2.5x** | 15.8 MiB | 24.3 MiB | `fn=4 calls=728 deopts=0 bytes=110796` | EXACT (`True:9297:23246`) |
| `related_post_gen (1000 posts)` | `related_post_gen.py` (upstream `zupat/related_post_gen`) | **23.54 ms** | 591.72 ms | `0.04x` | 16.6 MiB | 23.2 MiB | `fn=3 calls=12 deopts=0 bytes=468` | **0-BYTE JSON DIFF** (`556,096 B`) |
| **`nbody_loop (50k, 0-annot)`** | `nbody_loop.py` (`math.sqrt` -> `FSQRT`) | 176.45 ms | **1.97 ms** | **89.5x** | 14.9 MiB | 12.4 MiB | `fn=2 calls=6 deopts=0 bytes=1556` | EXACT (`-0.169075164,-0.169078071`) |
| **`matmul_256 (0-annot)`** | `matmul_256.py` (256x256 dense FP64) | 665.46 ms | **1.50 ms** | **443.9x** | 22.3 MiB | 14.0 MiB | `fn=1 calls=2 deopts=0 bytes=1924` | EXACT (`384.625`) |
| **`hw_fp_intrinsics (2M)`** | `hw_intrinsics.py` (`OPT-01`: `sqrt`/`fma`/`fabs`/`abs`/`floor`/`ceil`/`trunc`) | 614.18 ms | **6.58 ms** | **93.3x** | 14.5 MiB | 11.5 MiB | `fn=2 calls=4 deopts=0 bytes=1124` | EXACT (`5301158.4203`) |
| **`hw_bitmanip (4M)`** | `hw_intrinsics.py` (`OPT-02`: `int.bit_count`/`int.bit_length`) | 417.54 ms | **5.23 ms** | **79.9x** | 14.5 MiB | 11.5 MiB | `fn=2 calls=4 deopts=0 bytes=1124` | EXACT (`9398314483973444`) |

---

## 3. Summary & Honest Deltas

### Wins (5/5 Unmodified `pyperformance` + 4/4 Numeric/Hardware-Intrinsic Kernels)
- **All 5 unmodified `python/pyperformance` workloads** (`nbody`, `spectral_norm`, `fannkuch`, `float_bench`, `richards`) beat `CPython 3.14.8` by **`2.3×` to `45.9×`** with **`0` JIT deopts** and **100% exact output parity**.
- **A-11 `OPT-01` & `OPT-02` Hardware Intrinsics**:
  - `hw_fp_intrinsics (2M)` (`math.sqrt`, `math.fma`, `math.fabs`, `abs(float)`, `math.floor`, `math.ceil`, `math.trunc`) runs in **`6.58 ms`** vs CPython `614.18 ms` (**`93.3×` faster**, zero C/libm fallback calls on ARM64 fast paths).
  - `hw_bitmanip (4M)` (`int.bit_count()`, `int.bit_length()` across positive & negative 47-bit integers) runs in **`5.23 ms`** vs CPython `417.54 ms` (**`79.9×` faster**, branchless `POPCNT` / `64 - CLZ`).
- **Startup & Footprint**: Cold `-c "pass"` startup is **`4.03 ms`** vs CPython `18.54 ms` (**`4.6×` faster**), standalone binary size is **`3.9 MiB`**, and numeric benchmark peak RSS is lower than CPython (`11.5–14.0 MiB` vs `14.5–22.3 MiB`).

### Honest Remaining Gaps
1. **`zupat/related_post_gen` (`591.72 ms` vs CPython `23.54 ms`, `0.04×`, 0-byte JSON diff)**:
   - Exact algorithmic & JSON byte-for-byte parity (`556,096 B`) is verified on every run.
   - `PIVOT_JIT_TRACE=1` shows `main()` skips Tier-2 (`unsupported or shadowed global 'os'`) and the inner tag-counting OSR loop rejects at `main@pc127: unsupported load_subscr in OSR` (`tag_map[tag]` / `post["tags"]` dict-of-list subscripting inside the outer loop), leaving the `O(N * tags * matches)` counting phase in the bytecode interpreter. Adding string-keyed `dict[str, list[int]]` subscript specialization in OSR will close `related_post_gen`.
2. **Object-Heavy Peak RSS (`float_bench` `49.8 MiB` vs `31.3 MiB`; `richards` `24.3 MiB` vs `15.8 MiB`)**:
   - Inline-`sdict` 360-byte instance layout (`float_bench`) and polymorphic OOP Tier-2 compiled code (`richards`: `110,796 B`) trade higher RSS for `2.3×–2.5×` speedups; compacting `__slots__` instance headers without inline-`sdict` slack is a clean future RSS optimization.
