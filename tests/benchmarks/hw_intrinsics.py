"""A-11 OPT-01/OPT-02 Hardware FP & Bitmanip Intrinsics Benchmark (Pivot vs CPython 3.14)."""

import math
import sys
import time


def fp_intrinsics_kernel(n):
    acc = 0.0
    iacc = 0
    for i in range(1, n + 1):
        x = (i % 1024) * 0.375 + 0.125
        y = ((i * 7) % 1024) * 0.25 + 0.5
        s = math.sqrt(x * x + y * y)
        f = math.fma(x, y, s)
        d = math.fabs(f - y * 2.0) + abs(-x)
        acc += d * 0.0001
        iacc += math.floor(d) + math.ceil(s) + math.trunc(f)
    return acc + iacc * 1e-6


def bitmanip_kernel(n):
    bc = 0
    bl = 0
    for i in range(n):
        v = (i * 2654435761) & 0x7FFFFFFFFFFF
        if (i & 1) != 0:
            v = -v
        bc += v.bit_count()
        bl += v.bit_length()
    return bc * 100000000 + bl


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
    _ = fp_intrinsics_kernel(200)
    _ = bitmanip_kernel(200)
    t0 = time.monotonic()
    r_fp = fp_intrinsics_kernel(n)
    t1 = time.monotonic()
    r_bm = bitmanip_kernel(n * 2)
    t2 = time.monotonic()
    print(f"BENCH name=hw_fp_intrinsics arg={n} RESULT={round(r_fp, 4)} MS={(t1 - t0) * 1000.0:.4f}")
    print(f"BENCH name=hw_bitmanip arg={n * 2} RESULT={r_bm} MS={(t2 - t1) * 1000.0:.4f}")


if __name__ == "__main__":
    main()
