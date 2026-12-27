"""Upstream python/pyperformance `bm_fannkuch` (target-language benchmark input for Pivot vs CPython)."""

import sys
import time

DEFAULT_ARG = 9


def fannkuch(n):
    count = list(range(1, n + 1))
    max_flips = 0
    m = n - 1
    r = n
    perm1 = list(range(n))
    perm = list(range(n))
    perm1_ins = perm1.insert
    perm1_pop = perm1.pop

    while 1:
        while r != 1:
            count[r - 1] = r
            r -= 1

        if perm1[0] != 0 and perm1[m] != m:
            perm = perm1[:]
            flips_count = 0
            k = perm[0]
            while k:
                perm[:k + 1] = perm[k::-1]
                flips_count += 1
                k = perm[0]

            if flips_count > max_flips:
                max_flips = flips_count

        while r != n:
            perm1_ins(r, perm1_pop(0))
            count[r] -= 1
            if count[r] > 0:
                break
            r += 1
        else:
            return max_flips


def main():
    arg = int(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_ARG
    # Warmup call so adaptive JITs compile hot paths fairly
    _ = fannkuch(6)
    t0 = time.monotonic()
    res = fannkuch(arg)
    t1 = time.monotonic()
    print(f"BENCH name=fannkuch arg={arg} RESULT={res} MS={(t1 - t0) * 1000.0:.4f}")


if __name__ == "__main__":
    main()
