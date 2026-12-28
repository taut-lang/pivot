"""Upstream python/pyperformance `bm_spectral_norm` (target-language benchmark input for Pivot vs CPython)."""

import sys
import time

DEFAULT_N = 130


def eval_A(i, j):
    return 1.0 / ((i + j) * (i + j + 1) // 2 + i + 1)


def eval_times_u(func, u):
    return [func((i, u)) for i in range(len(list(u)))]


def eval_AtA_times_u(u):
    return eval_times_u(part_At_times_u, eval_times_u(part_A_times_u, u))


def part_A_times_u(i_u):
    i, u = i_u
    partial_sum = 0.0
    for j, u_j in enumerate(u):
        partial_sum += eval_A(i, j) * u_j
    return partial_sum


def part_At_times_u(i_u):
    i, u = i_u
    partial_sum = 0.0
    for j, u_j in enumerate(u):
        partial_sum += eval_A(j, i) * u_j
    return partial_sum


def run_spectral_norm(n):
    u = [1.0] * n
    v = [0.0] * n
    for _ in range(10):
        v = eval_AtA_times_u(u)
        u = eval_AtA_times_u(v)
    vBv = 0.0
    vv = 0.0
    for ue, ve in zip(u, v):
        vBv += ue * ve
        vv += ve * ve
    return (vBv / vv) ** 0.5


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_N
    _ = run_spectral_norm(16)
    t0 = time.monotonic()
    res = run_spectral_norm(n)
    t1 = time.monotonic()
    print(f"BENCH name=spectral_norm arg={n} RESULT={res:.9f} MS={(t1 - t0) * 1000.0:.4f}")


if __name__ == "__main__":
    main()
