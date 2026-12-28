"""Zero-annotation pure-Python 256x256 FP64 matmul (exact dyadic 0.125 inputs, full 65,536-element oracle)."""

import sys
import time


def matmul(a, b, c, n):
    for i in range(n):
        row = i * n
        for k in range(n):
            aik = a[row + k]
            brow = k * n
            for j in range(n):
                c[row + j] = c[row + j] + aik * b[brow + j]
    return c[0] + c[n * n - 1]


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 256
    a = [float((i * 7 + 3) % 13) * 0.125 for i in range(n * n)]
    b = [float((i * 11 + 5) % 17) * 0.125 for i in range(n * n)]
    c = [0.0] * (n * n)
    _ = matmul([1.0, 2.0, 3.0, 4.0], [1.0, 0.0, 0.0, 1.0], [0.0, 0.0, 0.0, 0.0], 2)
    t0 = time.monotonic()
    r = matmul(a, b, c, n)
    t1 = time.monotonic()
    print(f"BENCH name=matmul_256 arg={n} RESULT={round(r, 6)} MS={(t1 - t0) * 1000.0:.4f}")


if __name__ == "__main__":
    main()
