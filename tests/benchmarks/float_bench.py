"""Upstream python/pyperformance `bm_float` (target-language benchmark input for Pivot vs CPython)."""

from math import cos, sin, sqrt
import sys
import time

POINTS = 100000


class Point(object):
    __slots__ = ("x", "y", "z")

    def __init__(self, i):
        self.x = x = sin(i)
        self.y = cos(i) * 3
        self.z = (x * x) / 2

    def normalize(self):
        x = self.x
        y = self.y
        z = self.z
        norm = sqrt(x * x + y * y + z * z)
        self.x /= norm
        self.y /= norm
        self.z /= norm

    def maximize(self, other):
        self.x = self.x if self.x > other.x else other.x
        self.y = self.y if self.y > other.y else other.y
        self.z = self.z if self.z > other.z else other.z
        return self


def maximize(points):
    nxt = points[0]
    for p in points[1:]:
        nxt = nxt.maximize(p)
    return nxt


def benchmark(n):
    points = [None] * n
    for i in range(n):
        points[i] = Point(i)
    for p in points:
        p.normalize()
    return maximize(points)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else POINTS
    _ = benchmark(500)
    t0 = time.monotonic()
    p = benchmark(n)
    t1 = time.monotonic()
    res = f"{p.x:.9f},{p.y:.9f},{p.z:.9f}"
    print(f"BENCH name=float arg={n} RESULT={res} MS={(t1 - t0) * 1000.0:.4f}")


if __name__ == "__main__":
    main()
