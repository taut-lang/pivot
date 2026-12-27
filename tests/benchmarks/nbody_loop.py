"""Zero-annotation pure-Python flat-list N-body (identical solar-system physics to pyperformance bm_nbody)."""

import math
import sys
import time

PI = 3.14159265358979323
SOLAR_MASS = 4.0 * PI * PI
DAYS_PER_YEAR = 365.24


def nbody_advance(xs, ys, zs, vxs, vys, vzs, ms, n, steps, dt):
    for _ in range(steps):
        for i in range(n):
            xi = xs[i]
            yi = ys[i]
            zi = zs[i]
            mi = ms[i]
            for j in range(i + 1, n):
                dx = xi - xs[j]
                dy = yi - ys[j]
                dz = zi - zs[j]
                d2 = dx * dx + dy * dy + dz * dz
                mag = dt / (d2 * math.sqrt(d2))
                mj = ms[j]
                vxs[i] = vxs[i] - dx * mj * mag
                vys[i] = vys[i] - dy * mj * mag
                vzs[i] = vzs[i] - dz * mj * mag
                vxs[j] = vxs[j] + dx * mi * mag
                vys[j] = vys[j] + dy * mi * mag
                vzs[j] = vzs[j] + dz * mi * mag
        for i in range(n):
            xs[i] = xs[i] + dt * vxs[i]
            ys[i] = ys[i] + dt * vys[i]
            zs[i] = zs[i] + dt * vzs[i]
    return xs[0] + ys[0] + zs[0]


def energy(xs, ys, zs, vxs, vys, vzs, ms, n):
    e = 0.0
    for i in range(n):
        e += 0.5 * ms[i] * (vxs[i] * vxs[i] + vys[i] * vys[i] + vzs[i] * vzs[i])
        for j in range(i + 1, n):
            dx = xs[i] - xs[j]
            dy = ys[i] - ys[j]
            dz = zs[i] - zs[j]
            e -= (ms[i] * ms[j]) / math.sqrt(dx * dx + dy * dy + dz * dz)
    return e


def run_sim(steps):
    xs = [0.0, 4.84143144246472090e+00, 8.34336671824457987e+00, 1.28943695621391310e+01, 1.53796971148509165e+01]
    ys = [0.0, -1.16032004402742839e+00, 4.12479856412430479e+00, -1.51111514016986312e+01, -2.59193146099879641e+01]
    zs = [0.0, -1.03622044471123109e-01, -4.03523417114321381e-01, -2.23307578892655734e-01, 1.79258772950371181e-01]
    vxs = [0.0, 1.66007664274403694e-03 * DAYS_PER_YEAR, -2.76742510726862411e-03 * DAYS_PER_YEAR, 2.96460137564761618e-03 * DAYS_PER_YEAR, 2.68067772490389322e-03 * DAYS_PER_YEAR]
    vys = [0.0, 7.69901118419740425e-03 * DAYS_PER_YEAR, 4.99852801234917238e-03 * DAYS_PER_YEAR, 2.37847173959480950e-03 * DAYS_PER_YEAR, 1.62824170038242295e-03 * DAYS_PER_YEAR]
    vzs = [0.0, -6.90460016972063023e-05 * DAYS_PER_YEAR, 2.30417297573763929e-05 * DAYS_PER_YEAR, -2.96589568540237556e-05 * DAYS_PER_YEAR, -9.51592254519715870e-05 * DAYS_PER_YEAR]
    ms = [SOLAR_MASS, 9.54791938424326609e-04 * SOLAR_MASS, 2.85885980666130812e-04 * SOLAR_MASS, 4.36624404335156298e-05 * SOLAR_MASS, 5.15138902046611451e-05 * SOLAR_MASS]
    px = py = pz = 0.0
    for i in range(5):
        px -= vxs[i] * ms[i]
        py -= vys[i] * ms[i]
        pz -= vzs[i] * ms[i]
    vxs[0] = px / SOLAR_MASS
    vys[0] = py / SOLAR_MASS
    vzs[0] = pz / SOLAR_MASS
    e0 = energy(xs, ys, zs, vxs, vys, vzs, ms, 5)
    _ = nbody_advance(xs, ys, zs, vxs, vys, vzs, ms, 5, steps, 0.01)
    e1 = energy(xs, ys, zs, vxs, vys, vzs, ms, 5)
    return e0, e1


def main():
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 50000
    _ = run_sim(10)
    t0 = time.monotonic()
    e0, e1 = run_sim(steps)
    t1 = time.monotonic()
    print(f"BENCH name=nbody_loop arg={steps} RESULT={e0:.9f},{e1:.9f} MS={(t1 - t0) * 1000.0:.4f}")


if __name__ == "__main__":
    main()
