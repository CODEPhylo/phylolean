#!/usr/bin/env python3
"""Numerical check of the number of samples of the birth-death-sampling process without removal
(the fossilized birth-death process): the generating function `sampleCountPgf` of the number of
samples of one lineage, and the probability that two lineages at a root at the height `R` both
leave samples, `n` in all.

    python3 scripts/sample_count_check.py

In Lean (`BirthDeath/SampleCountPgf.lean`, `BirthDeath/Forward/SampleCountSA.lean`),

    G(z, R) = E[z^N] = p0(R; lam, mu, psi (1 - z), rho (1 - z))      (`bdsrPgf_eq_sampleCountPgf`),
    Q_n(R) = P(n samples, both sides of the root sampled | root at R)
           = [z^n] (G(z, R) - p0(R))^2                               (`hasSum_bdsrRoot_count_closed`),

at removal probability 0. The closed forms are REIMPLEMENTED here from the Lean definitions
(`bdsP0`, `sampleCountPgf`), over the complex numbers.

Checks (exit status 1 if any fails):

1. **The coefficients.** By a discrete Fourier transform of the closed form at the points
   `rad e^{2 pi i k / M}` they agree for two radii and two sizes `M`, are the convolution
   `sum_{i=1}^{n-1} q_i q_{n-i}` of the coefficients `q_i` of `G`, and sum to `(1 - p0(R))^2`
   (`hasSum_bdsrRoot_count_one`).
2. **The closed form at complex z**: against an RK4 integration of the backward equation
   `G' = lam G^2 - (lam + mu + psi) G + mu + psi z G`, `G(z, 0) = 1 - rho + rho z`.
3. **Against the density of the trees.** For n = 2 and n = 3 the density of the tree and the ages,
   `2^(n-1)/n! g(R)^2 saRootMeasure` (`lintegral_bdsrRootLabelled_eq_saRootPrior`), is summed over
   the sets of sampled ancestors and the ranked trees and integrated over the sampling ages and the
   heights by quadrature. This does not use the generating function.
4. **Against simulation** of the process from the root: two lineages at R, n = 2, ..., 7.
"""

import cmath
import math
import os
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbd_root_check import bdsG, bdsP0  # noqa: E402

TOL = 1e-9


# --------------------------------------------------------------------------------------------
# The closed form, over the complex numbers (Lean: bdsC1, bdsC2, bdsB, bdsB', bdsP0,
# sampleCountPgf at r = 0).
# --------------------------------------------------------------------------------------------


def p0c(lam, mu, psi, rho, t):
    c1 = cmath.sqrt((lam - mu - psi) ** 2 + 4 * lam * psi)
    c2 = -(lam - mu - 2 * lam * rho - psi) / c1
    e1, e2 = cmath.exp(-(c1 * t / 2)), cmath.exp(c1 * t / 2)
    B = e1 * (1 - c2) + e2 * (1 + c2)
    dB = c1 / 2 * (e2 * (1 + c2) - e1 * (1 - c2))
    return (lam + mu + psi - 2 * (dB / B)) / (2 * lam)


def pgf(lam, mu, psi, rho, z, t):
    """sampleCountPgf at r = 0: p0(t; lam, mu, psi (1 - z), rho (1 - z))."""
    return p0c(lam, mu, psi * (1 - z), rho * (1 - z), t)


def coefficients(f, M, rad):
    """[z^n] f for n < M, by a discrete Fourier transform at rad e^{2 pi i k / M}."""
    vals = [f(rad * cmath.exp(2j * math.pi * k / M)) for k in range(M)]
    out = []
    for n in range(M):
        s = sum(v * cmath.exp(-2j * math.pi * k * n / M) for k, v in enumerate(vals))
        out.append((s / M).real / rad ** n)
    return out


def root_coefficients(lam, mu, psi, rho, R, M=256, rad=0.85):
    p0 = bdsP0(lam, mu, psi, rho, R)
    return coefficients(lambda z: (pgf(lam, mu, psi, rho, z, R) - p0) ** 2, M, rad)


def lineage_coefficients(lam, mu, psi, rho, R, M=256, rad=0.85):
    return coefficients(lambda z: pgf(lam, mu, psi, rho, z, R), M, rad)


# --------------------------------------------------------------------------------------------
# Independent routes
# --------------------------------------------------------------------------------------------


def pgf_rk4(lam, mu, psi, rho, z, t, steps=4000):
    """G' = lam G^2 - (lam + mu + psi) G + mu + psi z G, G(0) = 1 - rho + rho z."""
    f = lambda G: lam * G * G - (lam + mu + psi) * G + mu + psi * z * G
    G, h = 1 - rho + rho * z, t / steps
    for _ in range(steps):
        k1 = f(G)
        k2 = f(G + h / 2 * k1)
        k3 = f(G + h / 2 * k2)
        k4 = f(G + h * k3)
        G += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return G


def quadrature(lam, mu, psi, rho, R, N=2000):
    """Q_2 and Q_3 from the density, by Simpson's rule. W(y) is the factor of a tip sampled below
    y, integrated against delta_0 + Leb: 4 rho + int_0^y psi p0(s) / g(s) ds.

    n = 2: one ranked tree, no ancestor:  2/2! g(R)^2 W(R)^2.
    n = 3: 3 ranked trees with no ancestor (a cherry at y, both its tips below y, the third tip
           below R): lam g(y) W(y)^2 W(R); and 6 pairs (ancestor a above the tip b, the third tip
           below R; the ancestor's age y is the height of its vertex): psi/2 W(y) W(R)."""
    h = R / N
    w = lambda s: psi * bdsP0(lam, mu, psi, rho, s) / bdsG(lam, mu, psi, rho, s)
    # W on the grid, each step by Simpson with the midpoint
    W = [4 * rho]
    for i in range(N):
        a = i * h
        W.append(W[-1] + h / 6 * (w(a) + 4 * w(a + h / 2) + w(a + h)))

    def simpson(vals):
        s = vals[0] + vals[-1] + sum((4 if i % 2 else 2) * v for i, v in enumerate(vals[1:-1], 1))
        return s * h / 3

    gR2 = bdsG(lam, mu, psi, rho, R) ** 2
    cherry = simpson([lam * bdsG(lam, mu, psi, rho, i * h) * W[i] ** 2 for i in range(N + 1)])
    anc = simpson([psi / 2 * W[i] for i in range(N + 1)])
    d2 = 2 / 2 * gR2 * W[N] ** 2
    d3 = 4 / 6 * gR2 * W[N] * (3 * cherry + 6 * anc)
    return d2, d3


def simulate_count(lam, mu, psi, rho, R, rng, cap=400):
    """The number of samples left by one lineage at height R, without removal."""
    t, k, count = R, 1, 0
    total = lam + mu + psi
    while k > 0 and k < cap:
        t -= rng.expovariate(k * total)
        if t <= 0:
            break
        u = rng.random() * total
        if u < lam:
            k += 1
        elif u < lam + mu:
            k -= 1
        else:
            count += 1
    return count + sum(1 for _ in range(k) if rng.random() < rho)


def main():
    bad = 0
    count = 0

    def check(what, got, want, tol=TOL):
        nonlocal bad, count
        count += 1
        ok = abs(got - want) <= tol * max(1.0, abs(want))
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} {what}: {got:.12g} vs {want:.12g}")

    params = [  # lam, mu, psi, rho, R
        (1.0, 0.5, 0.4, 0.6, 1.5),
        (1.3, 0.9, 0.2, 0.1, 2.0),
        (0.7, 0.3, 1.1, 0.0, 1.2),
        (2.0, 1.0, 0.5, 1.0, 0.8),
    ]

    print("1. the coefficients by a Fourier transform of the closed form")
    for lam, mu, psi, rho, R in params:
        tag = f"lam={lam} mu={mu} psi={psi} rho={rho} R={R}"
        Q = root_coefficients(lam, mu, psi, rho, R)
        Q2 = root_coefficients(lam, mu, psi, rho, R, M=512, rad=0.6)
        q = lineage_coefficients(lam, mu, psi, rho, R)
        p0 = bdsP0(lam, mu, psi, rho, R)
        for n in (2, 3, 5, 10, 20):
            check(f"{tag}: Q_{n}, M=256 rad=0.85 vs M=512 rad=0.6", Q[n], Q2[n], 1e-10)
            check(f"{tag}: Q_{n} vs sum_i q_i q_(n-i)", Q[n],
                  sum(q[i] * q[n - i] for i in range(1, n)), 1e-10)
        check(f"{tag}: Q_0", Q[0], 0.0, 1e-12)
        check(f"{tag}: Q_1", Q[1], 0.0, 1e-12)
        check(f"{tag}: q_0 vs p0(R)", q[0], p0, 1e-12)
        # n < 80: beyond, the rounding error of the transform, times rad^-n, is not small
        check(f"{tag}: sum_(n<80) Q_n vs (1 - p0(R))^2", sum(Q[:80]), (1 - p0) ** 2, 1e-8)

    print("2. the closed form at complex z against the backward equation")
    for lam, mu, psi, rho, R in params:
        for z in (0.85 * cmath.exp(2j * math.pi * k / 7) for k in (1, 3, 5)):
            a, b = pgf(lam, mu, psi, rho, z, R), pgf_rk4(lam, mu, psi, rho, z, R)
            check(f"lam={lam} mu={mu} psi={psi} rho={rho} R={R} z={z:.3f}: |closed - RK4|",
                  abs(a - b), 0.0, 1e-9)

    print("3. Q_2 and Q_3 against the density, integrated")
    for lam, mu, psi, rho, R in params:
        Q = root_coefficients(lam, mu, psi, rho, R)
        d2, d3 = quadrature(lam, mu, psi, rho, R)
        tag = f"lam={lam} mu={mu} psi={psi} rho={rho} R={R}"
        check(f"{tag}: Q_2, transform vs density", Q[2], d2, 1e-8)
        check(f"{tag}: Q_3, transform vs density", Q[3], d3, 1e-8)

    print("4. against simulation of two lineages at the root")
    rng = random.Random(20)
    reps = 200000
    for lam, mu, psi, rho, R in params[:2]:
        Q = root_coefficients(lam, mu, psi, rho, R)
        hits = [0] * 8
        for _ in range(reps):
            a = simulate_count(lam, mu, psi, rho, R, rng)
            b = simulate_count(lam, mu, psi, rho, R, rng)
            if a > 0 and b > 0 and a + b < 8:
                hits[a + b] += 1
        for n in range(2, 8):
            est = hits[n] / reps
            se = math.sqrt(Q[n] * (1 - Q[n]) / reps)
            count += 1
            ok = abs(est - Q[n]) <= 4 * se
            bad += not ok
            print(f"{'ok ' if ok else 'BAD'} lam={lam} mu={mu} psi={psi} rho={rho} R={R}: "
                  f"Q_{n} = {Q[n]:.6f}, simulated {est:.6f} (se {se:.6f})")

    print(f"{count - bad} of {count} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
