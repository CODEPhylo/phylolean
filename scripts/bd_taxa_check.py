#!/usr/bin/env python3
"""Check the generated density of `BirthDeath(…, taxa)` without a root age against BEAST.

    python3 scripts/bd_taxa_check.py phylolean-map.json

`birthDeathTaxa_density` (`PhyloLean/Spec/Display.lean`) is evaluated from its generated Python
line, with `F`, `F'`, `W` and `W_inf` from their own generated lines.

1. **Against BEAST, `0 <= d < b`**: a line-by-line port of BEAST's `BirthDeathGernhard08Model`
   with `type = LABELED`, conditioned on neither the root nor the origin (BEAST 3,
   `beast.base.evolution.speciation.YuleModel.calculateTreeLogLikelihood`, `logTreeProbability`,
   `calcLogNodeProbability`, and `BirthDeathGernhard08Model.logCoeff`; BEAST X's class,
   `Gernhard08BirthDeathModel` in 10.6.0, agrees to 1e-9 on these cases). BEAST's parameters are
   `r = b - d`, `a = d / b`, `rho`. The two log densities must be equal, not only equal up to a
   constant: both are densities on the labelled ranked trees with Lebesgue measure on the heights.
2. **Normalisation, `d >= b`**: BEAST's parameterisation needs `r > 0`. There the generated density
   is integrated over the heights, times the number `|R_n| = n! (n-1)! / 2^(n-1)` of labelled
   ranked trees, at `n = 2` and `n = 3`, and must give `1` (`isProbabilityMeasure_bdTaxaPrior`).
   `d > b` is the case where `W_inf < 1`.

Exit code 1 on a disagreement.
"""
import json
import math
import random
import sys

TOL = 1e-8


def integral(f, a, b, n=2000):
    if a == b:
        return 0.0
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def generated(m):
    e = {x["lean"].split(".")[-1]: x for x in m["entries"]}
    ds = {d["theorem"].split(".")[-1]: d for d in e["birthDeathTaxa"]["law"]["display"]}

    def ev(key, V, F):
        return eval(ds[key]["py"], {"math": math, "V": V, "F": F})

    def dens(b, d, rho, x, steps=2000):
        V = {"b": b, "d": d, "ρ": rho, "n": len(x) + 1}
        F = {"integral": lambda f, a, b_: integral(f, a, b_, steps), "x": lambda j: x[j]}
        F["F"] = lambda t: ev("birthDeathTaxa_F", {**V, "t": t}, F)
        F["dF"] = lambda t: ev("birthDeathTaxa_F'", {**V, "t": t}, F)
        F["W"] = lambda t: ev("birthDeathTaxa_W", {**V, "t": t}, F)
        F["Winf"] = lambda: ev("birthDeathTaxa_Winf", V, F)
        return ev("birthDeathTaxa_density", V, F)
    return dens


# BEAST: YuleModel / BirthDeathGernhard08Model, LABELED, conditionalOnRoot = conditionalOnOrigin =
# false.  `heights` are the interior node heights, the root the largest.
def beast_log_density(r, a, rho, heights):
    n = len(heights) + 1
    two2nm1 = (n - 1) * math.log(2.0)
    log_l = two2nm1 - math.lgamma(n)                                   # logCoeff
    log_l += (n - 1) * math.log(r * rho) + n * math.log(1 - a)         # logTreeProbability
    root = max(heights)
    for h in heights:                                                  # calcLogNodeProbability
        mrh = -r * h
        z = math.log(rho + ((1 - rho) - a) * math.exp(mrh))
        l = -2 * z + mrh
        if h == root:
            l += mrh - z
        log_l += l
    return log_l


def random_heights(rng, n):
    h, out = 0.0, []
    for _ in range(n - 1):
        h += rng.expovariate(1.0) * 0.7 + 0.01
        out.append(h)
    return out


def main(map_path):
    dens = generated(json.load(open(map_path, encoding="utf-8")))
    rng = random.Random(7)
    bad = 0
    for _ in range(60):
        n = rng.randint(2, 8)
        r = rng.uniform(0.05, 2.5)
        a = rng.choice([0.0, rng.uniform(0.0, 0.97)])
        rho = rng.choice([1.0, rng.uniform(0.02, 1.0)])
        x = random_heights(rng, n)
        b, d = r / (1 - a), a * r / (1 - a)
        got = math.log(dens(b, d, rho, x))
        want = beast_log_density(r, a, rho, x)
        ok = abs(got - want) <= TOL * max(1.0, abs(want))
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} n={n} b={b:.4f} d={d:.4f} rho={rho:.3f}: "
              f"generated {got:.12f}, BEAST {want:.12f}")
    # d >= b: total mass |R_n| * \int over 0 < x_0 < ... < x_{n-2}
    for b, d, rho in [(1.0, 1.0, 1.0), (1.0, 1.0, 0.3), (1.0, 2.5, 1.0), (0.7, 1.9, 0.4)]:
        # substitute x = u / (1 - u) to integrate over (0, inf)
        def g2(u):
            if u >= 1.0:
                return 0.0
            x = u / (1 - u)
            return dens(b, d, rho, [x], 64) / (1 - u) ** 2
        m2 = integral(g2, 0.0, 1.0 - 1e-12, 4000)

        def g3(u1):
            if u1 >= 1.0:
                return 0.0
            x1 = u1 / (1 - u1)
            return integral(lambda x0: dens(b, d, rho, [x0, x1], 64), 0.0, x1, 60) / (1 - u1) ** 2
        m3 = 3 * integral(g3, 0.0, 1.0 - 1e-12, 400)
        for n, mass in ((2, m2), (3, m3)):
            # the tail is heavy at d = b (density ~ 1/x^2): allow the truncation error
            ok = abs(mass - 1) <= 2e-3
            bad += not ok
            print(f"{'ok ' if ok else 'BAD'} n={n} b={b} d={d} rho={rho}: total mass {mass:.6f}")
    print("all agree" if not bad else f"{bad} disagreements")
    return 1 if bad else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
