#!/usr/bin/env python3
"""Numerical check of the fossilized birth-death reference values given the taxa and their ages:
PhyloSpec's `FossilizedBirthDeath` with a root age (`fbdGivenAges`) and without (`fbdGivenAgesTaxa`),
and the law given the origin (`saPrior`); the programs `logFBDRootAgesS`, `logFBDAgesS`,
`logFBDOriginAgesS` of PhyloLean/Exec/FBDStable.lean. The route shares nothing with the programs but
the functions g and p0.

    python3 scripts/fbd_ages_check.py ref.json

The programs get the normaliser from the polynomial recursion of the ages. Here it is the total
weight of the labelled sampled-ancestor trees with the given sampling ages, counted by the number
of lineages: W_k(x) is the weight of the forests with k lineages at the height x,

    W_m(0) = (4 rho)^m                               m samples at the present
    dW_k/dx = C(k+1, 2) lam g(x) W_{k+1}(x)          a branching joins two of k+1 lineages
    at a fossil age s:  W_k(s+) = w(s) W_{k-1}(s) + k (psi/2) W_k(s)
                                                     a new tip, or a sampled ancestor on one of k

integrated by Runge-Kutta. Then

    given the origin T:        Z = g(T) W_1(T)
    given the root age R:      Z = W_2(R)              the two lineages join at R
    the origin integrated out: Z = int g(T) W_1(T) dT over the origins T above the oldest sample
                               (carried with the equations, up to where g is negligible)

and the density of a tree against the reference measure on labelled unoriented sampled-ancestor
trees is the product of its factors, psi/2 for a sampled ancestor, w for a tip, lam g for a
branching and the origin's factor, over Z. Exit status 1 on a disagreement.
"""

import json
import math
import sys

TOL = 1e-7


def consts(lam, mu, psi, rho):
    c1 = math.sqrt((lam - mu - psi) ** 2 + 4 * lam * psi)
    c2 = -(lam - mu - 2 * lam * rho - psi) / c1
    return c1, c2


def B(V, t):
    lam, mu, psi, rho = V
    c1, c2 = consts(*V)
    return math.exp(-c1 * t / 2) * (1 - c2) + math.exp(c1 * t / 2) * (1 + c2)


def g(V, t):
    return 1 / B(V, t) ** 2


def p0(V, t):
    lam, mu, psi, rho = V
    c1, c2 = consts(*V)
    e = math.exp(-c1 * t)
    return (lam + mu + psi - c1 * ((1 + c2) - e * (1 - c2)) / ((1 + c2) + e * (1 - c2))) / (2 * lam)


def w(V, s):
    lam, mu, psi, rho = V
    return 4 * rho if s == 0 else psi * p0(V, s) / g(V, s)


def parse(newick):
    """Newick to nested ("leaf", name, height) / ("node", height, left, right)."""
    pos = 0

    def sub():
        nonlocal pos
        if newick[pos] == "(":
            pos += 1
            a, la = sub()
            assert newick[pos] == ","
            pos += 1
            b, lb = sub()
            assert newick[pos] == ")"
            pos += 1
            node = ("n", a, la, b, lb)
        else:
            j = pos
            while newick[pos] not in ":,();":
                pos += 1
            node = ("l", newick[j:pos])
        length = 0.0
        if newick[pos] == ":":
            pos += 1
            j = pos
            while newick[pos] not in ",();":
                pos += 1
            length = float(newick[j:pos])
        return node, length

    tree, _ = sub()

    def depth(t):
        return 0.0 if t[0] == "l" else max(t[2] + depth(t[1]), t[4] + depth(t[3]))

    D = depth(tree)

    def conv(t, d):
        if t[0] == "l":
            h = D - d
            return ("leaf", t[1], 0.0 if abs(h) < 1e-12 * D else h)
        return ("node", D - d, conv(t[1], d + t[2]), conv(t[3], d + t[4]))

    return conv(tree, 0.0)


def parts(t):
    """(sampling ages of all samples, ages of the tips, number of ancestors, branching heights)."""
    if t[0] == "leaf":
        return [t[2]], [t[2]], 0, []
    _, h, l, r = t
    for a, b in ((l, r), (r, l)):
        if a[0] == "leaf" and a[2] == h:
            ages, tips, k, xs = parts(b)
            return ages + [h], tips, k + 1, xs
    al, tl, kl, xl = parts(l)
    ar, tr, kr, xr = parts(r)
    return al + ar, tl + tr, kl + kr, [h] + xl + xr


def weights(V, ages, upto, steps=4000):
    """W_k at the height `upto`, k = 1..n, by RK4 between the fossil ages."""
    lam, mu, psi, rho = V
    n = len(ages)
    m = sum(1 for a in ages if a == 0)
    W = [0.0] * (n + 2)
    W[m] = (4 * rho) ** m
    x = 0.0

    def f(x, W):
        gx = lam * g(V, x)
        return [0.0] + [math.comb(k + 1, 2) * gx * W[k + 1] for k in range(1, n + 1)] + [0.0]

    def run(x, W, y):
        h = (y - x) / steps
        for _ in range(steps):
            k1 = f(x, W)
            k2 = f(x + h / 2, [a + h / 2 * b for a, b in zip(W, k1)])
            k3 = f(x + h / 2, [a + h / 2 * b for a, b in zip(W, k2)])
            k4 = f(x + h, [a + h * b for a, b in zip(W, k3)])
            W = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(W, k1, k2, k3, k4)]
            x += h
        return W

    for s in sorted(a for a in ages if a != 0):
        if s > upto:
            break
        W = run(x, W, s)
        x = s
        W = [0.0] + [w(V, s) * W[k - 1] + k * psi / 2 * W[k] for k in range(1, n + 1)] + [0.0]
    return run(x, W, upto)


def origin_integral(V, ages, top, steps=20000):
    """int_top^infinity g(T) W_1(T) dT, `top` the oldest sampling age: the integral carried as one
    more unknown of the equations, by RK4 up to where g, which decays as exp(-c1 T), is negligible."""
    lam, mu, psi, rho = V
    n = len(ages)
    c1, _ = consts(*V)
    W = weights(V, ages, top) + [0.0]
    x, h = top, 60 / c1 / steps

    def f(x, W):
        gx = g(V, x)
        return ([0.0] + [math.comb(k + 1, 2) * lam * gx * W[k + 1] for k in range(1, n + 1)]
                + [0.0, gx * W[1]])

    for _ in range(steps):
        k1 = f(x, W)
        k2 = f(x + h / 2, [a + h / 2 * b for a, b in zip(W, k1)])
        k3 = f(x + h / 2, [a + h / 2 * b for a, b in zip(W, k2)])
        k4 = f(x + h, [a + h * b for a, b in zip(W, k3)])
        W = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(W, k1, k2, k3, k4)]
        x += h
    return W[-1]


def log_density(V, t, form, T=None):
    lam, mu, psi, rho = V
    ages, tips, k, xs = parts(t)
    n = len(ages)
    logp = k * math.log(psi / 2) + sum(math.log(w(V, d)) for d in tips)
    if form == "origin":
        logp += sum(math.log(lam * g(V, x)) for x in xs) + math.log(g(V, T))
        Z = g(V, T) * weights(V, ages, T)[1]
    elif form == "root":
        assert xs and xs[0] == t[1], "the root is a branching"
        logp += sum(math.log(lam * g(V, x)) for x in xs[1:])
        Z = weights(V, ages, t[1])[2]
    else:
        top = t[1]
        c1, c2 = consts(*V)
        gbar = 1 / (c1 * (1 + c2) * ((1 - c2) + (1 + c2) * math.exp(c1 * top)))
        logp += sum(math.log(lam * g(V, x)) for x in xs) + math.log(gbar)
        Z = origin_integral(V, ages, max(ages))
    return logp - math.log(Z), math.log(Z)


FORMS = {"PhyloLean.saPrior": "origin", "PhyloLean.Spec.fbdGivenAges": "root",
         "PhyloLean.Spec.fbdGivenAgesTaxa": "integrated"}


def main():
    ref = json.load(open(sys.argv[1]))
    bad = n = 0
    for e in ref:
        form = FORMS.get(e["binding"])
        if form is None:
            continue
        a = e["arguments"]
        V = (a["speciationRate"], a["extinctionRate"], a["serialSamplingRate"],
             a["samplingProbability"])
        t = parse(e["newick"])
        mine, logz = log_density(V, t, form, a.get("origin"))
        n += 1
        ok = abs(mine - e["logDensity"]) < TOL and abs(logz - e["logNormaliser"]) < TOL
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} {form:10s} {e['tree']:8s} {V} "
              f"reference {e['logDensity']:.12f} independent {mine:.12f} "
              f"normaliser {e['logNormaliser']:.12f} independent {logz:.12f}")
    print(f"{n - bad} of {n} agree")
    return 1 if bad or n == 0 else 0


if __name__ == "__main__":
    sys.exit(main())
