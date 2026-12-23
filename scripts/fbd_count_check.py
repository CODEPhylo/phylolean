#!/usr/bin/env python3
"""Numerical check of law (B) of the fossilized birth-death process: conditioned on the root age
and on the number of samples, the ages random (CODEPhylo/phylolean#15), and of the same law without
a root age. They are laws of the library (`fossilizedBirthDeath`, `fossilizedBirthDeathTaxa`), not
the PhyloSpec bindings, which condition on the ages of the taxa as well: their display theorems are
under `laws` in the map (`@[law_display]`).

    python3 scripts/fbd_count_check.py [phylolean-map.json]

The normaliser of law (B) is, in Lean (`BirthDeath/Forward/RootCountSA.lean`),

    Z_n(R) = P(n samples, both sides of the root sampled | root at R)
           = [z^n] (G(z, R) - p0(R))^2 = sum_{i=1}^{n-1} q_i q_{n-i},
    G(z, R) = p0(R; lam, mu, psi (1 - z), rho (1 - z)),   q_i = [z^i] G(z, R)

(`fbdNorm_eq_of_hasSum`, `fbdNorm_eq_sum`; removal probability 0). The closed forms are
REIMPLEMENTED here from the Lean definitions (`bdsP0`, `sampleCountPgf`), over the complex numbers.

Checks (exit status 1 if any fails):

1. **The engine's algorithm.** The coefficients by a discrete Fourier transform of the closed form
   at the points `rad e^{2 pi i k / M}` agree for two radii and two sizes `M`, are the convolution
   of the coefficients of `G`, and sum to `(1 - p0(R))^2`, the normaliser of law (A).
2. **The closed form at complex z**: against an RK4 integration of the backward equation
   `G' = lam G^2 - (lam + mu + psi) G + mu + psi z G`, `G(z, 0) = 1 - rho + rho z`.
3. **Against the density.** For n = 2 and n = 3 the unnormalised density of the tree,
   `2^(n-1)/n! g(R)^2 saRootMeasure`, is summed over the sets of sampled ancestors and the ranked
   trees and integrated over the sampling ages and the heights by quadrature. This does not use the
   generating function.
4. **Against simulation** of the process from the root: two lineages at R, n = 2, ..., 7.
5. **The displayed formula** (with `phylolean-map.json`, written by `lake exe phylospec-map`): the
   Python expressions generated from the display theorems of `fossilizedBirthDeath` and
   `fossilizedBirthDeathDivTurnover` are evaluated, `c_1`, `c_2`, `B`, `B'`, `p_0`, `g`, `w`, `Z`,
   `a_i`, `b_j`, `d_i` and `G` each from its own generated line, and `q_i` by a transform of the
   generated `G` at complex `z` (compared with check 1's, and the generated series `G = sum q_i z^i`
   at z = 1/2), from only the coordinates and the shape of the trees of
   `scripts/fbd_root_check.py`. The log-density is compared with law (A)'s density of that script
   (itself checked against BEAST's `SABirthDeathModel`), times `(1 - p0(R))^2 / Z_n`.
6. **The displayed formula without a root age** (with `phylolean-map.json`): the generated lines
   of `fossilizedBirthDeathTaxa` and `fossilizedBirthDeathTaxaDivTurnover` (#39), the origin
   integrated out. `Z_k` is computed by a transform of the generated generating function
   `log((1 + c_2(lam, mu, psi (1 - z), rho)) / (1 + c_2(lam, mu, psi (1 - z), rho (1 - z)))) / lam`
   at complex `z`, against the transform of `int_0^inf (G(z, T) - G_0(z, T)) dT`, the origin
   integral done by quadrature of the closed form `p0` of check 2; `Z_1` against `4 rho
   int_0^inf g`, and `Z_2` against the density summed over the sets of sampled ancestors and
   integrated over the sampling ages and the heights by quadrature. The generated log-density
   (with `g-bar`, `M`, `d_i`, `a_i`, `b_j`, `w`, `g` from their generated lines) is compared at the
   trees of `scripts/fbd_root_check.py`, read as trees without a root age (the root is the
   highest vertex), with the hand computation `2^(n-1)/n! int_M^inf g(T) dT prod_{a in A} psi/2
   prod_{tips} w(d_i) prod_{branchings, the root included} lam g(x_j) / Z_n`, the origin integral
   by quadrature.
"""

import cmath
import json
import math
import os
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbd_root_check import TREES, bdsG, bdsP0, lean_log_density, saTip  # noqa: E402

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
    """[z^n] f for n < M, by a discrete Fourier transform at rad e^{2 pi i k / M}: the engine's
    algorithm (a fast Fourier transform does the same sums in O(M log M))."""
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
    """Z_2 and Z_3 from the density, by Simpson's rule. W(y) is the factor of a tip sampled below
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
    z2 = 2 / 2 * gR2 * W[N] ** 2
    z3 = 4 / 6 * gR2 * W[N] * (3 * cherry + 6 * anc)
    return z2, z3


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


# --------------------------------------------------------------------------------------------
# The displayed formula
# --------------------------------------------------------------------------------------------


def coordinates(tree):
    """The taxa (age, is an ancestor) and the vertices below the root in order of rank (height,
    is a sampled ancestor) of a tree of fbd_root_check.py."""
    taxa, nodes = [], []

    def go(u, root):
        if u[0] == "tip":
            taxa.append((u[1], 0))
        elif u[0] == "sa":
            taxa.append((u[1], 1))
            nodes.append((u[1], 1))
            go(u[2], False)
        else:
            if not root:
                nodes.append((u[1], 0))
            go(u[2], False)
            go(u[3], False)

    go(tree, True)
    return taxa, sorted(nodes)


def display_log_density(ds, name, V, tree):
    """The log of the generated density of `name` at the tree, every named function evaluated from
    its own generated line. From the tree come only its coordinates (the ages x_i of the taxa, the
    heights y_j of the vertices below the root in order of rank), the set A of sampled ancestors
    and the rank r(i) of the vertex above each of them; a_i, b_j, d_i, q_i and Z are generated.
    Returns the log-density, Z, and the generated a, b, d, q for comparison."""
    taxa, nodes = coordinates(tree)
    n = len(taxa)
    assert len(nodes) == n - 2
    anc = {i for i, (_, is_anc) in enumerate(taxa) if is_anc}
    rank = {i: nodes.index((taxa[i][0], 1)) for i in anc}

    def functions(V, mod):
        """The birth-death-sampling functions at the parameters V, in the module `mod` (`math`,
        or `cmath` for the generating function at complex z)."""
        F = {}
        # a display shared by both parameterisations keeps the name of the first (fossilizedBirthDeath_a)
        line = lambda key: (ds.get(name + "_" + key) or ds["fossilizedBirthDeath_" + key])["py"]
        ev = lambda key, extra=None: eval(line(key),
                                          {"math": mod, "V": {**V, **(extra or {})}, "F": F})
        F["c1"] = lambda: ev("c1")
        F["c2"] = lambda: ev("c2")
        F["B"] = lambda t: ev("B", {"t": t})
        F["dB"] = lambda t: ev("B'", {"t": t})
        F["p0"] = lambda t: ev("p0", {"t": t})
        F["g"] = lambda t: ev("g", {"t": t})
        F["w"] = lambda s: ev("w", {"s": s})

        def p0at(t, l, m, p, r):
            # p_0(t; λ, μ, ψ, ρ): the same generated lines at the parameters written out
            W = ({"λ": l, "μ": m} if "λ" in V else {"r": l - m, "ε": m / l})
            return functions({**V, **W, "ψ": p, "ρ": r}, mod)[1]["p0"](t)

        F["p0at"] = p0at
        F["G"] = lambda z, t: ev("G", {"z": z, "t": t})
        return ev, F

    V = {**V, "n": n, "ι": range(n), "A": anc}
    ev, F = functions(V, math)
    _, Fc = functions(V, cmath)
    # q_i from the generated G by a discrete Fourier transform on the circle of radius rad
    M, rad = 256, 0.85
    vals = [Fc["G"](rad * cmath.exp(2j * math.pi * k / M), V["R"]) for k in range(M)]
    q = [(sum(vals[k] * cmath.exp(-2j * math.pi * i * k / M) for k in range(M)) / M / rad ** i).real
         for i in range(61)]
    F["q"] = lambda i: q[i]
    # the series at z = 1/2, to 61 terms: the rest is below 2^-60
    F["tsum"] = lambda f: sum(f(j) for j in range(61))
    F["Z"] = lambda: ev("Z")
    F["x"] = lambda i: taxa[i][0]
    F["y"] = lambda j: nodes[j][0]
    F["r"] = lambda i: rank[i]
    F["a"] = lambda i: ev("a", {"i": i})
    F["b"] = lambda j: ev("b", {"j": j})
    F["d"] = lambda i: ev("d", {"i": i})
    generated = {"a": [F["a"](i) for i in range(n)], "b": [F["b"](j) for j in range(n - 2)],
                 "d": [F["d"](i) for i in range(n)], "q": q,
                 "series": (ev("q", {"z": 0.5}), F["G"](0.5, V["R"]))}
    return math.log(ev("density")), F["Z"](), generated


# --------------------------------------------------------------------------------------------
# The reference suite (lake exe phylospec-ref): phylolean.FossilizedBirthDeathGivenCount
# --------------------------------------------------------------------------------------------

def from_newick(newick):
    """A sampled-ancestor tree of the reference suite, a sampled ancestor a leaf on a branch of
    length zero, as a tree of fbd_root_check.py."""
    import fbd_ages_check

    def conv(t):
        if t[0] == "leaf":
            return ("tip", t[2])
        _, h, l, r = t
        for a, b in ((l, r), (r, l)):
            if a[0] == "leaf" and a[2] == h:
                return ("sa", h, conv(b))
        return ("node", h, conv(l), conv(r))

    return conv(fbd_ages_check.parse(newick))


def reference_log_density(binding, lam, mu, psi, rho, newick):
    """The log-density of a reference case of `fossilizedBirthDeath` or
    `fossilizedBirthDeathTaxa`, by hand: the factors of the tree, and the normaliser as a
    coefficient by a discrete Fourier transform of the closed form (root age given) or of the
    origin integral by quadrature (no root age)."""
    tree = from_newick(newick)
    n = len(taxa_coordinates(tree)[0])
    if binding == "fossilizedBirthDeath":
        Zn = root_coefficients(lam, mu, psi, rho, tree[1])[n]
        return (lean_log_density(tree, lam, mu, psi, rho, 0.0, False)
                + 2 * math.log(1 - bdsP0(lam, mu, psi, rho, tree[1])) - math.log(Zn))
    Zn = taxa_norm_quad(lam, mu, psi, rho, K=n + 1)[n]
    return taxa_hand_log_density(tree, lam, mu, psi, rho, Zn)


def law_displays(m):
    """The display theorems of the laws that are not PhyloSpec bindings (`laws` in the map), by the
    short name of the law and of the theorem."""
    return {l["lean"].split(".")[-1]: {d["theorem"].split(".")[-1]: d for d in l["display"]}
            for l in m["laws"]}


def reference_display(laws, binding, lam, mu, psi, rho, newick):
    """The same from the density displayed for the law (phylolean-map.json, `law_displays`), every
    named function from its own generated line."""
    tree = from_newick(newick)
    ds = laws[binding]
    V = {"λ": lam, "μ": mu, "ψ": psi, "ρ": rho}
    if binding == "fossilizedBirthDeath":
        return display_log_density(ds, binding, {**V, "R": tree[1]}, tree)[0]
    return taxa_display(ds, binding, V, tree)[0]


# --------------------------------------------------------------------------------------------
# The displayed formula without a root age (#39)
# --------------------------------------------------------------------------------------------


def simpson_fn(f, a, b, N=4000):
    h = (b - a) / N
    s = f(a) + f(b) + sum((4 if i % 2 else 2) * f(a + i * h) for i in range(1, N))
    return s * h / 3


def gbar_quad(lam, mu, psi, rho, h):
    """int_h^inf g(T) dT, by quadrature: g decays like exp(-c1 T)."""
    c1 = math.sqrt((lam - mu - psi) ** 2 + 4 * lam * psi)
    return simpson_fn(lambda T: bdsG(lam, mu, psi, rho, T), h, h + 45 / c1)


def taxa_norm_quad(lam, mu, psi, rho, K=9, M=64, rad=0.5):
    """Z_k, k < K, as [z^k] int_0^inf (G(z, T) - G_0(z, T)) dT: G = p0(T; lam, mu, psi (1 - z),
    rho (1 - z)), G_0 the same with rho; the origin integral by quadrature."""
    def f(z):
        c1 = abs(cmath.sqrt((lam - mu - psi * (1 - z)) ** 2 + 4 * lam * psi * (1 - z)))
        return simpson_fn(lambda T: p0c(lam, mu, psi * (1 - z), rho * (1 - z), T)
                          - p0c(lam, mu, psi * (1 - z), rho, T), 0.0, 45 / c1, 3000)
    return coefficients(f, M, rad)[:K]


def taxa_Z2_density(lam, mu, psi, rho, N=3000):
    """Z_2 from the density: one ranked tree with the root at y; no ancestor: both tips below y,
    one at least at the present, lam g(y) gbar(y) (W(y)^2 - (W(y) - 4 rho)^2); one of the two taxa
    an ancestor at y: psi/2 4 rho gbar(y). W(y) = 4 rho + int_0^y w; gbar by quadrature."""
    c1 = math.sqrt((lam - mu - psi) ** 2 + 4 * lam * psi)
    top = 45 / c1
    h = top / N
    w = lambda s: psi * bdsP0(lam, mu, psi, rho, s) / bdsG(lam, mu, psi, rho, s)
    g = lambda s: bdsG(lam, mu, psi, rho, s)
    W = [4 * rho]
    for i in range(N):
        a = i * h
        W.append(W[-1] + h / 6 * (w(a) + 4 * w(a + h / 2) + w(a + h)))
    Gb = [0.0] * (N + 1)  # gbar on the grid, from the top
    Gb[N] = gbar_quad(lam, mu, psi, rho, top)
    for i in range(N - 1, -1, -1):
        a = i * h
        Gb[i] = Gb[i + 1] + h / 6 * (g(a) + 4 * g(a + h / 2) + g(a + h))
    vals = [lam * g(i * h) * Gb[i] * (W[i] ** 2 - (W[i] - 4 * rho) ** 2)
            + 2 * (psi / 2) * 4 * rho * Gb[i] for i in range(N + 1)]
    return (vals[0] + vals[-1] + sum((4 if i % 2 else 2) * v
                                     for i, v in enumerate(vals[1:-1], 1))) * h / 3


def taxa_coordinates(tree):
    """The taxa (age, is an ancestor) and all the vertices in order of rank, the root included
    (height, is a sampled ancestor), of a tree of fbd_root_check.py read without a root age."""
    taxa, nodes = [], []

    def go(u):
        if u[0] == "tip":
            taxa.append((u[1], 0))
        elif u[0] == "sa":
            taxa.append((u[1], 1))
            nodes.append((u[1], 1))
            go(u[2])
        else:
            nodes.append((u[1], 0))
            go(u[2])
            go(u[3])

    go(tree)
    return taxa, sorted(nodes)


def taxa_hand_log_density(tree, lam, mu, psi, rho, Zn):
    taxa, nodes = taxa_coordinates(tree)
    n = len(taxa)
    M = nodes[-1][0] if n >= 2 else 0.0
    out = (n - 1) * math.log(2) - math.lgamma(n + 1) + math.log(gbar_quad(lam, mu, psi, rho, M))
    for age, anc in taxa:
        out += math.log(psi / 2) if anc else math.log(saTip(lam, mu, psi, rho, 0.0, age))
    for hgt, anc in nodes:
        if not anc:
            out += math.log(lam * bdsG(lam, mu, psi, rho, hgt))
    return out - math.log(Zn)


def taxa_display(ds, name, V, tree, M=64, rad=0.5):
    """The generated density of `name` at the tree read without a root age, every named function
    from its own generated line, Z_k by a transform of the generated generating function. Returns
    the log-density, the generated Z_k, and the generated a, b, d, M."""
    taxa, nodes = taxa_coordinates(tree)
    n = len(taxa)
    anc = {i for i, (_, is_anc) in enumerate(taxa) if is_anc}
    rank = {i: nodes.index((taxa[i][0], 1)) for i in anc}

    def functions(V, mod):
        F = {}
        line = lambda key: (ds.get(name + "_" + key) or ds.get("fossilizedBirthDeathTaxa_" + key)
                            or ds["fossilizedBirthDeath_" + key])["py"]
        ev = lambda key, extra=None: eval(line(key),
                                          {"math": mod, "V": {**V, **(extra or {})}, "F": F})
        for key, py in (("c1", "c1"), ("c2", "c2")):
            F[py] = (lambda k: lambda: ev(k))(key)
        F["B"] = lambda t: ev("B", {"t": t})
        F["dB"] = lambda t: ev("B'", {"t": t})
        F["p0"] = lambda t: ev("p0", {"t": t})
        F["g"] = lambda t: ev("g", {"t": t})
        F["w"] = lambda s: ev("w", {"s": s})
        F["gbar"] = lambda h: ev("gbar", {"h": h})
        F["c1at"] = lambda l, m, p: ev("c1at", {"λ": l, "μ": m, "ψ": p})
        F["c2at"] = lambda l, m, p, r: ev("c2at", {"λ": l, "μ": m, "ψ": p, "ρ": r})
        return ev, F

    V = {**V, "n": n, "ι": range(n), "A": anc}
    ev, F = functions(V, math)
    evc, _ = functions(V, cmath)
    Z = coefficients(lambda z: evc("Z", {"z": z}), M, rad)
    F["Zn"] = lambda k: Z[k]
    F["x"] = lambda i: taxa[i][0]
    F["y"] = lambda j: nodes[j][0]
    F["r"] = lambda i: rank[i]
    F["M"] = lambda: ev("M")
    F["a"] = lambda i: ev("a", {"i": i})
    F["b"] = lambda j: ev("b", {"j": j})
    F["d"] = lambda i: ev("d", {"i": i})
    gen = {"a": [F["a"](i) for i in range(n)], "b": [F["b"](j) for j in range(n - 1)],
           "d": [F["d"](i) for i in range(n)], "M": F["M"]()}
    return math.log(ev("density")), Z, gen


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
        Z = root_coefficients(lam, mu, psi, rho, R)
        Z2 = root_coefficients(lam, mu, psi, rho, R, M=512, rad=0.6)
        q = lineage_coefficients(lam, mu, psi, rho, R)
        p0 = bdsP0(lam, mu, psi, rho, R)
        for n in (2, 3, 5, 10, 20):
            check(f"{tag}: Z_{n}, M=256 rad=0.85 vs M=512 rad=0.6", Z[n], Z2[n], 1e-10)
            check(f"{tag}: Z_{n} vs sum_i q_i q_(n-i)", Z[n],
                  sum(q[i] * q[n - i] for i in range(1, n)), 1e-10)
        check(f"{tag}: Z_0", Z[0], 0.0, 1e-12)
        check(f"{tag}: Z_1", Z[1], 0.0, 1e-12)
        check(f"{tag}: q_0 vs p0(R)", q[0], p0, 1e-12)
        # n < 80: beyond, the rounding error of the transform, times rad^-n, is not small
        check(f"{tag}: sum_(n<80) Z_n vs (1 - p0(R))^2", sum(Z[:80]), (1 - p0) ** 2, 1e-8)

    print("2. the closed form at complex z against the backward equation")
    for lam, mu, psi, rho, R in params:
        for z in (0.85 * cmath.exp(2j * math.pi * k / 7) for k in (1, 3, 5)):
            a, b = pgf(lam, mu, psi, rho, z, R), pgf_rk4(lam, mu, psi, rho, z, R)
            check(f"lam={lam} mu={mu} psi={psi} rho={rho} R={R} z={z:.3f}: |closed - RK4|",
                  abs(a - b), 0.0, 1e-9)

    print("3. Z_2 and Z_3 against the density, integrated")
    for lam, mu, psi, rho, R in params:
        Z = root_coefficients(lam, mu, psi, rho, R)
        z2, z3 = quadrature(lam, mu, psi, rho, R)
        tag = f"lam={lam} mu={mu} psi={psi} rho={rho} R={R}"
        check(f"{tag}: Z_2, transform vs density", Z[2], z2, 1e-8)
        check(f"{tag}: Z_3, transform vs density", Z[3], z3, 1e-8)

    print("4. against simulation of two lineages at the root")
    rng = random.Random(20)
    reps = 200000
    for lam, mu, psi, rho, R in params[:2]:
        Z = root_coefficients(lam, mu, psi, rho, R)
        hits = [0] * 8
        for _ in range(reps):
            a = simulate_count(lam, mu, psi, rho, R, rng)
            b = simulate_count(lam, mu, psi, rho, R, rng)
            if a > 0 and b > 0 and a + b < 8:
                hits[a + b] += 1
        for n in range(2, 8):
            est = hits[n] / reps
            se = math.sqrt(Z[n] * (1 - Z[n]) / reps)
            count += 1
            ok = abs(est - Z[n]) <= 4 * se
            bad += not ok
            print(f"{'ok ' if ok else 'BAD'} lam={lam} mu={mu} psi={psi} rho={rho} R={R}: "
                  f"Z_{n} = {Z[n]:.6f}, simulated {est:.6f} (se {se:.6f})")

    if len(sys.argv) > 1:
        print("5. the displayed formula")
        m = json.load(open(sys.argv[1], encoding="utf-8"))
        laws = law_displays(m)
        for name in ("fossilizedBirthDeath", "fossilizedBirthDeathDivTurnover"):
            ds = laws[name]
            for lam, mu, psi, rho, _ in params[:3]:
                for label, tree in TREES:
                    if rho == 0 and any(a == 0 and anc == 0 for a, anc in coordinates(tree)[0]):
                        continue  # a tip at the present has density 0 without sampling there
                    R = tree[1]
                    n = len(coordinates(tree)[0])
                    if name == "fossilizedBirthDeath":
                        V = {"λ": lam, "μ": mu, "ψ": psi, "ρ": rho, "R": R}
                    else:
                        V = {"r": lam - mu, "ε": mu / lam, "ψ": psi, "ρ": rho, "R": R}
                    q = lineage_coefficients(lam, mu, psi, rho, R)
                    Zn = root_coefficients(lam, mu, psi, rho, R)[n]
                    got, Zdisp, gen = display_log_density(ds, name, V, tree)
                    taxa, nodes = coordinates(tree)
                    tag0 = f"{name} {label} (lam={lam} mu={mu} psi={psi} rho={rho})"
                    count += 1
                    same = (gen["a"] == [t[1] for t in taxa] and gen["b"] == [v[1] for v in nodes]
                            and gen["d"] == [t[0] for t in taxa])
                    bad += not same
                    print(f"{'ok ' if same else 'BAD'} {tag0}: generated a_i, b_j, d_i are the "
                          f"tree's")
                    check(f"{tag0}: q_i from the generated G vs the closed form, largest difference",
                          max(abs(gen["q"][i] - q[i]) for i in range(n + 1)), 0.0, 1e-9)
                    check(f"{tag0}: generated series sum_i q_i z^i vs G(z, R) at z = 1/2",
                          gen["series"][0], gen["series"][1], 1e-9)
                    want = (lean_log_density(tree, lam, mu, psi, rho, 0.0, False)
                            + 2 * math.log(1 - bdsP0(lam, mu, psi, rho, R)) - math.log(Zn))
                    tag = f"{name} {label} (lam={lam} mu={mu} psi={psi} rho={rho})"
                    check(f"{tag}: generated Z", Zdisp, Zn, 1e-9)
                    check(f"{tag}: generated log-density", got, want, 1e-9)
    else:
        print("5. the displayed formula: skipped (no phylolean-map.json given)")

    if len(sys.argv) > 1:
        print("6. the displayed formula without a root age")
        taxa_params = [  # lam, mu, psi, rho: rho > 0, mu = 0 allowed
            (1.0, 0.5, 0.4, 0.6),
            (1.3, 0.9, 0.2, 0.1),
            (2.0, 0.0, 0.5, 0.5),  # at mu = 0, rho = 1 no lineage dies unsampled: w = 0 at a fossil
        ]
        m = json.load(open(sys.argv[1], encoding="utf-8"))
        laws = law_displays(m)
        for lam, mu, psi, rho in taxa_params:
            tag = f"lam={lam} mu={mu} psi={psi} rho={rho}"
            Zq = taxa_norm_quad(lam, mu, psi, rho)
            check(f"{tag}: Z_1 by the origin integral vs 4 rho int_0^inf g", Zq[1],
                  4 * rho * gbar_quad(lam, mu, psi, rho, 0.0), 1e-8)
            check(f"{tag}: Z_2 by the origin integral vs the density integrated", Zq[2],
                  taxa_Z2_density(lam, mu, psi, rho), 1e-7)
            for name in ("fossilizedBirthDeathTaxa", "fossilizedBirthDeathTaxaDivTurnover"):
                ds = laws[name]
                if name == "fossilizedBirthDeathTaxa":
                    V = {"λ": lam, "μ": mu, "ψ": psi, "ρ": rho}
                else:
                    V = {"r": lam - mu, "ε": mu / lam, "ψ": psi, "ρ": rho}
                first = True
                for label, tree in TREES:
                    taxa, nodes = taxa_coordinates(tree)
                    n = len(taxa)
                    got, Zgen, gen = taxa_display(ds, name, V, tree)
                    tag0 = f"{name} {label} ({tag})"
                    if first:
                        first = False
                        check(f"{name} ({tag}): generated Z_k vs the origin integral, largest "
                              f"difference, k < 9", max(abs(Zgen[k] - Zq[k]) for k in range(9)),
                              0.0, 1e-8)
                    count += 1
                    same = (gen["a"] == [t[1] for t in taxa] and gen["b"] == [v[1] for v in nodes]
                            and gen["d"] == [t[0] for t in taxa] and gen["M"] == nodes[-1][0])
                    bad += not same
                    print(f"{'ok ' if same else 'BAD'} {tag0}: generated a_i, b_j, d_i, M are "
                          f"the tree's")
                    want = taxa_hand_log_density(tree, lam, mu, psi, rho,
                                                 taxa_norm_quad(lam, mu, psi, rho, K=n + 1)[n])
                    check(f"{tag0}: generated log-density", got, want, 1e-8)
    else:
        print("6. the displayed formula without a root age: skipped (no phylolean-map.json given)")

    print(f"{count - bad} of {count} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
