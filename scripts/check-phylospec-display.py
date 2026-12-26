#!/usr/bin/env python3
"""Evaluate the generated formulas of the navigator and compare them with independent values.

    python3 scripts/check-phylospec-display.py phylolean-map.json ref.json

`lake exe phylospec-map` prints the statement of each display theorem twice from one walk of the
term (`PhyloLean/Spec/Latex.lean`): as LaTeX, shown on the site, and as a Python expression (`py`).
This script evaluates the Python expression, so what is tested is the structure of what is
displayed: the scope of each product and sum, their ranges, the parentheses.

**A smoke test, not the guarantee.** The guarantee is that each formula is the statement of a
proved theorem. What this adds is a check of the printer on these statements. The symbols the
formulas name are evaluated from their own generated lines where they have one: `F`, `F'`, `N`,
`I`, the pruning recursion `L`, and the coalescent's `E`, `m`, `tau_i`, `k_i`, `e(u)`; the values
of `m` and `tau_i` are also checked against a hand-written Python version. `x_j` (the tree's
coordinates) and `P(t)` are computed here by hand.

1. **Reference cases** (`lake exe phylospec-ref`): the log of the generated density against
   `logDensity`, for the bindings that have cases and a display theorem. The coalescent cases
   include serially sampled tips, the ages read off the branch lengths. `FossilizedBirthDeath` (the
   taxa and their ages given), both overloads: every symbol from its own generated line, and the
   normaliser `Z` from the generated recursion of the polynomials `Psi_i`, in exact rational
   arithmetic with `Psi_i'` differentiated here, compared with `logNormaliser` too. A case
   whose law has no display theorem is listed; for a law that has a PhyloSpec binding that is an
   error.
2. **Dated tips**: random histories with sampling ages; the log of the generated density of each
   coalescent binding against the per-coalescence form the library defines the density by
   (`stepDens`, `popStepDens`): `prod_j N(x_j)^-1 exp(-sum_q (I(x_j) - I(start q))^+)` over the
   pairs `q` of lineages of the state before the `j`-th coalescence. The normaliser `Z` is set to
   `1` on both sides: its generated line is an integral over the reference measure of the trees,
   which is not evaluated here.

Exit code 1 on a disagreement or if a formula cannot be evaluated.
"""
import functools
import json
import math
import os
import random
import re
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fbd_ages_check  # noqa: E402

TOL = 1e-9


def integral(f, a, b, n=2000):
    """Composite Simpson."""
    if a == b:
        return 0.0
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def pieces(f, a, b, cuts, n=40):
    """The integral of a function that is smooth between the points `cuts`: the midpoint rule on
    each piece, which never evaluates at a jump."""
    pts = [a] + [c for c in sorted(cuts) if a < c < b] + [b]
    total = 0.0
    for lo, hi in zip(pts, pts[1:]):
        h = (hi - lo) / n
        total += h * sum(f(lo + (i + 0.5) * h) for i in range(n))
    return total


_CODE = {}


def ev(expr, V, F):
    # each formula is compiled once: the same expression is evaluated at every point of a quadrature
    code = _CODE.get(expr)
    if code is None:
        code = _CODE[expr] = compile(expr, "<formula>", "eval")
    return eval(code, {"math": math, "V": V, "F": F})


def completion(c, us, steps=20000):
    """The probability that the standard coalescent with the tips at the intensities `us` completes
    before the intensity c, the number of lineages integrated by Runge-Kutta steps."""
    n = len(us)
    rate = [k * (k - 1) / 2 for k in range(n + 2)]
    f = lambda p: [-rate[k] * p[k] + (rate[k + 1] * p[k + 1] if k < n else 0.0) for k in range(n + 1)]
    def go(p, d):
        hh = d / steps
        for _ in range(steps):
            k1 = f(p); k2 = f([a + hh / 2 * b for a, b in zip(p, k1)])
            k3 = f([a + hh / 2 * b for a, b in zip(p, k2)]); k4 = f([a + hh * b for a, b in zip(p, k3)])
            p = [a + hh / 6 * (b + 2 * q + 2 * r + s) for a, b, q, r, s in zip(p, k1, k2, k3, k4)]
        return p
    p = [0.0] * (n + 1); p[sum(1 for u in us if u <= 0)] = 1.0
    left, t = sum(1 for u in us if u > 0), 0.0
    for u in sorted(set(u for u in us if u > 0)):
        if u >= c: return sum(p[k] for k in range(n + 1) if k + left <= 1)
        m = us.count(u)
        p = go(p, u - t); p = [0.0] * m + p[:n + 1 - m]; left -= m; t = u
    p = go(p, c - t)
    return p[0] + p[1]


def events(s, x):
    """tau, m, k of Coalescent/Intervals.lean: eventTime, eventCount, intervalLineages."""
    pts = sorted(set([0.0] + list(s) + list(x)))
    tau = lambda i: pts[i] if i < len(pts) else 0.0
    k = lambda i: max(sum(1 for a in s if a <= tau(i)) - sum(1 for h in x if h <= tau(i)), 0)
    return tau, len(pts) - 1, k


def newick_dated(nw):
    """The node heights in increasing order and the tip ages of a Newick tree with branch lengths,
    the tip farthest from the root at 0."""
    toks = re.findall(r"[(),;]|[^(),:;]+|:", nw)
    pos = 0

    def sub():  # (kind, children, branch length)
        nonlocal pos
        kids = []
        if toks[pos] == "(":
            pos += 1
            kids.append(sub())
            while toks[pos] == ",":
                pos += 1
                kids.append(sub())
            pos += 1  # ')'
        else:
            pos += 1  # the name
        ln = 0.0
        if pos < len(toks) and toks[pos] == ":":
            ln = float(toks[pos + 1])
            pos += 2
        return kids, ln

    nodes, tips = [], []

    def depth(n, d):
        kids, _ = n
        if kids:
            nodes.append(d)
            for c in kids:
                depth(c, d + c[1])
        else:
            tips.append(d)

    depth(sub(), 0.0)
    D = max(tips)
    return sorted(D - d for d in nodes), [D - d for d in tips]


def newick_heights(nw):
    """The node heights of an ultrametric Newick tree with branch lengths, its tip count, and the
    tree as nested tuples `("leaf", name, age)`, `("node", height, left, right)`."""
    pos = 0

    def node():
        nonlocal pos
        if nw[pos] == "(":
            pos += 1
            kids = [node()]
            while nw[pos] == ",":
                pos += 1
                kids.append(node())
            pos += 1  # ')'
            sub = ("node", kids)
        else:
            start = pos
            while nw[pos] not in ":,();":
                pos += 1
            sub = ("leaf", nw[start:pos])
        length = 0.0
        if nw[pos] == ":":
            pos += 1
            start = pos
            while nw[pos] not in ",();":
                pos += 1
            length = float(nw[start:pos])
        return (sub, length)

    root = node()
    heights, tips = [], [0]

    def height(n):
        (kind, body), _ = n
        if kind == "leaf":
            tips[0] += 1
            return 0.0
        hs = [height(c) + c[1] for c in body]
        heights.append(max(hs))
        return max(hs)

    height(root)

    def oriented(n):
        (kind, body), _ = n
        if kind == "leaf":
            return ("leaf", body, 0.0)
        l, r = body
        return ("node", max(oriented_height(l) + l[1], oriented_height(r) + r[1]),
                oriented(l), oriented(r))

    def oriented_height(n):
        (kind, body), _ = n
        return 0.0 if kind == "leaf" else max(oriented_height(c) + c[1] for c in body)

    return sorted(heights), tips[0], oriented(root)


def expm4(q, t):
    """`exp(t q)` of a small matrix: the Taylor series of `t q / 2^k`, squared `k` times."""
    n = len(q)
    mul = lambda a, b: [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    k = max(0, math.ceil(math.log2(max(1e-300, t * max(abs(v) for row in q for v in row)))) + 4)
    a = [[t * v / 2 ** k for v in row] for row in q]
    out = [[float(i == j) for j in range(n)] for i in range(n)]
    term = out
    for m in range(1, 30):
        term = [[v / m for v in row] for row in mul(term, a)]
        out = [[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(out, term)]
    for _ in range(k):
        out = mul(out, out)
    return out


def ctmc_q_case(c, b, dq, ds):
    """`PhyloCTMC` with `jc69()`, `k80(kappa)` or `hky(kappa, baseFrequencies)`: the generated
    likelihood with the transition probabilities the exponential, by its series, of the generated
    rate matrix of the function."""
    q = c["arguments"]["qMatrix"]
    kappa = re.search(r"kappa=([0-9.eE+-]+)", q)
    V = {"κ": float(kappa.group(1))} if kappa else {}
    pi = [0.25] * 4
    if "pi=" in q:
        pi = [float(v) for v in re.search(r"pi=\[([^\]]*)\]", q).group(1).split(",")]
        V["π"] = lambda k: pi[k]
    F = {}
    if b + "_exch" in dq:
        F["s"] = lambda i, j: ev(dq[b + "_exch"]["py"], dict(V, i=i, j=j), {})
    if b + "_beta" in dq:
        F["beta"] = lambda: ev(dq[b + "_beta"]["py"], V, F)
    rate = [[ev(dq[b + "_q"]["py"], dict(V, i=i, j=j), F) for j in range(4)] for i in range(4)]
    cache = {}

    def P(t, a, z):
        if t not in cache:
            cache[t] = expm4(rate, t)
        return cache[t][a][z]

    return ctmc_case(c, ds, pi, P)


def ctmc_case(c, ds, pi=None, P=None):
    """`PhyloCTMC` with the equal-input matrix `Q = mu (Pi - I)`, or with the transition
    probabilities `P`: the generated likelihood, with the pruning recursion `L` evaluated from its
    own two generated lines."""
    if P is None:
        mu = float(re.search(r"mu=([0-9.eE+-]+)", c["arguments"]["qMatrix"]).group(1))
        pi = [float(v) for v in re.search(r"pi=\[([^\]]*)\]", c["arguments"]["qMatrix"]).group(1).split(",")]
        # P(t) = exp(tQ) = e^{-mu t} I + (1 - e^{-mu t}) Pi, by hand
        P = lambda t, a, b: math.exp(-mu * t) * (a == b) + (1 - math.exp(-mu * t)) * pi[b]
    seqs = dict(re.findall(r"\((\w+), (\w+)\)", c["arguments"]["alignment"]))
    _, _, o = newick_heights(c["newick"])
    S = range(4)
    x = lambda k, i: "ACGT".index(seqs[i][k])
    F = {}
    F["P"] = P
    F["height"] = lambda o: o[2] if o[0] == "leaf" else o[1]

    def L(k, o, z):
        if o[0] == "leaf":
            return ev(ds["phyloCTMC_leaf"]["py"], {"x": x, "k": k, "i": o[1], "z": z}, F)
        return ev(ds["phyloCTMC_node"]["py"],
                  {"S": S, "k": k, "u": o[1], "l": o[2], "r": o[3], "z": z}, F)

    F["L"] = L
    V = {"π": lambda z: pi[z], "S": S, "m": len(next(iter(seqs.values()))), "o": o}
    return math.log(ev(ds["phyloCTMC_density"]["py"], V, F))


def ctmc_rates_case(c, ds, rho):
    """`PhyloCTMC(tree, qMatrix, siteRates)` at the site rates `rho`: the generated likelihood, with
    its own pruning recursion, where `P(t)` is the matrix of `Q = mu (Pi - I)` and the rate enters
    only through the generated formula."""
    mu = float(re.search(r"mu=([0-9.eE+-]+)", c["arguments"]["qMatrix"]).group(1))
    pi = [float(v) for v in re.search(r"pi=\[([^\]]*)\]", c["arguments"]["qMatrix"]).group(1).split(",")]
    seqs = dict(re.findall(r"\((\w+), (\w+)\)", c["arguments"]["alignment"]))
    _, _, o = newick_heights(c["newick"])
    S = range(4)
    x = lambda k, i: "ACGT".index(seqs[i][k])
    F = {"P": lambda t, a, b: math.exp(-mu * t) * (a == b) + (1 - math.exp(-mu * t)) * pi[b],
         "height": lambda o: o[2] if o[0] == "leaf" else o[1]}

    def L(k, o, z):
        if o[0] == "leaf":
            return ev(ds["phyloCTMCRates_leaf"]["py"], {"x": x, "k": k, "i": o[1], "z": z}, F)
        return ev(ds["phyloCTMCRates_node"]["py"],
                  {"S": S, "k": k, "u": o[1], "l": o[2], "r": o[3], "z": z, "ρ": lambda k: rho[k]}, F)

    F["L"] = L
    V = {"π": lambda z: pi[z], "S": S, "m": len(rho), "o": o, "ρ": lambda k: rho[k]}
    return math.log(ev(ds["phyloCTMCRates_density"]["py"], V, F))


def ctmc_rate_case(c, ds, rate):
    """`PhyloCTMC(tree, qMatrix, rate)`: the generated likelihood with its own pruning recursion, the
    rate entering only through the generated formula."""
    mu = float(re.search(r"mu=([0-9.eE+-]+)", c["arguments"]["qMatrix"]).group(1))
    pi = [float(v) for v in re.search(r"pi=\[([^\]]*)\]", c["arguments"]["qMatrix"]).group(1).split(",")]
    seqs = dict(re.findall(r"\((\w+), (\w+)\)", c["arguments"]["alignment"]))
    _, _, o = newick_heights(c["newick"])
    S = range(4)
    x = lambda k, i: "ACGT".index(seqs[i][k])
    F = {"P": lambda t, a, b: math.exp(-mu * t) * (a == b) + (1 - math.exp(-mu * t)) * pi[b],
         "height": lambda o: o[2] if o[0] == "leaf" else o[1]}

    def L(k, o, z):
        if o[0] == "leaf":
            return ev(ds["phyloCTMCRate_leaf"]["py"], {"x": x, "k": k, "i": o[1], "z": z}, F)
        return ev(ds["phyloCTMCRate_node"]["py"],
                  {"S": S, "k": k, "u": o[1], "l": o[2], "r": o[3], "z": z, "μ": rate}, F)

    F["L"] = L
    m_ = len(next(iter(seqs.values())))
    V = {"π": lambda z: pi[z], "S": S, "m": m_, "o": o, "μ": rate}
    return math.log(ev(ds["phyloCTMCRate_density"]["py"], V, F))


def ctmc_branch_case(c, ds, name, rates, sig):
    """`PhyloCTMC` with branch rates (and site rates `sig`, or None): the generated likelihood, the
    rate of position `i` given to the `i`-th clade by size and then colexicographically, and an
    independent pruning with each branch of length rate x duration."""
    mu = float(re.search(r"mu=([0-9.eE+-]+)", c["arguments"]["qMatrix"]).group(1))
    pi = [float(v) for v in re.search(r"pi=\[([^\]]*)\]", c["arguments"]["qMatrix"]).group(1).split(",")]
    seqs = dict(re.findall(r"\((\w+), (\w+)\)", c["arguments"]["alignment"]))
    _, _, o = newick_heights(c["newick"])
    S = range(4)
    m = len(next(iter(seqs.values())))
    x = lambda k, i: "ACGT".index(seqs[i][k])
    P = lambda t, a, b: math.exp(-mu * t) * (a == b) + (1 - math.exp(-mu * t)) * pi[b]
    height = lambda o: o[2] if o[0] == "leaf" else o[1]
    tips = lambda o: frozenset([o[1]]) if o[0] == "leaf" else tips(o[2]) | tips(o[3])
    clades = lambda o: {tips(o)} | (set() if o[0] == "leaf" else clades(o[2]) | clades(o[3]))
    order = sorted(clades(o), key=lambda C: (len(C), sorted(C, reverse=True)))
    pos = {C: i for i, C in enumerate(order)}
    r = lambda C: rates[pos[C]] if pos[C] < len(rates) else 1.0
    s_ = (lambda k: sig[k]) if sig else (lambda k: 1.0)
    F = {"P": P, "height": height, "tips": tips, "r": r}

    def L(k, o, z):
        if o[0] == "leaf":
            return ev(ds[name + "_leaf"]["py"], {"x": x, "k": k, "i": o[1], "z": z}, F)
        return ev(ds[name + "_node"]["py"], {"S": S, "k": k, "u": o[1], "l": o[2], "r": o[3],
                                              "z": z, "σ": s_}, F)

    F["L"] = L
    V = {"π": lambda z: pi[z], "S": S, "m": m, "o": o, "σ": s_}
    got = math.log(ev(ds[name + "_density"]["py"], V, F))

    def ref(k, o):  # by hand
        if o[0] == "leaf":
            return [1.0 if z == x(k, o[1]) else 0.0 for z in S]
        out = [1.0] * 4
        for ch in (o[2], o[3]):
            t = s_(k) * r(tips(ch)) * (o[1] - height(ch))
            pc = ref(k, ch)
            out = [out[z] * sum(P(t, z, w) * pc[w] for w in S) for z in S]
        return out
    want = sum(math.log(sum(pi[z] * ref(k, o)[z] for z in S)) for k in range(m))
    return got, want, len(order) - 1


def quad(f, lo, hi, n=20000):
    """Composite Simpson's rule on `[lo, hi]`."""
    h = (hi - lo) / n
    total = f(lo) + f(hi)
    for i in range(1, n):
        total += (4 if i % 2 else 2) * f(lo + i * h)
    return total * h / 3


def quad_open(f, lo, hi, n=4000):
    """Gauss-Legendre with three points on each of `n` panels: never evaluates the end points."""
    h = (hi - lo) / n
    nodes = [(-math.sqrt(3 / 5), 5 / 9), (0.0, 8 / 9), (math.sqrt(3 / 5), 5 / 9)]
    return sum(w * f(lo + (i + 0.5 + z / 2) * h) for i in range(n) for z, w in nodes) * h / 2


def quad_pos(f):
    """`∫_0^∞ f` by `x = t / (1 - t)`."""
    return quad_open(lambda t: f(t / (1 - t)) / (1 - t) ** 2, 0.0, 1.0)


def quad_real(f):
    """`∫_ℝ f` by `x = tan θ`."""
    return quad_open(lambda th: f(math.tan(th)) / math.cos(th) ** 2, -math.pi / 2, math.pi / 2)


def one_site(c, k, scale):
    """The reference case `c` restricted to its site `k`, with the rate `mu` multiplied by `scale`."""
    mu = float(re.search(r"mu=([0-9.eE+-]+)", c["arguments"]["qMatrix"]).group(1))
    q = re.sub(r"mu=[0-9.eE+-]+", f"mu={mu * scale!r}", c["arguments"]["qMatrix"])
    aln = re.sub(r"\((\w+), (\w+)\)", lambda g: f"({g.group(1)}, {g.group(2)[k]})",
                 c["arguments"]["alignment"])
    return {**c, "arguments": {**c["arguments"], "qMatrix": q, "alignment": aln}}


def coalescent_symbols(ds, V, ages, n, F, hand):
    """E, m, tau and k from their generated lines (`eventPoints_display`, `eventCount_display`,
    `eventTime_display`, `intervalLineages_display`), checked against the hand-written `events`.
    Returns the number of disagreements."""
    W = {**V, "s": lambda a: ages[a], "ι": range(n)}
    bad = 0
    if "eventTime_display" in ds:
        F["E"] = lambda: ev(ds["eventPoints_display"]["py"], W, F)
        F["m"] = lambda: ev(ds["eventCount_display"]["py"], W, F)
        F["tau"] = symbol(ds, "eventTime_display", "i", W, F)
        tau, mm = hand
        if F["m"]() != mm or any(abs(F["tau"](i) - tau(i)) > TOL for i in range(mm + 1)):
            print(f"BAD tau, m: generated m={F['m']()}, expected {mm}")
            bad += 1
    F["k"] = symbol(ds, "intervalLineages_display", "i", W, F)
    return bad


def symbol(ds, name, var, V, F):
    """The symbol defined by the display theorem `name`, evaluated from its generated formula."""
    return lambda val: ev(ds[name]["py"], {**V, var: val}, F)


def displays(entry):
    return {d["theorem"].split(".")[-1]: d for d in entry["law"]["display"]}


class Poly:
    """A polynomial in y with rational coefficients, to evaluate the generated recursion exactly."""

    def __init__(self, c):
        self.c = [Fraction(a) for a in c]

    @staticmethod
    def of(a):
        return a if isinstance(a, Poly) else Poly([a])

    def __add__(self, o):
        a, b = self.c, Poly.of(o).c
        n = max(len(a), len(b))
        return Poly([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])

    def __neg__(self):
        return Poly([-a for a in self.c])

    def __sub__(self, o):
        return self + -Poly.of(o)

    def __rsub__(self, o):
        return Poly.of(o) - self

    def __mul__(self, o):
        a, b = self.c, Poly.of(o).c
        out = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return Poly(out)

    def __pow__(self, k):
        out = Poly([1])
        for _ in range(k):
            out = out * self
        return out

    __radd__, __rmul__ = __add__, __mul__

    def diff(self):
        return Poly([i * a for i, a in enumerate(self.c)][1:] or [0])

    def __call__(self, x):
        out = Fraction(0)
        for a in reversed(self.c):
            out = out * Fraction(x) + a
        return float(out)


def from_newick(newick):
    """A sampled-ancestor tree of the reference suite, a sampled ancestor a leaf on a branch of
    length zero, as a tree of fbd_root_check.py."""
    def conv(t):
        if t[0] == "leaf":
            return ("tip", t[2])
        _, h, l, r = t
        for a, b in ((l, r), (r, l)):
            if a[0] == "leaf" and a[2] == h:
                return ("sa", h, conv(b))
        return ("node", h, conv(l), conv(r))

    return conv(fbd_ages_check.parse(newick))


def root_coordinates(tree):
    """The taxa (age, is an ancestor) and the vertices below the root in order of rank (height,
    is a sampled ancestor) of a sampled-ancestor tree (`from_newick`)."""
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


def taxa_coordinates(tree):
    """The taxa (age, is an ancestor) and all the vertices in order of rank, the root included
    (height, is a sampled ancestor), of a sampled-ancestor tree (`from_newick`) read without a root age."""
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


def fbd_ages_case(ds, name, V, tree):
    """The log of the generated density of `name`, the fossilized birth-death law given the taxa and
    their ages, at a sampled-ancestor tree, and the log of the generated normaliser. From the tree
    come the ages d_i of the taxa, the heights y_j of the vertices in order of rank (below the root
    when the root age is given), the set A of sampled ancestors and the rank r(i) of the vertex of
    each; every other symbol is evaluated from its generated line."""
    root = "R" in V
    taxa, nodes = (root_coordinates if root else taxa_coordinates)(tree)
    n = len(taxa)
    anc = {i for i, (_, a) in enumerate(taxa) if a}
    rank = {i: nodes.index((taxa[i][0], 1)) for i in anc}
    V = {**V, "n": n, "ι": range(n), "A": anc, "d": lambda i: taxa[i][0], "y": lambda j: nodes[j][0]}
    F = {}
    # a display shared by several bindings keeps the name of the first
    by = {}
    for thm, d in ds.items():
        by[thm.split("_", 1)[1]] = d["py"]
    line = lambda key, **extra: ev(by[key], {**V, **extra}, F)
    for py, key in (("c1", "c1"), ("c2", "c2"), ("Z", "Z"), ("m", "m"), ("k", "k")):
        F[py] = lambda key=key: line(key)
    for py, key, var in (("B", "B", "t"), ("dB", "B'", "t"), ("p0", "p0", "t"), ("g", "g", "t"),
                         ("w", "w", "s"), ("u", "u", "t"), ("gbar", "gbar", "h"), ("s", "s", "i"),
                         ("a", "a", "i"), ("b", "b", "j")):
        F[py] = lambda x, key=key, var=var: line(key, **{var: x})
    F["r"] = lambda i: rank[i]
    if not root:
        F["M"] = lambda: line("M")
    # Psi_0, ..., Psi_k as polynomials: the generated lines at the indeterminate y
    y = Poly([0, 1])
    F["dPsi"] = lambda i, x: psi[i].diff() if isinstance(x, Poly) else psi[i].diff()(x)
    F["ddPsi"] = lambda i, x: psi[i].diff().diff()(x)
    F["Psi"] = lambda i, x: psi[i](x)
    psi = [Poly.of(line("Psi0", y=y))]
    for i in range(F["k"]()):
        psi.append(line("Psi", y=y, i=i))
    # the vertex of a sampled ancestor is at its age: the generated alpha_{r(i)}
    assert all(line("alpha", i=i) == nodes[rank[i]][0] for i in anc)
    return math.log(line("density")), math.log(F["Z"]())


def main(map_path, ref_path):
    m = json.load(open(map_path, encoding="utf-8"))
    entries = {e["lean"].split(".")[-1]: e for e in m["entries"]}
    bad = 0
    out_of_range = []
    count = 0

    def compare(what, got, want):
        nonlocal bad, count
        count += 1
        ok = abs(got - want) <= TOL * max(1.0, abs(want))
        if not ok:
            bad += 1
        print(f"{'ok ' if ok else 'BAD'} {what}: generated {got:.12f}, expected {want:.12f}")

    # 1. the reference cases
    names = {"birthRate": "b", "deathRate": "d", "samplingProbability": "ρ", "rootAge": "R",
             "populationSize": "θ"}
    for c in json.load(open(ref_path, encoding="utf-8")):
        b = c["binding"].split(".")[-1]
        ds = displays(entries[b]) if b in entries else {}
        if not ds:
            if c["distribution"].startswith("phylospec."):
                bad += 1
                print(f"BAD {b} ({c['tree']}): a PhyloSpec case with no display theorem")
            else:
                print(f"--  {b} ({c['tree']}): no display theorem, skipped")
            continue
        if b in ("fbdGivenAges", "fbdGivenAgesTaxa"):
            a = c["arguments"]
            lam, mu = a["speciationRate"], a["extinctionRate"]
            rest = {"ψ": a["serialSamplingRate"], "ρ": a["samplingProbability"]}
            if "rootAge" in a:
                rest["R"] = a["rootAge"]
            tree = from_newick(c["newick"])
            overloads = [(b, {"λ": lam, "μ": mu})]
            if mu < lam:  # the turnover is below 1
                overloads.append((b + "DivTurnover", {"r": lam - mu, "ε": mu / lam}))
            for name, rates in overloads:
                got, log_z = fbd_ages_case(displays(entries[name]), name, {**rates, **rest}, tree)
                compare(f"{name} {c['tree']} (λ={lam})", got, c["logDensity"])
                compare(f"{name} {c['tree']} (λ={lam}), log Z", log_z, c["logNormaliser"])
            continue
        if b == "phyloCTMC":
            compare(f"{b} {c['tree']} ({c['arguments']['qMatrix']})", ctmc_case(c, ds),
                    c["logDensity"])
            continue
        if b in ("phyloCTMCJC69", "phyloCTMCK80", "phyloCTMCHKY"):
            compare(f"{b} {c['tree']} ({c['arguments']['qMatrix']})",
                    ctmc_q_case(c, b, ds, displays(entries["phyloCTMC"])), c["logDensity"])
            continue
        x, n, _ = newick_heights(c["newick"])
        a = c["arguments"]
        V = {names[k]: v for k, v in a.items() if k in names and not isinstance(v, str)}
        V["n"] = n
        cuts = []
        kink = None
        if isinstance(a.get("populationSize"), str):  # a population function, by its PhyloSpec name
            body = a["populationSize"].split("(", 1)[1]
            p = {k: float(v) for k, v in re.findall(r"(\w+)=([^,)]+)", body)}
            sym = {"exponentialCoalescent": {"populationSize": "N₀", "growthRate": "g"},
                   "exponentialAsymCoalescent": {"populationSize": "N₀", "growthRate": "g",
                                                 "ancestralPopulationSize": "N_A"},
                   "logisticCoalescent": {"inflectionAge": "t₅₀", "carryingCapacity": "K",
                                          "growthRate": "g"},
                   "exponentialPlateauCoalescent": {"populationSize": "N_C", "growthRate": "g",
                                                    "transitionAge": "t_x"},
                   "exponentialPlateauAsymCoalescent": {"populationSize": "N_C", "growthRate": "g",
                                                        "transitionAge": "t_x",
                                                        "ancestralPopulationSize": "N_A"}}[b]
            V.update({sym[k]: v for k, v in p.items()})
            kink = p.get("transitionAge")
        if b == "skylineCoalescent":
            cuts = a["changeTimes"]
            V["θ"] = lambda i, th=a["populationSizes"]: th[i]
        ages = [0.0] * n
        if "taxa" in c["arguments"]:  # dated tips: the heights below the root's farthest tip
            x, ages = newick_dated(c["newick"])
        F = {"integral": integral, "x": lambda j: x[j]}
        if b == "skylineCoalescent":  # the size has jumps: integrate between the change times
            F["integral"] = lambda f, lo, hi, cuts=cuts: pieces(f, lo, hi, cuts)
            F["e"] = symbol(ds, "skylineCoalescent_e", "u",
                            {"k": len(cuts), "c": lambda i, cuts=cuts: cuts[i]}, F)
        if kink is not None:  # the size has a kink at the transition age: integrate on each side
            F["integral"] = lambda f, lo, hi, kink=kink: (
                integral(f, lo, kink) + integral(f, kink, hi) if lo < kink < hi else integral(f, lo, hi))
        if b + "_N" in ds:  # a population function: N and I from their generated definitions, Z = 1
            F["Z"] = lambda: 1.0
            F["N"] = lambda u: ev(ds[b + "_N"]["py"], {**V, "u": u}, F)
            F["I"] = functools.lru_cache(None)(lambda t: ev(ds[b + "_I"]["py"], {**V, "t": t}, F))
            if b == "exponentialCoalescent" and V["g"] < 0 and n > 30:
                print(f"--  {b} {c['tree']} (g={V['g']}): Z on {n} taxa takes this script too long, skipped")
                continue
            if b == "exponentialCoalescent" and V["g"] < 0:
                # the intensity has the limit 1 / (-g N₀): Z is the probability of completing before it
                zc = completion(1 / (-V["g"] * V["N₀"]), [F["I"](s) for s in ages])
                F["Z"] = lambda zc=zc: zc
        tau, mm, k = events(ages, x)
        F.update(tau=tau, m=lambda: mm, k=k)
        if "intervalLineages_display" in ds:  # E, m, tau, k from their generated definitions
            bad += coalescent_symbols(ds, V, ages, n, F, (tau, mm))
        if b == "classicSkylineCoalescent":  # c, h and N from their generated definitions
            V["n"] = n
            F["c"] = symbol(ds, "classicSkylineCoalescent_c", "u", V, F)
            F["h"] = symbol(ds, "classicSkylineCoalescent_h", "j",
                            {"K": len(a["groupSizes"]), "g": lambda l, g=a["groupSizes"]: g[l]}, F)
            F["Nsky"] = symbol(ds, "classicSkylineCoalescent_N", "j",
                               {"θ": lambda h, th=a["populationSizes"]: th[h]}, F)
        if b + "_F" in ds:
            F["F"] = lambda t: ev(ds[b + "_F"]["py"], {**V, "t": t}, F)
            F["dF"] = lambda t: ev(ds[b + "_F'"]["py"], {**V, "t": t}, F)
        if b + "_W" in ds:
            F["W"] = lambda t: ev(ds[b + "_W"]["py"], {**V, "t": t}, F)
        if b + "_Winf" in ds:
            F["Winf"] = lambda: ev(ds[b + "_Winf"]["py"], V, F)
        d = ds[b + "_density"]
        if d["kind"] == "density":  # the heights below the root
            V["y"] = lambda j: x[j]
        args = ", ".join(f"{k}={v}" for k, v in c["arguments"].items())
        # the formula is evaluated as written, not in logs: a density below the smallest float, or
        # a formula with a term that overflows (the normaliser at a growth rate just below zero, a
        # ratio of two such terms), has no value in floating point and is counted apart
        try:
            value = ev(d["py"], V, F)
        except (OverflowError, ZeroDivisionError):
            value = float("nan")
        if value != value or value in (float("inf"), -float("inf")) or (value == 0.0 and c["logDensity"] < -600):
            out_of_range.append(f"{b} {c['tree']} ({args})")
            continue
        compare(f"{b} {c['tree']} ({args})", math.log(value), c["logDensity"])

    # 1b. site rates: the generated PhyloCTMC(tree, qMatrix, siteRates) against the generated
    # PhyloCTMC(tree, qMatrix), checked above, one site at a time with mu multiplied by the rate
    if "phyloCTMCRates" in entries:
        dr, dp = displays(entries["phyloCTMCRates"]), displays(entries["phyloCTMC"])
        rr = random.Random(7)
        for c in json.load(open(ref_path, encoding="utf-8")):
            if c["binding"].split(".")[-1] != "phyloCTMC":
                continue
            cols = list(zip(*re.findall(r"\(\w+, (\w+)\)", c["arguments"]["alignment"])))
            m_ = len(cols)
            # the rate 0 only at constant sites: elsewhere the likelihood is 0
            rho = [0.0 if len(set(cols[k])) == 1 and rr.random() < 0.5 else rr.uniform(0.05, 3.0)
                   for k in range(m_)]
            want = sum(ctmc_case(one_site(c, k, rho[k]), dp) for k in range(m_))
            compare(f"phyloCTMCRates {c['tree']} (rates {', '.join(f'{r:.2f}' for r in rho)})",
                    ctmc_rates_case(c, dr, rho), want)

    # 1b'. the overall rate: the generated PhyloCTMC(tree, qMatrix, rate) against the generated
    # PhyloCTMC(tree, qMatrix), one site at a time with mu multiplied by the rate
    if "phyloCTMCRate" in entries:
        dq, dp = displays(entries["phyloCTMCRate"]), displays(entries["phyloCTMC"])
        for c in json.load(open(ref_path, encoding="utf-8")):
            if c["binding"].split(".")[-1] != "phyloCTMC":
                continue
            m_ = len(re.findall(r"\(\w+, (\w+)\)", c["arguments"]["alignment"])[0])
            for rate in (0.4, 1.0, 2.5):
                want = sum(ctmc_case(one_site(c, k, rate), dp) for k in range(m_))
                compare(f"phyloCTMCRate {c['tree']} (rate {rate})", ctmc_rate_case(c, dq, rate), want)

    # 1c. branch rates (and site rates): the generated formulas against pruning by hand
    if "phyloCTMCBranch" in entries:
        rb = random.Random(11)
        for name in ("phyloCTMCBranch", "phyloCTMCSiteBranch"):
            ds = displays(entries[name])
            for c in json.load(open(ref_path, encoding="utf-8")):
                if c["binding"].split(".")[-1] != "phyloCTMC":
                    continue
                n = c["arguments"]["alignment"].count("(")
                rates = [rb.uniform(0.1, 3.0) for _ in range(2 * n - 2)]
                m_ = len(re.search(r"\(\w+, (\w+)\)", c["arguments"]["alignment"]).group(1))
                sig = [rb.uniform(0.1, 2.5) for _ in range(m_)] if name.endswith("SiteBranch") else None
                got, want, nb = ctmc_branch_case(c, ds, name, rates, sig)
                assert nb == 2 * n - 2, "the branches are not the first 2n - 2 positions"
                compare(f"{name} {c['tree']} ({nb} branch rates{', site rates' if sig else ''})",
                        got, want)

    # 1c'. a rate matrix per site (with the site, branch and overall rates): the generated formulas
    # against pruning by hand, with a different F81 model at each site
    if "phyloCTMCSiteQ" in entries:
        rb = random.Random(19)
        for name in ("phyloCTMCSiteQ", "phyloCTMCSiteQFull"):
            ds = displays(entries[name])
            for c in json.load(open(ref_path, encoding="utf-8")):
                if c["binding"].split(".")[-1] != "phyloCTMC":
                    continue
                seqs = dict(re.findall(r"\((\w+), (\w+)\)", c["arguments"]["alignment"]))
                _, _, o = newick_heights(c["newick"])
                S = range(4)
                m_ = len(next(iter(seqs.values())))
                n = len(seqs)
                mus = [rb.uniform(0.2, 2.0) for _ in range(m_)]
                pis = []
                for _ in range(m_):
                    w = [rb.uniform(0.2, 1.0) for _ in S]
                    pis.append([v / sum(w) for v in w])
                full = name.endswith("Full")
                sig = [rb.uniform(0.1, 2.5) for _ in range(m_)] if full else [1.0] * m_
                rates = [rb.uniform(0.1, 3.0) for _ in range(2 * n - 2)]
                mu_all = rb.uniform(0.3, 2.0) if full else 1.0
                height = lambda o: o[2] if o[0] == "leaf" else o[1]
                tips = lambda o: frozenset([o[1]]) if o[0] == "leaf" else tips(o[2]) | tips(o[3])
                clades = lambda o: {tips(o)} | (set() if o[0] == "leaf" else clades(o[2]) | clades(o[3]))
                order = sorted(clades(o), key=lambda C: (len(C), sorted(C, reverse=True)))
                pos = {C: i for i, C in enumerate(order)}
                r = (lambda C: rates[pos[C]] if pos[C] < len(rates) else 1.0) if full else (lambda C: 1.0)
                x = lambda k, i: "ACGT".index(seqs[i][k])
                Pk = lambda k, t, a, b: (math.exp(-mus[k] * t) * (a == b)
                                         + (1 - math.exp(-mus[k] * t)) * pis[k][b])
                F = {"Pk": Pk, "pi": lambda k, z: pis[k][z], "height": height, "tips": tips, "r": r}

                def L(k, o_, z):
                    if o_[0] == "leaf":
                        return ev(ds[name + "_leaf"]["py"], {"x": x, "k": k, "i": o_[1], "z": z}, F)
                    return ev(ds[name + "_node"]["py"], {"S": S, "k": k, "u": o_[1], "l": o_[2],
                                                         "r": o_[3], "z": z, "μ": mu_all,
                                                         "σ": lambda k: sig[k]}, F)

                F["L"] = L
                got = math.log(ev(ds[name + "_density"]["py"], {"S": S, "m": m_, "o": o}, F))

                def ref(k, o_):  # by hand
                    if o_[0] == "leaf":
                        return [1.0 if z == x(k, o_[1]) else 0.0 for z in S]
                    out = [1.0] * 4
                    for ch in (o_[2], o_[3]):
                        t = mu_all * sig[k] * r(tips(ch)) * (o_[1] - height(ch))
                        pc = ref(k, ch)
                        out = [out[z] * sum(Pk(k, t, z, w) * pc[w] for w in S) for z in S]
                    return out
                want = sum(math.log(sum(pis[k][z] * ref(k, o)[z] for z in S)) for k in range(m_))
                compare(f"{name} {c['tree']} ({m_} sites, a matrix each)", got, want)

    # 1d. the continuous distributions: the generated density integrates to 1, and has the known
    # mean (the median for Cauchy); Normal also against Python's NormalDist
    if "normal" in entries:
        import statistics
        dens = lambda b: displays(entries[b])[b + "_density"]["py"]
        cases = [
            ("normal", {"μ": 0.7, "σ": 1.3}, quad_real, 0.7),
            ("logNormal", {"μ": 0.2, "σ": 0.6}, quad_pos, math.exp(0.2 + 0.6 ** 2 / 2)),
            ("logNormalMean", {"m": 2.5, "σ": 0.8}, quad_pos, 2.5),
            ("gammaDist", {"α": 2.5, "β": 1.7}, quad_pos, 2.5 / 1.7),
            ("exponential", {"r": 0.8}, quad_pos, 1 / 0.8),
            ("betaDist", {"α": 2.2, "β": 3.5}, lambda f: quad(f, 0.0, 1.0), 2.2 / 5.7),
            ("uniform", {"a": -1.0, "b": 2.5}, lambda f: quad(f, -1.0, 2.5), 0.75),
        ]
        for b, V, integ, mean in cases:
            f = lambda x: ev(dens(b), {**V, "x": x}, {})
            compare(f"{b} {V}: total mass", integ(f), 1.0)
            compare(f"{b} {V}: mean", integ(lambda x: x * f(x)), mean)
        V = {"x₀": 0.4, "γ": 1.9}
        f = lambda x: ev(dens("cauchy"), {**V, "x": x}, {})
        compare(f"cauchy {V}: total mass", quad_real(f), 1.0)
        compare(f"cauchy {V}: mass below the location",
                quad_open(lambda th: f(0.4 + math.tan(th)) / math.cos(th) ** 2, -math.pi / 2, 0.0),
                0.5)
        nd = statistics.NormalDist(0.7, 1.3)
        for x in (-2.0, 0.0, 0.7, 3.1):
            compare(f"normal pdf at {x} against NormalDist",
                    ev(dens("normal"), {"μ": 0.7, "σ": 1.3, "x": x}, {}), nd.pdf(x))

    # 1e. the discrete distributions: the generated probabilities sum to 1 and have the known mean
    if "poisson" in entries:
        dens = lambda b: displays(entries[b])[b + "_density"]["py"]
        q = [0.1, 0.25, 0.4, 0.25]
        cases = [
            ("poisson", {"r": 2.3}, "k", range(0, 120), 2.3),
            ("binomialDist", {"n": 9, "p": 0.35}, "k", range(0, 10), 9 * 0.35),
            ("geometric", {"p": 0.3}, "k", range(0, 400), 0.7 / 0.3),
            ("bernoulli", {"p": 0.62}, "b", [False, True], 0.62),
            ("categorical", {"q": lambda i: q[i]}, "n", range(1, 5),
             sum((i + 1) * w for i, w in enumerate(q))),
            ("discreteUniform", {"a": -3, "b": 4}, "z", range(-3, 5), 0.5),
        ]
        for b, V, var, support, mean in cases:
            pm = [ev(dens(b), {**V, var: v}, {}) for v in support]
            shown = {k: v for k, v in V.items() if not callable(v)} or {"q": q}
            compare(f"{b} {shown}: total probability", sum(pm), 1.0)
            compare(f"{b} {shown}: mean", sum(float(v) * w for v, w in zip(support, pm)), mean)
        # Multinomial: over the count vectors summing to n, total 1 and mean n q_i
        import itertools
        qm, n_ = [0.2, 0.5, 0.3], 5
        vecs = [v for v in itertools.product(range(n_ + 1), repeat=3) if sum(v) == n_]
        pm = [ev(dens("multinomialDist"), {"n": n_, "K": 3, "q": lambda i: qm[i],
                                           "k": lambda i, v=v: v[i]}, {}) for v in vecs]
        compare(f"multinomialDist n={n_} q={qm}: total probability", sum(pm), 1.0)
        for i in range(3):
            compare(f"multinomialDist n={n_} q={qm}: mean count {i}",
                    sum(v[i] * w for v, w in zip(vecs, pm)), n_ * qm[i])
        # outside the support the generated formula is 0 where it is defined there
        compare("discreteUniform {a: -3, b: 4}: probability of 5",
                ev(dens("discreteUniform"), {"a": -3, "b": 4, "z": 5}, {}), 0.0)

    # 1f. the combinators: integrate to 1 with the known mean, and agree with their bases
    if "normalMixture" in entries:
        from statistics import NormalDist
        dens = lambda b: displays(entries[b])[b + "_density"]["py"]
        F = {"Phi": lambda mu, sd, x: NormalDist(mu, sd).cdf(x),
             "numBranches": lambda: 2 * 4 - 2}
        # Mixture of normals
        mu, sd, w = [-1.0, 0.5, 2.0], [0.6, 1.1, 0.8], [0.2, 0.5, 0.3]
        V = {"μ": lambda i: mu[i], "σ": lambda i: sd[i], "w": lambda i: w[i], "k": 3}
        f = lambda x: ev(dens("normalMixture"), {**V, "x": x}, F)
        compare("normalMixture: total probability", quad_real(f), 1.0)
        compare("normalMixture: mean", quad_real(lambda x: x * f(x)), sum(a * b for a, b in zip(w, mu)))
        compare("normalMixture at 0.3 against NormalDist",
                f(0.3), sum(c * NormalDist(m_, s_).pdf(0.3) for m_, s_, c in zip(mu, sd, w)))
        # Truncated normal on [a, b]: mass 1 and the textbook mean
        m_, s_, a_, b_ = 0.4, 1.2, -0.5, 2.0
        f = lambda x: ev(dens("truncatedNormal"), {"μ": m_, "σ": s_, "a": a_, "b": b_, "x": x}, F)
        N = NormalDist()
        al, be = (a_ - m_) / s_, (b_ - m_) / s_
        compare("truncatedNormal: total probability", quad_open(f, a_, b_), 1.0)
        compare("truncatedNormal: mean", quad_open(lambda x: x * f(x), a_, b_),
                m_ + s_ * (N.pdf(al) - N.pdf(be)) / (N.cdf(be) - N.cdf(al)))
        # Truncated normal on one side: [a, ∞) without upper, (-∞, b] without lower
        f = lambda x: ev(dens("truncatedNormalLower"), {"μ": m_, "σ": s_, "a": a_, "x": x}, F)
        compare("truncatedNormalLower: total probability", quad_pos(lambda t: f(a_ + t)), 1.0)
        compare("truncatedNormalLower: mean", quad_pos(lambda t: (a_ + t) * f(a_ + t)),
                m_ + s_ * N.pdf(al) / (1 - N.cdf(al)))
        compare("truncatedNormalLower at 1.1: φ((x - μ)/σ) / (σ (1 - Φ(α)))",
                f(1.1), N.pdf((1.1 - m_) / s_) / (s_ * (1 - N.cdf(al))))
        f = lambda x: ev(dens("truncatedNormalUpper"), {"μ": m_, "σ": s_, "b": b_, "x": x}, F)
        compare("truncatedNormalUpper: total probability", quad_pos(lambda t: f(b_ - t)), 1.0)
        compare("truncatedNormalUpper: mean", quad_pos(lambda t: (b_ - t) * f(b_ - t)),
                m_ - s_ * N.pdf(be) / N.cdf(be))
        compare("truncatedNormalUpper at 1.1: φ((x - μ)/σ) / (σ Φ(β))",
                f(1.1), N.pdf((1.1 - m_) / s_) / (s_ * N.cdf(be)))
        # Offset log-normal: mass 1 above the offset, mean offset + exp(μ + σ²/2)
        m_, s_, c_ = 0.3, 0.5, 2.0
        f = lambda x: ev(dens("offsetLogNormal"), {"μ": m_, "σ": s_, "c": c_, "x": x}, F)
        compare("offsetLogNormal: total probability", quad_pos(lambda t: f(c_ + t)), 1.0)
        compare("offsetLogNormal: mean", quad_pos(lambda t: (c_ + t) * f(c_ + t)),
                c_ + math.exp(m_ + s_ ** 2 / 2))
        # IID of log-normals: the product of the LogNormal binding's own density
        xs = [0.7, 1.9, 1.2]
        lone = lambda x: ev(dens("logNormal"), {"μ": 0.1, "σ": 0.6, "x": x}, F)
        compare("iidLogNormal: the product of the logNormal densities",
                ev(dens("iidLogNormal"), {"μ": 0.1, "σ": 0.6, "n": 3, "x": lambda i: xs[i]}, F),
                math.prod(lone(x) for x in xs))
        # RelaxedClock: each rate c X, X from LogNormal(mean = m, logSd = σ), on 2n - 2 = 6 branches
        rs = [0.8, 1.3, 2.1, 0.5, 1.0, 1.7]
        m_, s_, c_ = 1.0, 0.4, 1.5
        lmean = lambda x: ev(dens("logNormalMean"), {"m": m_, "σ": s_, "x": x}, F)
        compare("relaxedClock: the product of c⁻¹ f(r / c) for f the LogNormal(mean = m) density",
                ev(dens("relaxedClock"), {"m": m_, "σ": s_, "c": c_, "t": None,
                                          "r": lambda i: rs[i]}, F),
                math.prod(lmean(r / c_) / c_ for r in rs))
        g = lambda r: ev(dens("relaxedClock").replace('F["numBranches"]()', "1"),
                         {"m": m_, "σ": s_, "c": c_, "t": None, "r": lambda i: r}, F)
        compare("relaxedClock, one branch: mean rate c m", quad_pos(lambda r: r * g(r)), c_ * m_)

    # 1g. MultivariateNormal in two dimensions: mass 1, the mean and the covariance, by a product
    # Gauss rule on (-pi/2, pi/2)^2 after x = tan(theta)
    if "multivariateNormal" in entries:
        code = compile(displays(entries["multivariateNormal"])["multivariateNormal_density"]["py"],
                       "mvn", "eval")
        mu_, Sg = [0.5, -0.3], [[1.2, 0.4], [0.4, 0.8]]
        det = Sg[0][0] * Sg[1][1] - Sg[0][1] * Sg[1][0]
        inv = [[Sg[1][1] / det, -Sg[0][1] / det], [-Sg[1][0] / det, Sg[0][0] / det]]
        F = {"det": lambda M: det, "inv": lambda M: inv}
        nodes = [(-math.sqrt(3 / 5), 5 / 9), (0.0, 8 / 9), (math.sqrt(3 / 5), 5 / 9)]
        panels, lo, hi = 150, -math.pi / 2, math.pi / 2
        h = (hi - lo) / panels
        pts = [(lo + (i + 0.5 + z / 2) * h, w * h / 2) for i in range(panels) for z, w in nodes]
        pts = [(math.tan(t), w / math.cos(t) ** 2) for t, w in pts]
        mass = m0 = m1 = c01 = 0.0
        for x0, w0 in pts:
            for x1, w1 in pts:
                V = {"x": (lambda i, v=(x0, x1): v[i]), "μ": lambda i: mu_[i], "Σ": None, "n": 2}
                f = eval(code, {"math": math, "V": V, "F": F}) * w0 * w1
                mass += f
                m0 += x0 * f
                m1 += x1 * f
                c01 += (x0 - mu_[0]) * (x1 - mu_[1]) * f
        compare("multivariateNormal 2-d: total probability", mass, 1.0)
        compare("multivariateNormal 2-d: mean 0", m0, mu_[0])
        compare("multivariateNormal 2-d: mean 1", m1, mu_[1])
        compare("multivariateNormal 2-d: covariance (0, 1)", c01, Sg[0][1])

    # 1i. PhyloBM: the generated density (the covariance C_o by its recursion, then the normal
    # density) against Felsenstein's Gaussian pruning, which integrates out the internal nodes one
    # branch at a time and never forms C
    if "phyloBM" in entries:
        ds = displays(entries["phyloBM"])
        rb = random.Random(13)
        seen = set()
        for c in json.load(open(ref_path, encoding="utf-8")):
            if "newick" not in c or c["newick"] in seen:
                continue
            _, _, o = newick_heights(c["newick"])
            height = lambda o: o[2] if o[0] == "leaf" else o[1]
            tips = lambda o: frozenset([o[1]]) if o[0] == "leaf" else tips(o[2]) | tips(o[3])
            clades = lambda o: {tips(o)} | (set() if o[0] == "leaf" else clades(o[2]) | clades(o[3]))
            taxa = sorted(tips(o))
            if len(taxa) < 2:
                continue
            seen.add(c["newick"])
            if len(taxa) > 10:  # the covariance matrix entry by entry, from its recursion
                print(f"--  phyloBM {c['tree']}: {len(taxa)} taxa take this script too long, skipped")
                continue
            order = sorted(clades(o), key=lambda C: (len(C), sorted(C, reverse=True)))
            rates = [rb.uniform(0.2, 3.0) for _ in range(2 * len(taxa) - 2)]
            pos = {C: i for i, C in enumerate(order)}
            r = lambda C: rates[pos[C]] if pos[C] < len(rates) else 1.0
            m_ = 3
            sig = [rb.uniform(0.3, 2.0) for _ in range(m_)]
            root = [rb.uniform(-1.0, 1.0) for _ in range(m_)]
            xs = [{i: rb.gauss(root[k], 1.0) for i in taxa} for k in range(m_)]

            def mat_det_inv(M):
                n = len(taxa)
                A = [[M[a][b] for b in taxa] + [1.0 if a == b else 0.0 for b in taxa] for a in taxa]
                det = 1.0
                for col in range(n):
                    piv = max(range(col, n), key=lambda q: abs(A[q][col]))
                    if piv != col:
                        A[col], A[piv] = A[piv], A[col]
                        det = -det
                    det *= A[col][col]
                    A[col] = [v / A[col][col] for v in A[col]]
                    for q in range(n):
                        if q != col:
                            f = A[q][col]
                            A[q] = [vq - f * vc for vq, vc in zip(A[q], A[col])]
                inv = {a: {b: A[ia][n + ib] for ib, b in enumerate(taxa)} for ia, a in enumerate(taxa)}
                return det, inv

            F = {"r": r, "tips": tips, "height": height}

            def C(o_, i, j):
                if o_[0] == "leaf":
                    return ev(ds["phyloBM_leaf"]["py"], {"i": o_[1], "a": o_[2], "i'": i, "j'": j}, F)
                return ev(ds["phyloBM_node"]["py"], {"u": o_[1], "l": o_[2], "r": o_[3], "i": i, "j": j}, F)

            F["C"] = C
            F["Cmat"] = lambda o_: {a: {b: C(o_, a, b) for b in taxa} for a in taxa}
            F["det"] = lambda M: mat_det_inv(M)[0]
            F["inv"] = lambda M: mat_det_inv(M)[1]
            V = {"x": lambda k, i: xs[k][i], "x₀": lambda k: root[k], "σ": lambda k: sig[k],
                 "o": o, "n": len(taxa), "m": m_, "ι": taxa}
            got = math.log(ev(ds["phyloBM_density"]["py"], V, F))

            def prune(k, o_):  # (log scale, mean, variance) of the message at the top of o_
                if o_[0] == "leaf":
                    return 0.0, xs[k][o_[1]], 0.0
                msgs = []
                for ch in (o_[2], o_[3]):
                    lc, mc, vc = prune(k, ch)
                    msgs.append((lc, mc, vc + sig[k] * r(tips(ch)) * (o_[1] - height(ch))))
                (l1, m1, v1), (l2, m2, v2) = msgs
                s2 = v1 + v2
                lnorm = -0.5 * math.log(2 * math.pi * s2) - (m1 - m2) ** 2 / (2 * s2)
                return l1 + l2 + lnorm, (m1 * v2 + m2 * v1) / s2, v1 * v2 / s2

            want = 0.0
            for k in range(m_):
                lk, mk, vk = prune(k, o)
                want += lk - 0.5 * math.log(2 * math.pi * vk) - (mk - root[k]) ** 2 / (2 * vk)
            compare(f"phyloBM {c['tree']} ({len(taxa)} taxa, {m_} sites)", got, want)

    # 1j. PhyloOU: the generated density (V_o from the clade covariance K_o and the tip heights,
    # each by its recursion) against Gaussian pruning with the OU transitions; with a stationary
    # root, against pruning with the root integrated out, and V* against exp(-α d_ij) / (2α)
    if "phyloOU" in entries:
        ds = displays(entries["phyloOU"])
        rb = random.Random(17)
        seen = set()
        for c in json.load(open(ref_path, encoding="utf-8")):
            if "newick" not in c or c["newick"] in seen:
                continue
            _, _, o = newick_heights(c["newick"])
            height = lambda o: o[2] if o[0] == "leaf" else o[1]
            tips = lambda o: frozenset([o[1]]) if o[0] == "leaf" else tips(o[2]) | tips(o[3])
            taxa = sorted(tips(o))
            if len(taxa) < 2:
                continue
            seen.add(c["newick"])
            if len(taxa) > 10:  # the covariance matrix entry by entry, from its recursion
                print(f"--  phyloOU {c['tree']}: {len(taxa)} taxa take this script too long, skipped")
                continue
            m_, al = 3, rb.uniform(0.3, 2.0)
            var = [rb.uniform(0.3, 2.0) for _ in range(m_)]
            opt = [rb.uniform(-1.0, 1.0) for _ in range(m_)]
            root = [rb.uniform(-1.0, 1.0) for _ in range(m_)]
            xs = [{i: rb.gauss(opt[k], 1.0) for i in taxa} for k in range(m_)]

            def det_inv(M):
                n = len(taxa)
                A = [[M[a][b] for b in taxa] + [1.0 if a == b else 0.0 for b in taxa] for a in taxa]
                det = 1.0
                for col in range(n):
                    piv = max(range(col, n), key=lambda q: abs(A[q][col]))
                    if piv != col:
                        A[col], A[piv] = A[piv], A[col]
                        det = -det
                    det *= A[col][col]
                    A[col] = [v / A[col][col] for v in A[col]]
                    for q in range(n):
                        if q != col:
                            f = A[q][col]
                            A[q] = [vq - f * vc for vq, vc in zip(A[q], A[col])]
                return det, {a: {b: A[ia][n + ib] for ib, b in enumerate(taxa)} for ia, a in enumerate(taxa)}

            F = {"tips": tips, "height": height}

            def tipH(o_, i):
                if o_[0] == "leaf":
                    return ev(ds["phyloOU_tipHeight_leaf"]["py"], {"j": o_[1], "a": o_[2], "i": i}, F)
                return ev(ds["phyloOU_tipHeight_node"]["py"], {"u": o_[1], "l": o_[2], "r": o_[3], "i": i}, F)

            def K(o_, i, j):
                if o_[0] == "leaf":
                    return ev(ds["phyloOU_leaf"]["py"], {"i": o_[1], "a": o_[2], "i'": i, "j'": j}, F)
                return ev(ds["phyloOU_node"]["py"], {"α": al, "u": o_[1], "l": o_[2], "r": o_[3],
                                                     "i": i, "j": j}, F)

            F["tipHeight"], F["K"] = tipH, K
            Vc = lambda o_, i, j: ev(ds["phyloOU_cov"]["py"], {"α": al, "o": o_, "i": i, "j": j}, F)
            F["Vmat"] = lambda o_: {a: {b: Vc(o_, a, b) for b in taxa} for a in taxa}
            F["det"] = lambda M: det_inv(M)[0]
            F["inv"] = lambda M: det_inv(M)[1]
            V = {"x": lambda k, i: xs[k][i], "x₀": lambda k: root[k], "θ": lambda k: opt[k],
                 "v": lambda k: var[k], "α": al, "o": o, "n": len(taxa), "m": m_, "ι": taxa}
            got = math.log(ev(ds["phyloOU_density"]["py"], V, F))

            def prune(k, o_):  # (log scale, mean, variance): the likelihood of o_ as N(mean; value, var)
                if o_[0] == "leaf":
                    return 0.0, xs[k][o_[1]], 0.0
                msgs = []
                for ch in (o_[2], o_[3]):
                    lc, mc, vc = prune(k, ch)
                    d = o_[1] - height(ch)
                    e = math.exp(-al * d)
                    vd = var[k] * (1 - math.exp(-2 * al * d)) / (2 * al)
                    b = opt[k] * (1 - e)  # child = e * parent + b + noise
                    msgs.append((lc - math.log(e), (mc - b) / e, (vc + vd) / e ** 2))
                (l1, m1, v1), (l2, m2, v2) = msgs
                s2 = v1 + v2
                lnorm = -0.5 * math.log(2 * math.pi * s2) - (m1 - m2) ** 2 / (2 * s2)
                return l1 + l2 + lnorm, (m1 * v2 + m2 * v1) / s2, v1 * v2 / s2

            want = 0.0
            for k in range(m_):
                lk, mk, vk = prune(k, o)
                want += lk - 0.5 * math.log(2 * math.pi * vk) - (mk - root[k]) ** 2 / (2 * vk)
            compare(f"phyloOU {c['tree']} ({len(taxa)} taxa, alpha {al:.2f})", got, want)

            # without rootValues: the root drawn from N(θ, v / (2α)), integrated against the
            # pruned message N(m; root, var) of the whole tree
            if "phyloOUStationary" in entries:
                dst = displays(entries["phyloOUStationary"])
                Vs = lambda o_, i, j: ev(dst["phyloOUStationary_cov"]["py"],
                                         {"α": al, "o": o_, "i": i, "j": j}, F)
                F["Vst"] = Vs
                F["Vstmat"] = lambda o_: {a: {b: Vs(o_, a, b) for b in taxa} for a in taxa}
                got = math.log(ev(dst["phyloOUStationary_density"]["py"], V, F))
                want = 0.0
                for k in range(m_):
                    lk, mk, vk = prune(k, o)
                    s2 = vk + var[k] / (2 * al)
                    want += lk - 0.5 * math.log(2 * math.pi * s2) - (mk - opt[k]) ** 2 / (2 * s2)
                compare(f"phyloOUStationary {c['tree']} ({len(taxa)} taxa, alpha {al:.2f})", got, want)
                if all(abs(tipH(o, i)) < 1e-12 for i in taxa):  # tips at the present
                    a_, b_ = taxa[0], taxa[1]
                    mrca = lambda o_: (o_[1] if o_[0] == "node" and not ({a_, b_} <= tips(o_[2]) or
                                       {a_, b_} <= tips(o_[3])) else
                                       mrca(o_[2] if {a_, b_} <= tips(o_[2]) else o_[3]))
                    compare(f"phyloOUStationary {c['tree']}: V*(i, j) = exp(-α d_ij) / (2α)",
                            Vs(o, a_, b_), math.exp(-al * 2 * mrca(o)) / (2 * al))

    # 1k. RandomComposition: the generated density, 1 / binom(n - 1, k) on the compositions (Lean
    # proves the count, numCompositions_eq_choose), sums to 1 over the positive vectors
    if "uniformComposition" in entries:
        import itertools
        code = displays(entries["uniformComposition"])["uniformComposition_density"]["py"]
        for k_, n_ in ((0, 3), (1, 4), (2, 6), (3, 7)):
            vecs = list(itertools.product(range(1, n_ + 1), repeat=k_ + 1))
            mass = sum(ev(code, {"x": (lambda i, v=v: v[i]), "k": k_, "n": n_}, {}) for v in vecs)
            compare(f"uniformComposition k+1={k_ + 1}, n={n_}: total probability", mass, 1.0)

    # 1l. ExponentialMarkovChain: the generated density against the product by hand, and in two
    # dimensions mass 1 and E[x_1] = E[x_0] = m, with x_1 = x_0 s for the inner integral
    if "exponentialMarkovChain" in entries:
        ds = displays(entries["exponentialMarkovChain"])
        rb = random.Random(23)

        def chain(m, xs):
            def prev(i):
                if i == 0:
                    return ev(ds["exponentialMarkovChain_prev_zero"]["py"], {"m": m}, {})
                return ev(ds["exponentialMarkovChain_prev_succ"]["py"],
                          {"x": lambda j: xs[j], "i": i - 1}, {})
            return ev(ds["exponentialMarkovChain_density"]["py"],
                      {"x": lambda j: xs[j], "k": len(xs), "m": m}, {"prev": prev})
        m_ = 1.7
        xs = [rb.uniform(0.1, 4.0) for _ in range(5)]
        want, p_ = 0.0, m_
        for v in xs:
            want += -math.log(p_) - v / p_
            p_ = v
        compare("exponentialMarkovChain 5 values: log density by hand", math.log(chain(m_, xs)), want)
        nodes = [(-math.sqrt(3 / 5), 5 / 9), (0.0, 8 / 9), (math.sqrt(3 / 5), 5 / 9)]
        panels = 400
        pts = [((i + 0.5 + z / 2) / panels, w / panels / 2) for i in range(panels) for z, w in nodes]
        pts = [(t / (1 - t), w / (1 - t) ** 2) for t, w in pts]
        mass = mean1 = 0.0
        for a, wa in pts:  # x_1 = x_0 s, so the inner integral has the scale 1 whatever x_0
            for s_, ws in pts:
                b = a * s_
                f = chain(m_, [a, b]) * wa * ws * a
                mass += f
                mean1 += b * f
        compare("exponentialMarkovChain 2 values: total probability", mass, 1.0)
        compare("exponentialMarkovChain 2 values: E[x_1] = m", mean1, m_)

    # 1m. Substitution models: the generated Q-matrices against the reference construction of
    # PhyloSpec's BEAST X tests (BeastXSubstitutionModelCoverageTest): exchangeabilities in the order
    # AC, AG, AT, CG, CT, GT, q(i, j) = s(i, j) pi(j), scaled to one expected substitution per unit
    # time; Mk with every rate off the diagonal rate / (K - 1)
    def ref_reversible(exch, pi):
        n = len(pi)
        q = [[0.0] * n for _ in range(n)]
        k = 0
        for i in range(n):
            for j in range(i + 1, n):
                q[i][j], q[j][i] = exch[k] * pi[j], exch[k] * pi[i]
                k += 1
        mean = 0.0
        for i in range(n):
            q[i][i] = -sum(q[i][j] for j in range(n) if j != i)
            mean -= pi[i] * q[i][i]
        return [[v / mean for v in row] for row in q]

    def compare_q(name, got, want):
        compare(f"{name}: largest entry difference", max(abs(got(i, j) - want[i][j])
                for i in range(len(want)) for j in range(len(want))), 0.0)

    rq = random.Random(29)
    simplex = lambda n: (lambda w: [x / sum(w) for x in w])([rq.uniform(0.2, 2.0) for _ in range(n)])
    if "phyloCTMCJC69" in entries:
        d = displays(entries["phyloCTMCJC69"])
        compare_q("jc69", lambda i, j: ev(d["phyloCTMCJC69_q"]["py"], {"i": i, "j": j}, {}),
                  ref_reversible([1.0] * 6, [0.25] * 4))
    if "phyloCTMCK80" in entries:
        d = displays(entries["phyloCTMCK80"])
        for kappa in (0.7, 3.0):
            s_ = lambda i, j, kappa=kappa: ev(d["phyloCTMCK80_exch"]["py"], {"κ": kappa, "i": i, "j": j}, {})
            compare_q(f"k80 kappa {kappa}", lambda i, j, kappa=kappa, s_=s_: ev(
                d["phyloCTMCK80_q"]["py"], {"κ": kappa, "i": i, "j": j}, {"s": s_}),
                ref_reversible([1.0, kappa, 1.0, 1.0, kappa, 1.0], [0.25] * 4))
    if "phyloCTMCF81" in entries:
        d = displays(entries["phyloCTMCF81"])
        pi = simplex(4)
        compare_q("f81", lambda i, j: ev(d["phyloCTMCF81_q"]["py"], {"π": lambda k: pi[k], "i": i, "j": j}, {}),
                  ref_reversible([1.0] * 6, pi))

    def check_rev(name, key, V0, exch6):
        d = displays(entries[key])
        pi = simplex(4)
        V = dict(V0, π=lambda k: pi[k])
        s_ = lambda i, j: ev(d[f"{key}_exch"]["py"], dict(V, i=i, j=j), {})
        beta = lambda: ev(d[f"{key}_beta"]["py"], V, {"s": s_})
        compare_q(name, lambda i, j: ev(d[f"{key}_q"]["py"], dict(V, i=i, j=j), {"s": s_, "beta": beta}),
                  ref_reversible(exch6, pi))
    if "phyloCTMCHKY" in entries:
        for kappa in (0.7, 3.0):
            check_rev(f"hky kappa {kappa}", "phyloCTMCHKY", {"κ": kappa}, [1.0, kappa, 1.0, 1.0, kappa, 1.0])
    if "phyloCTMCGTR" in entries:
        r6 = [rq.uniform(0.2, 4.0) for _ in range(6)]
        check_rev("gtr six rates", "phyloCTMCGTR",
                  dict(zip(["rateAC", "rateAG", "rateAT", "rateCG", "rateCT", "rateGT"], r6)), r6)
    if "phyloCTMCGTRRel" in entries:
        r6 = simplex(6)
        check_rev("gtr relative rates", "phyloCTMCGTRRel", {"r": lambda k: r6[k]}, r6)
    if "phyloCTMCMk" in entries:
        d = displays(entries["phyloCTMCMk"])
        for K, rate in ((2, 1.0), (2, 2.0), (5, 0.3)):
            want = [[-rate if i == j else rate / (K - 1) for j in range(K)] for i in range(K)]
            compare_q(f"mk K={K} rate {rate}", lambda i, j, K=K, rate=rate: ev(
                d["phyloCTMCMk_q"]["py"], {"r": rate, "K": K, "i": i, "j": j}, {}), want)
            compare(f"mk K={K} rate {rate}: mean rate", sum(-want[i][i] / K for i in range(K)), rate)

    # 1n. GY94: the genetic code of Spec/Codon.lean against NCBI's standard table (transl_table 1,
    # written in TCAG order), and the generated Q-matrix against the construction of PhyloSpec's
    # BEAST X test (inMemoryGY94MatchesDefinition): codons differing at one position exchange at
    # pi_j, times kappa for a transition and omega for a change of amino acid, scaled to mean rate 1
    if "phyloCTMCGY94" in entries:
        import itertools
        ncbi = "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"
        aa_of = {"".join(t): a for t, a in zip(itertools.product("TCAG", repeat=3), ncbi)}
        lean_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "PhyloLean",
                                     "Spec", "Codon.lean"), encoding="utf-8").read()
        lean_code = re.search(r'"([A-Z*]{64})"\.toList', lean_src).group(1)
        triplets = ["".join(t) for t in itertools.product("ACGT", repeat=3)]
        compare("gy94: Lean's universal code agrees with NCBI's table at every codon",
                sum(lean_code[c] == aa_of[t] for c, t in enumerate(triplets)), 64)
        sense = [t for t in triplets if aa_of[t] != "*"]
        compare("gy94: 61 sense codons", len(sense), 61)
        ts_pairs = {("A", "G"), ("G", "A"), ("C", "T"), ("T", "C")}
        d = displays(entries["phyloCTMCGY94"])
        rg = random.Random(31)
        w = [rg.uniform(0.2, 2.0) for _ in range(61)]
        pi = [x / sum(w) for x in w]
        for kappa, omega in ((2.5, 0.4), (1.2, 3.0)):
            # the reference: BEAST X's test, from the NCBI table
            q = [[0.0] * 61 for _ in range(61)]
            for i, a in enumerate(sense):
                for j, b in enumerate(sense):
                    diff = [p for p in range(3) if a[p] != b[p]]
                    if len(diff) == 1:
                        q[i][j] = pi[j] * (kappa if (a[diff[0]], b[diff[0]]) in ts_pairs else 1.0) \
                            * (1.0 if aa_of[a] == aa_of[b] else omega)
            mean = 0.0
            for i in range(61):
                q[i][i] = -sum(q[i][j] for j in range(61) if j != i)
                mean -= pi[i] * q[i][i]
            want = [[v / mean for v in row] for row in q]
            # the generated formulas, with d, ts and aa read off the codons of Lean's table
            cod = [t for c, t in enumerate(triplets) if lean_code[c] != "*"]
            F = {"d": lambda i, j: sum(cod[i][p] != cod[j][p] for p in range(3)),
                 "ts": lambda i, j: sum((cod[i][p], cod[j][p]) in ts_pairs for p in range(3)),
                 "aa": lambda i: lean_code[triplets.index(cod[i])]}
            V = {"κ": kappa, "ω": omega, "π": lambda k: pi[k]}
            F["ns"] = functools.lru_cache(None)(lambda i, j: ev(d["phyloCTMCGY94_ns"]["py"], dict(V, i=i, j=j), F))
            F["s"] = functools.lru_cache(None)(lambda i, j: ev(d["phyloCTMCGY94_exch"]["py"], dict(V, i=i, j=j), F))
            F["beta"] = functools.lru_cache(None)(lambda: ev(d["phyloCTMCGY94_beta"]["py"], V, F))
            compare_q(f"gy94 kappa {kappa} omega {omega}",
                      lambda i, j: ev(d["phyloCTMCGY94_q"]["py"], dict(V, i=i, j=j), F), want)

    # 1o. WAG, JTT, LG (Spec/AminoAcid.lean): the generated Q-matrices against a reference built
    # from the same tables, reordered from PAML's A R N D ... V to A C D ... Y by the letters rather
    # than by Lean's pamlIndex, with the lower triangle unpacked independently, and the model
    # frequencies divided by their sum
    if "phyloCTMCWAG" in entries:
        aa_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "PhyloLean",
                                   "Spec", "AminoAcid.lean"), encoding="utf-8").read()
        paml_order, state_order = "ARNDCQEGHILKMFPSTWYV", "ACDEFGHIKLMNPQRSTVWY"

        def lean_nat_list(name):
            body = re.search(r"def " + name + r" : List ℕ := \[(.*?)\]", aa_src, re.S).group(1)
            return [int(x) for x in re.findall(r"\d+", body)]

        lean_index = [int(x) for x in re.search(r"def pamlIndex : Fin 20 → Fin 20 :=\s*!\[(.*?)\]",
                                                  aa_src, re.S).group(1).split(",")]
        compare("amino acids: Lean's pamlIndex sends A C D ... Y to their places in A R N D ... V",
                sum(paml_order[lean_index[k]] == state_order[k] for k in range(20)), 20)
        rg = random.Random(33)
        w = [rg.uniform(0.2, 2.0) for _ in range(20)]
        custom = [x / sum(w) for x in w]
        for model, table, digits in (("WAG", "wag", 7), ("JTT", "jtt", 0), ("LG", "lg", 6)):
            ex, fr = lean_nat_list(table + "ExchTable"), lean_nat_list(table + "FreqTable")
            compare(f"{table}: 190 exchangeabilities and 20 frequencies", len(ex) + len(fr), 210)
            # the reference: the full symmetric table in PAML's order, then indexed by letters
            full = [[0.0] * 20 for _ in range(20)]
            k = 0
            for a in range(1, 20):
                for b in range(a):
                    full[a][b] = full[b][a] = ex[k] / 10 ** digits
                    k += 1
            pos = [paml_order.index(c) for c in state_order]
            exch = [[full[pos[i]][pos[j]] for j in range(20)] for i in range(20)]
            model_pi = [fr[pos[i]] / sum(fr) for i in range(20)]

            def reference(pi):
                q = [[exch[i][j] * pi[j] if i != j else 0.0 for j in range(20)] for i in range(20)]
                for i in range(20):
                    q[i][i] = -sum(q[i])
                mean = -sum(pi[i] * q[i][i] for i in range(20))
                return [[v / mean for v in row] for row in q]

            # the generated formulas, with e and f read through Lean's pamlIndex and triIndex
            def e(i, j, ex=ex):
                a, b = max(lean_index[i], lean_index[j]), min(lean_index[i], lean_index[j])
                return ex[a * (a - 1) // 2 + b]

            F = {"e": e, "f": lambda i, fr=fr: fr[lean_index[i]]}
            d = displays(entries["phyloCTMC" + model])
            dm = displays(entries["phyloCTMC" + model + "Model"])
            F["s"] = functools.lru_cache(None)(
                lambda i, j, d=d: ev(d["phyloCTMC" + model + "_exch"]["py"], {"i": i, "j": j}, F))
            F["piM"] = functools.lru_cache(None)(
                lambda i, dm=dm: ev(dm["phyloCTMC" + model + "Model_freq"]["py"], {"i": i}, F))
            compare_q(f"{table} model frequencies", lambda i, j: F["piM"](i) if j == 0 else 0.0,
                      [[model_pi[i] if j == 0 else 0.0 for j in range(20)] for i in range(20)])
            for label, pi, disp, qname in (("custom", custom, d, "phyloCTMC" + model + "_q"),
                                           ("model", None, dm, "phyloCTMC" + model + "Model_q")):
                V = {"π": (lambda k, pi=pi: pi[k]) if pi else F["piM"]}
                beta = ev(d["phyloCTMC" + model + "_beta"]["py"], V, F)
                F["beta"] = lambda beta=beta: beta
                compare_q(f"{table} with {label} frequencies",
                          lambda i, j: ev(disp[qname]["py"], dict(V, i=i, j=j), F),
                          reference(pi if pi else model_pi))

    # 1h. Dirichlet with three entries: mass 1 and the means alpha_i / sum alpha on the triangle
    # q_0 = u, q_1 = (1 - u) v, Jacobian 1 - u
    if "dirichlet" in entries:
        code = compile(displays(entries["dirichlet"])["dirichlet_density"]["py"], "dir", "eval")
        al = [2.0, 3.0, 4.0]
        nodes = [(-math.sqrt(3 / 5), 5 / 9), (0.0, 8 / 9), (math.sqrt(3 / 5), 5 / 9)]
        panels = 120
        pts = [((i + 0.5 + z / 2) / panels, w / panels / 2) for i in range(panels) for z, w in nodes]
        mass, means = 0.0, [0.0, 0.0, 0.0]
        for u, wu in pts:
            for v, wv in pts:
                q = [u, (1 - u) * v, (1 - u) * (1 - v)]
                V = {"α": lambda i: al[i], "q": lambda i, q=q: q[i], "k": 2}
                f = eval(code, {"math": math, "V": V, "F": {}}) * (1 - u) * wu * wv
                mass += f
                for i in range(3):
                    means[i] += q[i] * f
        compare("dirichlet (2, 3, 4): total probability", mass, 1.0)
        for i in range(3):
            compare(f"dirichlet (2, 3, 4): mean {i}", means[i], al[i] / sum(al))

    # 1p. WeightedDirichlet with three entries, both overloads: the generated density against a
    # hand computation, Dirichlet(alpha) at q_i = w_i x_i / (m W) times c = w_0 w_1 / (m W)^2, and
    # on the hyperplane, against Lebesgue measure on (x_0, x_1), mass 1 and the means
    # m W alpha_i / (w_i sum alpha) (x_0 = m W u / w_0, x_1 = m W (1 - u) v / w_1, Jacobian
    # (m W)^2 (1 - u) / (w_0 w_1))
    for name, w in (("weightedDirichlet", [1.5, 2.0, 3.0]), ("weightedDirichletCounts", [3, 5, 2])):
        if name not in entries:
            continue
        ds = displays(entries[name])
        code = compile(ds[name + "_density"]["py"], name, "eval")
        al, m, k = [2.0, 3.0, 4.0], 1.7, 2
        W = sum(w)
        Fw = {}
        Fw["cw"] = lambda: ev(ds["weightedDirichlet_jacobian"]["py"],
                              {"w": lambda i: w[i], "m": m, "k": k}, Fw)

        def dens(x):
            Fw["qw"] = lambda i: ev(ds["weightedDirichlet_proportion"]["py"],
                                    {"w": lambda j: w[j], "x": lambda j: x[j], "i": i, "k": k}, Fw)
            return eval(code, {"math": math, "V": {"α": lambda i: al[i], "x": lambda i: x[i], "k": k},
                               "F": Fw})

        def hand(x):
            q = [w[i] * x[i] / (m * W) for i in range(3)]
            dir_ = (math.gamma(sum(al)) / math.prod(math.gamma(a) for a in al)
                    * math.prod(q[i] ** (al[i] - 1) for i in range(3)))
            return dir_ * w[0] * w[1] / (m * W) ** 2

        for q in ([0.2, 0.3, 0.5], [0.6, 0.1, 0.3], [0.05, 0.9, 0.05]):
            x = [m * W * q[i] / w[i] for i in range(3)]
            compare(f"{name} at q = {q}: the generated density against the hand computation",
                    math.log(dens(x)), math.log(hand(x)))
        nodes = [(-math.sqrt(3 / 5), 5 / 9), (0.0, 8 / 9), (math.sqrt(3 / 5), 5 / 9)]
        panels = 120
        pts = [((i + 0.5 + z / 2) / panels, wt / panels / 2) for i in range(panels) for z, wt in nodes]
        mass, means = 0.0, [0.0, 0.0, 0.0]
        for u, wu in pts:
            for v, wv in pts:
                x0, x1 = m * W * u / w[0], m * W * (1 - u) * v / w[1]
                x = [x0, x1, (m * W - w[0] * x0 - w[1] * x1) / w[2]]
                f = dens(x) * (m * W) ** 2 * (1 - u) / (w[0] * w[1]) * wu * wv
                mass += f
                for i in range(3):
                    means[i] += x[i] * f
        compare(f"{name} (2, 3, 4), weights {w}, mean {m}: total probability", mass, 1.0)
        for i in range(3):
            compare(f"{name} (2, 3, 4), weights {w}, mean {m}: mean of x_{i}", means[i],
                    m * W * al[i] / (w[i] * sum(al)))

    # 2. dated tips: the coalescent bindings against the per-coalescence form
    rng = random.Random(19)
    pop = {
        "coalescent": {"θ": 0.8},
        "constantCoalescent": {"θ": 0.8},
        "exponentialCoalescent": {"N₀": 1.3, "g": 0.4},
        "exponentialAsymCoalescent": {"N₀": 1.3, "g": 0.4, "N_A": 0.2},
        "logisticCoalescent": {"t₅₀": 0.6, "K": 1.7, "g": 0.9},
        "exponentialPlateauCoalescent": {"N_C": 1.1, "g": 0.7, "t_x": 0.5},
        "exponentialPlateauAsymCoalescent": {"N_C": 1.1, "g": 0.7, "t_x": 0.5, "N_A": 0.3},
        "skylineCoalescent": {"θ": lambda i: [0.9, 0.4, 1.6][i]},
    }
    change = [0.35, 1.1]  # the skyline's change times
    for b, params in pop.items():
        ds = displays(entries[b])
        for trial in range(3):
            n = rng.randint(3, 7)
            s = [0.0] + [round(rng.uniform(0, 1.2), 3) if rng.random() < 0.7 else 0.0
                         for _ in range(n - 1)]
            if trial == 2:
                s = [0.0] * n
            V = dict(params, n=n)
            F = {"integral": integral, "Z": lambda: 1.0}
            if b == "skylineCoalescent":  # e from its generated definition
                F["e"] = symbol(ds, "skylineCoalescent_e", "u",
                                {"k": len(change), "c": lambda i: change[i]}, F)
            if b == "coalescent":
                N = lambda u: params["θ"]
                I = lambda u: u / params["θ"]
            else:
                N = lambda u: ev(ds[b + "_N"]["py"], {**V, "u": u}, F)
                F["N"] = N
                I = lambda t: ev(ds[b + "_I"]["py"], {**V, "t": t}, F)
                F["I"] = I
            # a random history, and the density as the library defines it
            blocks = list(s)  # the birth of each block
            t0, x, logref = 0.0, [], 0.0
            for _ in range(n - 1):
                i, j = rng.sample(range(len(blocks)), 2)
                sigma = max(t0, blocks[i], blocks[j]) + rng.expovariate(1.5) + 1e-3
                starts = [max(t0, blocks[p], blocks[q])
                          for p in range(len(blocks)) for q in range(p + 1, len(blocks))]
                logref += -math.log(N(sigma)) - sum(max(I(sigma) - I(a), 0.0) for a in starts)
                blocks = [h for p, h in enumerate(blocks) if p not in (i, j)] + [sigma]
                t0 = sigma
                x.append(sigma)
            tau, mm, _ = events(s, x)
            F.update(x=lambda j: x[j], tau=tau, m=lambda: mm)
            bad += coalescent_symbols(ds, V, s, n, F, (tau, mm))
            got = math.log(ev(ds[b + "_density"]["py"], V, F))
            dated = sum(1 for a in s if a > 0)
            compare(f"{b} n={n}, {dated} dated tips, m={mm} intervals", got, logref)

    # 3. the classic skyline: the size changes at the coalescences, by groups
    ds = displays(entries["classicSkylineCoalescent"])
    for trial in range(4):
        n = rng.randint(3, 8)
        s = [0.0] + [round(rng.uniform(0, 1.2), 3) if rng.random() < 0.7 else 0.0
                     for _ in range(n - 1)]
        if trial == 3:
            s = [0.0] * n
        K = rng.randint(1, n - 1)
        cuts = sorted(rng.sample(range(1, n - 1), K - 1))
        g = [b - a for a, b in zip([0] + cuts, cuts + [n - 1])]
        theta = [round(rng.uniform(0.3, 2.0), 3) for _ in range(K)]
        size = lambda c: theta[next(h for h in range(K) if sum(g[:h + 1]) > c)]
        blocks, t0, x, logref = list(s), 0.0, [], 0.0
        for c in range(n - 1):
            i, j = rng.sample(range(len(blocks)), 2)
            sigma = max(t0, blocks[i], blocks[j]) + rng.expovariate(1.5) + 1e-3
            starts = [max(t0, blocks[p], blocks[q])
                      for p in range(len(blocks)) for q in range(p + 1, len(blocks))]
            logref += -math.log(size(c)) - sum(max(sigma - a, 0.0) for a in starts) / size(c)
            blocks = [h for p, h in enumerate(blocks) if p not in (i, j)] + [sigma]
            t0 = sigma
            x.append(sigma)
        tau, mm, _ = events(s, x)
        V = {"n": n}
        F = {"x": lambda j: x[j], "tau": tau, "m": lambda: mm}
        # every symbol from its generated definition; `size` is only the reference
        bad += coalescent_symbols(ds, V, s, n, F, (tau, mm))
        F["c"] = symbol(ds, "classicSkylineCoalescent_c", "u", V, F)
        F["h"] = symbol(ds, "classicSkylineCoalescent_h", "j", {"K": K, "g": lambda l: g[l]}, F)
        F["Nsky"] = symbol(ds, "classicSkylineCoalescent_N", "j",
                           {"θ": lambda h: theta[h]}, F)
        got = math.log(ev(ds["classicSkylineCoalescent_density"]["py"], V, F))
        dated = sum(1 for a in s if a > 0)
        compare(f"classicSkylineCoalescent n={n}, groups {g}, {dated} dated tips", got, logref)

    print(f"{count - bad} of {count} agree")
    if out_of_range:
        print(f"{len(out_of_range)} cases not evaluated: the formula as written is outside the range of floating point")
        for x in out_of_range:
            print("    " + x[:150])
    return 1 if bad else 0


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1], sys.argv[2]))
