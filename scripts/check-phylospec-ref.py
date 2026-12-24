"""Independent recomputation of `lake exe phylospec-ref`: textbook formulas for the tree priors,
and the F81 likelihoods by brute force over the internal states with a numerical matrix exponential.

Usage: lake exe phylospec-ref > ref.json; python3 scripts/check-phylospec-ref.py ref.json [--all]  (needs numpy, scipy)
The Runge-Kutta normalisers on 100 taxa (exponential growth at a negative rate, the fossilized birth-death
laws) take over a minute and are skipped without --all. Exit code 1 on a disagreement.
"""
import functools, json, math, re, sys, itertools
import numpy as np
from scipy.linalg import expm
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fbd_ages_check

def parse(s):
    toks = re.findall(r"[(),;]|[^(),:;]+|:", s)
    pos = 0
    def sub():
        nonlocal pos
        if toks[pos] == "(":
            pos += 1; l = sub(); assert toks[pos] == ","; pos += 1; r = sub(); assert toks[pos] == ")"; pos += 1
            node = ("n", l, r)
        else:
            node = ("l", toks[pos]); pos += 1
        ln = 0.0
        if pos < len(toks) and toks[pos] == ":":
            pos += 1; ln = float(toks[pos]); pos += 1
        return (node, ln)
    return sub()[0]

def heights(t):
    """(tree with heights): the tip farthest from the root at 0, every height its distance below
    the root subtracted from the root's distance to that tip; tips at 0 for ultrametric trees."""
    def depth(n, d):
        if n[0] == "l": return [d]
        (l, ll), (r, rl) = n[1], n[2]
        return depth(l, d + ll) + depth(r, d + rl)
    D = max(depth(t, 0))
    def build(n, d):
        if n[0] == "l": return ("l", n[1], D - d)
        (l, ll), (r, rl) = n[1], n[2]
        return ("n", D - d, build(l, d + ll), build(r, d + rl))
    return build(t, 0)

def internal(h):
    return [] if h[0] == "l" else [h[1]] + internal(h[2]) + internal(h[3])
def leaves(h):
    return [h] if h[0] == "l" else leaves(h[2]) + leaves(h[3])
def H(h): return h[2] if h[0] == "l" else h[1]

def yule(b, h):
    x = sorted(internal(h)); n = len(x) + 1
    R = math.factorial(n) * math.factorial(n - 1) // 2 ** (n - 1)   # ranked labelled histories
    return math.log(math.factorial(n) / R) - b * x[-1] + sum(math.log(b) - b * xi for xi in x)

def coalescent(theta, h):
    """Coalescence by coalescence, as the library defines the density (`stepDens`): at the
    coalescence at height σ after the one at t0, -log θ - Σ_q (σ - start q)⁺ / θ over the pairs q of
    lineages present, start q = max(t0, the births of the two). The tips' births are their ages."""
    nodes = []
    def collect(n):
        if n[0] == "n": nodes.append(n); collect(n[2]); collect(n[3])
    collect(h)
    birth = {id(l): l[2] for l in leaves(h)}   # the lineages present, by the vertex below them
    lp, t0 = 0.0, 0.0
    for v in sorted(nodes, key=lambda n: n[1]):
        sigma, bs = v[1], list(birth.values())
        starts = [max(t0, bs[i], bs[j]) for i in range(len(bs)) for j in range(i + 1, len(bs))]
        lp += -math.log(theta) - sum(max(sigma - a, 0.0) for a in starts) / theta
        del birth[id(v[2])], birth[id(v[3])]
        birth[id(v)] = sigma; t0 = sigma
    return lp

def popcoalescent(N, I, h):
    """The coalescent with the size N and the intensity I, coalescence by coalescence as the library
    defines the density (`popStepDens`): -log N(σ) - Σ_q (I(σ) - I(start q))⁺ over the pairs."""
    nodes = []
    I = functools.lru_cache(None)(I)   # by quadrature in some cases, and asked for each pair
    def collect(n):
        if n[0] == "n": nodes.append(n); collect(n[2]); collect(n[3])
    collect(h)
    birth = {id(l): l[2] for l in leaves(h)}
    lp, t0 = 0.0, 0.0
    for v in sorted(nodes, key=lambda n: n[1]):
        sigma, bs = v[1], list(birth.values())
        starts = [max(t0, bs[i], bs[j]) for i in range(len(bs)) for j in range(i + 1, len(bs))]
        lp += -math.log(N(sigma)) - sum(max(I(sigma) - I(a), 0.0) for a in starts)
        del birth[id(v[2])], birth[id(v[3])]
        birth[id(v)] = sigma; t0 = sigma
    return lp

def exponential(N0, g, h):
    return popcoalescent(lambda u: N0 * math.exp(-g * u),
                         lambda u: u / N0 if g == 0 else math.expm1(g * u) / (g * N0), h)

def expansion(N0, g, NA, h, steps=4000):
    """Expansion, N(u) = N_A + (N₀ - N_A) e^{-g u}: the intensity by Simpson's rule, not by the
    closed form the Lean program uses."""
    N = lambda u: NA + (N0 - NA) * math.exp(-g * u)
    def I(t):
        if t == 0: return 0.0
        hh = t / steps
        return hh / 3 * (1 / N(0) + 1 / N(t) + sum((4 if i % 2 else 2) / N(i * hh) for i in range(1, steps)))
    return popcoalescent(N, I, h)

def simpson(f, a, b, steps=2000):
    if a == b: return 0.0
    hh = (b - a) / steps
    return hh / 3 * (f(a) + f(b) + sum((4 if i % 2 else 2) * f(a + i * hh) for i in range(1, steps)))

def numeric(N, h, kink=None):
    """The coalescent with the size N, the intensity by Simpson's rule (split at a kink of N), not
    by the closed form the Lean program uses."""
    def I(t):
        if kink is not None and 0 < kink < t:
            return simpson(lambda u: 1 / N(u), 0, kink) + simpson(lambda u: 1 / N(u), kink, t)
        return simpson(lambda u: 1 / N(u), 0, t)
    return popcoalescent(N, I, h)

def completion(c, us, steps=20000):
    """The probability that the standard coalescent with the tips at the intensities `us` completes
    before the intensity c: the vector of probabilities of the number of lineages, integrated by
    Runge-Kutta steps between sampling times, not by the closed form the Lean program uses."""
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

def population_function(spec, h):
    name, body = re.match(r"(\w+)\((.*)\)", spec).groups()
    p = {k: float(v) for k, v in re.findall(r"(\w+)=([^,)]+)", body)}
    if name == "exponentialPopulationFunction" and "ancestralPopulationSize" not in p:
        N0, g = p["populationSize"], p["growthRate"]
        if g < 0:   # the coalescent need not complete: divide by the probability that it does
            us = [math.expm1(g * l[2]) / (g * N0) for l in leaves(h)]
            return exponential(N0, g, h) - math.log(completion(1 / (-g * N0), us))
        return exponential(N0, g, h)
    if name == "exponentialPopulationFunction":
        return expansion(p["populationSize"], p["growthRate"], p["ancestralPopulationSize"], h)
    if name == "logisticPopulationFunction":
        return numeric(lambda u: p["carryingCapacity"]
                       / (1 + math.exp(p["growthRate"] * (u - p["inflectionAge"]))), h)
    if name == "expansionPopulationFunction":   # exponential growth, then a plateau
        NC, g, x, NA = p["populationSize"], p["growthRate"], p["transitionAge"], p.get("ancestralPopulationSize", 0.0)
        return numeric(lambda u: NA + (NC - NA) * math.exp(-g * max(u - x, 0.0)), h, kink=x)
    raise ValueError(spec)

def skyline(theta, c, h):
    lo, hi = [0.0] + c, c + [math.inf]
    N = lambda u: theta[sum(1 for x in c if x <= u)]
    I = lambda u: sum(max(0.0, min(u, b) - a) / th for a, b, th in zip(lo, hi, theta))
    return popcoalescent(N, I, h)

def classic(theta, g, h):
    """The classic skyline, coalescence by coalescence: the c-th coalescence (from 0) has the size
    of its group, -log θ - Σ_q (σ - start q)⁺ / θ over the pairs."""
    nodes = []
    def collect(n):
        if n[0] == "n": nodes.append(n); collect(n[2]); collect(n[3])
    collect(h)
    size = [th for th, k in zip(theta, g) for _ in range(k)]
    birth = {id(l): l[2] for l in leaves(h)}
    lp, t0 = 0.0, 0.0
    for c, v in enumerate(sorted(nodes, key=lambda n: n[1])):
        sigma, bs = v[1], list(birth.values())
        starts = [max(t0, bs[i], bs[j]) for i in range(len(bs)) for j in range(i + 1, len(bs))]
        lp += -math.log(size[c]) - sum(max(sigma - a, 0.0) for a in starts) / size[c]
        del birth[id(v[2])], birth[id(v[3])]
        birth[id(v)] = sigma; t0 = sigma
    return lp

def bdroot(b, d, rho, h):
    x = sorted(internal(h)); n = len(x) + 1; R = x[-1]
    F = lambda t: 1 + rho * b * t if b == d else 1 + rho * b * (math.exp((b - d) * t) - 1) / (b - d)
    Fp = lambda t: rho * b * math.exp((b - d) * t)
    Rn = math.factorial(n) * math.factorial(n - 1) / 2 ** (n - 1)
    return math.log(math.factorial(n - 2) / Rn) + sum(
        math.log(Fp(y) / F(y) ** 2 / (1 - 1 / F(R))) for y in x[:-1])

def bdtaxa(b, d, rho, h):
    x = sorted(internal(h)); n = len(x) + 1; R = x[-1]
    F = lambda t: 1 + rho * b * t if b == d else 1 + rho * b * (math.exp((b - d) * t) - 1) / (b - d)
    Fp = lambda t: rho * b * math.exp((b - d) * t)
    Winf = rho * b / (rho * b + max(d - b, 0.0))
    return (math.log(2 ** (n - 1) / math.factorial(n - 1) * (Winf - (1 - 1 / F(R))) / Winf ** n)
            + sum(math.log(Fp(y) / F(y) ** 2) for y in x))

def f81(mu, pi, seqs, h):
    pi = np.array(pi); Q = mu * (np.outer(np.ones(4), pi) - np.eye(4))
    P = lambda t: expm(Q * t)
    nodes = []
    def collect(n):
        if n[0] == "n": nodes.append(n); collect(n[2]); collect(n[3])
    collect(h)
    idx = {id(n): i for i, n in enumerate(nodes)}
    L = len(next(iter(seqs.values()))); total = 0.0
    for k in range(L):
        site = 0.0
        for states in itertools.product(range(4), repeat=len(nodes)):   # every internal labelling
            p = pi[states[0]]
            for n in nodes:
                a = states[idx[id(n)]]
                for c in (n[2], n[3]):
                    Pt = P(n[1] - H(c))
                    if c[0] == "l":
                        p *= Pt[a, "ACGT".index(seqs[c[1]][k])]
                    else:
                        p *= Pt[a, states[idx[id(c)]]]
            site += p
        total += math.log(site)
    return total

ref = json.load(open(sys.argv[1])); worst = 0.0; skipped = 0
for e in ref:
    h = heights(parse(e["newick"])); a = e["arguments"]; name = e["distribution"].split(".")[-1]
    if (len(leaves(h)) > 30 and "--all" not in sys.argv and (name in ("FossilizedBirthDeath", "FossilizedBirthDeathGivenOrigin")
                                                             or "growthRate=-" in str(a.get("populationSize")) and "exponential" in a["populationSize"])):
        print(f"{name:11} {e['tree']:6} lean {e['logDensity']: .15f}  skipped: slow at this size (--all)"); skipped += 1
        continue
    if name in ("FossilizedBirthDeath", "FossilizedBirthDeathGivenOrigin"):
        # given the taxa and their ages (PhyloSpec's law with or without a root age, and given the origin):
        # the normaliser by integrating over the number of lineages (scripts/fbd_ages_check.py)
        v = fbd_ages_check.log_density(
            (a["speciationRate"], a["extinctionRate"], a["serialSamplingRate"], a["samplingProbability"]),
            fbd_ages_check.parse(e["newick"]), fbd_ages_check.FORMS[e["binding"]], a.get("origin"))[0]
    elif name == "FossilizedBirthDeathGivenTaxa":
        # the fossil ages random: compared with BEAST's SABirthDeathModel (beast-check), not recomputed here
        print(f"{name} {e['tree']:6} lean {e['logDensity']: .15f}  not recomputed here")
        continue
    elif name == "Yule": v = yule(a["birthRate"], h)
    elif name == "Coalescent" and isinstance(a["populationSize"], str):
        v = population_function(a["populationSize"], h)
    elif name == "Coalescent": v = coalescent(a["populationSize"], h)
    elif name == "SkylineCoalescent" and "groupSizes" in a: v = classic(a["populationSizes"], a["groupSizes"], h)
    elif name == "SkylineCoalescent": v = skyline(a["populationSizes"], a["changeTimes"], h)
    elif name == "BirthDeath" and "rootAge" not in a: v = bdtaxa(a["birthRate"], a["deathRate"], a["samplingProbability"], h)
    elif name == "BirthDeath": v = bdroot(a["birthRate"], a["deathRate"], a["samplingProbability"], h)
    else:
        mu, pi = re.match(r"f81\(mu=([^,]+), pi=\[(.*)\]\)", a["qMatrix"]).groups()
        seqs = dict(re.findall(r"\(([A-Z]), ([ACGT]+)\)", a["alignment"]))
        v = f81(float(mu), [float(p) for p in pi.split(",")], seqs, h)
    err = abs(v - e["logDensity"]) / max(1, abs(v)); worst = max(worst, err)
    print(f"{name:11} {e['tree']:6} lean {e['logDensity']: .15f}  python {v: .15f}  rel {err:.1e}")
    if "logDensityOriented" in e:
        # on oriented trees each of the 2^(n-1) orientations of a tree on n taxa has the same share
        n = len(re.findall(r"[(,]\s*[A-Za-z]", e["newick"]))
        w = v - (n - 1) * math.log(2)
        err = abs(w - e["logDensityOriented"]) / max(1, abs(w)); worst = max(worst, err)
        print(f"{'  oriented':11} {e['tree']:6} lean {e['logDensityOriented']: .15f}  python {w: .15f}  rel {err:.1e}")
print(f"worst relative difference {worst}; {skipped} cases skipped as slow at their size")
sys.exit(worst > 1e-9)
