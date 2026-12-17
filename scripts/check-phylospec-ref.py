"""Independent recomputation of `lake exe phylospec-ref`: textbook formulas for the tree priors,
and the F81 likelihoods by brute force over the internal states with a numerical matrix exponential.

Usage: lake exe phylospec-ref > ref.json; python3 scripts/check-phylospec-ref.py ref.json  (needs numpy, scipy)
"""
import json, math, re, sys, itertools
import numpy as np
from scipy.linalg import expm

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
    """(tree with heights): leaves at 0 for these ultrametric trees."""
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
    x = sorted(internal(h)); n = len(x) + 1; lp = 0.0; prev = 0.0; k = n
    for xi in x:
        lp += -math.log(theta) - math.comb(k, 2) * (xi - prev) / theta; prev = xi; k -= 1
    return lp

def bdroot(b, d, rho, h):
    x = sorted(internal(h)); n = len(x) + 1; R = x[-1]
    F = lambda t: 1 + rho * b * t if b == d else 1 + rho * b * (math.exp((b - d) * t) - 1) / (b - d)
    Fp = lambda t: rho * b * math.exp((b - d) * t)
    Rn = math.factorial(n) * math.factorial(n - 1) / 2 ** (n - 1)
    return math.log(math.factorial(n - 2) / Rn) + sum(
        math.log(Fp(y) / F(y) ** 2 / (1 - 1 / F(R))) for y in x[:-1])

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

ref = json.load(open(sys.argv[1])); worst = 0.0
for e in ref:
    h = heights(parse(e["newick"])); a = e["arguments"]; name = e["distribution"].split(".")[-1]
    if name == "Yule": v = yule(a["birthRate"], h)
    elif name == "Coalescent": v = coalescent(a["populationSize"], h)
    elif name == "BirthDeath": v = bdroot(a["birthRate"], a["deathRate"], a["samplingProbability"], h)
    else:
        mu, pi = re.match(r"f81\(mu=([^,]+), pi=\[(.*)\]\)", a["qMatrix"]).groups()
        seqs = dict(re.findall(r"\(([A-Z]), ([ACGT]+)\)", a["alignment"]))
        v = f81(float(mu), [float(p) for p in pi.split(",")], seqs, h)
    err = abs(v - e["logDensity"]) / max(1, abs(v)); worst = max(worst, err)
    print(f"{name:11} {e['tree']:6} lean {e['logDensity']: .15f}  python {v: .15f}  rel {err:.1e}")
print("worst relative difference", worst)
