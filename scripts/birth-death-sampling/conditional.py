"""Forward simulation against bdsPrior, the law of the tree given its sampling times
(PhyloLean/BirthDeath/Sampling.lean), with lam, mu, psi, rho, T = 1.2, 0.4, 0.5, 0.7, 1.5.

Conditions on two tips at the present and one sampled in [0.45, 0.55] (and, for n = 2, on one
of each), and compares the cherry probability and the expected node heights with integrals of
the bdsPrior density on a grid.
Usage: python3 conditional.py [runs]   (default 30000000; slow, use pypy)
"""
import math, random, sys
lam, mu, psi, rho, T = 1.2, 0.4, 0.5, 0.7, 1.5
lo, hi = 0.45, 0.55          # window for the serially sampled tip
c1 = math.sqrt((lam-mu-psi)**2 + 4*lam*psi); c2 = -(lam-mu-2*lam*rho-psi)/c1
B = lambda t: math.exp(-c1*t/2)*(1-c2) + math.exp(c1*t/2)*(1+c2)
g = lambda t: 1/B(t)**2

def simulate(rng):
    samples, stack, rate, ev = [], [(T, ())], lam+mu+psi, 0
    while stack:
        h, path = stack.pop()
        while True:
            h -= rng.expovariate(rate); ev += 1
            if ev > 3000 or len(samples) > 3: return None
            if h <= 0:
                if rng.random() < rho: samples.append((0.0, path))
                break
            u = rng.random()*rate
            if u < lam: stack.append((h, path+((h,1),))); path = path+((h,0),)
            elif u < lam+mu: break
            else: samples.append((h, path)); break
    return samples

def mrca(p, q):
    for a, b in zip(p, q):
        if a != b: return a[0]

# predictions: integrals of g(x1) g(x2) over valid regions, on a grid
M = 900; hgrid = T/M; xs = [(i+0.5)*hgrid for i in range(M)]; gs = [g(x) for x in xs]
def W3(s):   # (AB cherry weight, AC cherry weight, E-numerators)
    ab = ac = ab1 = ab2 = ac1 = ac2 = 0.0
    for i, x1 in enumerate(xs):
        for j in range(i, M):
            x2 = xs[j]; w = gs[i]*gs[j]*hgrid*hgrid*(0.5 if j == i else 1.0)
            if x2 > s: ab += w; ab1 += w*x1; ab2 += w*x2
            if x1 > s: ac += w; ac1 += w*x1; ac2 += w*x2
    tot = ab + 2*ac
    return ab/tot, (ab1+2*ac1)/tot, (ab2+2*ac2)/tot
def E2(s):
    num = sum(x*gx for x, gx in zip(xs, gs) if x > s); den = sum(gx for x, gx in zip(xs, gs) if x > s)
    return num/den

rng = random.Random(7); N = int(sys.argv[1]) if len(sys.argv) > 1 else 30000000
r3 = []; r2 = []
for _ in range(N):
    smp = simulate(rng)
    if smp is None: continue
    pres = [p for p in smp if p[0] == 0.0]; ser = [p for p in smp if p[0] > 0]
    if len(smp) == 3 and len(pres) == 2 and len(ser) == 1 and lo < ser[0][0] < hi:
        a, b, c = pres[0][1], pres[1][1], ser[0][1]
        hab, hac, hbc = mrca(a, b), mrca(a, c), mrca(b, c)
        hs = sorted([hab, hac, hbc])
        r3.append((ser[0][0], 1 if hab == hs[0] else 0, hs[0], hs[2]))
    if len(smp) == 2 and len(pres) == 1 and len(ser) == 1 and lo < ser[0][0] < hi:
        r2.append((ser[0][0], mrca(pres[0][1], ser[0][1])))

cache = {}
def pred3(s):
    k = round(s, 2)
    if k not in cache: cache[k] = W3(k)
    return cache[k]
n = len(r3)
def show(name, sim, simsd, pred): print(f"{name}: sim {sim:.4f} ± {simsd:.4f}   bdsPrior {pred:.4f}")
pab = sum(r[1] for r in r3)/n
show(f"3 tips (n={n}) P(A,B cherry)", pab, math.sqrt(pab*(1-pab)/n), sum(pred3(r[0])[0] for r in r3)/n)
for idx, name, k in [(2, "E[lower node]", 1), (3, "E[root]", 2)]:
    v = [r[idx] for r in r3]; m = sum(v)/n; sd = math.sqrt(sum((x-m)**2 for x in v)/n/n)
    show(f"3 tips {name}", m, sd, sum(pred3(r[0])[k] for r in r3)/n)
n2 = len(r2); v = [r[1] for r in r2]; m = sum(v)/n2; sd = math.sqrt(sum((x-m)**2 for x in v)/n2/n2)
show(f"2 tips (n={n2}) E[node]", m, sd, sum(E2(r[0]) for r in r2)/n2)
