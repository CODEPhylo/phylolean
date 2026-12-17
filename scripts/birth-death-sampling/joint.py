"""Forward simulation of the birth-death-sampling process against the density of
PhyloLean/BirthDeath/Sampling.lean (bdsMeasure), with lam, mu, psi, rho, T = 1.2, 0.5, 0.4, 0.6, 1.5.

Checks P(one sample), P(two samples) and E[node height | two samples].
Usage: python3 joint.py [runs]   (default 400000)
"""
import math, random, sys
lam, mu, psi, rho, T = 1.2, 0.5, 0.4, 0.6, 1.5
c1 = math.sqrt((lam-mu-psi)**2 + 4*lam*psi); c2 = -(lam-mu-2*lam*rho-psi)/c1
B = lambda t: math.exp(-c1*t/2)*(1-c2) + math.exp(c1*t/2)*(1+c2)
g = lambda t: 1/B(t)**2

def simulate(rng):
    # lineages as heights counting down from T to 0; returns list of (sample height, parent-node chain) -> track tree
    # represent each lineage by id; record births with ids to reconstruct node of two samples
    samples = []          # (height, lineage path tuple)
    stack = [(T, ())]     # (current height, path of birth choices)
    rate = lam + mu + psi
    events = 0
    while stack:
        h, path = stack.pop()
        while True:
            h -= rng.expovariate(rate)
            events += 1
            if events > 20000: return None
            if h <= 0:
                if rng.random() < rho: samples.append((0.0, path))
                break
            u = rng.random() * rate
            if u < lam:
                stack.append((h, path + ((h, 1),)))
                path = path + ((h, 0),)
            elif u < lam + mu:
                break
            else:
                samples.append((h, path)); break
    return samples

def mrca(p, q):
    for a, b in zip(p, q):
        if a != b: return a[0]
    raise ValueError

rng = random.Random(1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400000
n1 = n2 = 0; x2 = []
for _ in range(N):
    s = simulate(rng)
    if s is None: continue
    if len(s) == 1: n1 += 1
    elif len(s) == 2:
        n2 += 1; x2.append(mrca(s[0][1], s[1][1]))

# predictions from the density: tip measure h(s) = psi/g(s) ds on (0, x) plus 4 rho at s = 0
def integ(f, a, b, m=4000):
    hh = (b-a)/m; return sum(f(a+(i+0.5)*hh) for i in range(m))*hh
Q = lambda x: g(x)*(4*rho + psi*integ(lambda s: 1/g(s), 0, x, 400))   # P(exactly one sample) from a lineage at x
P1 = Q(T)
P2 = integ(lambda x: g(T)*lam*g(x)*(Q(x)/g(x))**2, 0, T, 600)
Ex2 = integ(lambda x: x*g(T)*lam*g(x)*(Q(x)/g(x))**2, 0, T, 600)/P2
se = lambda p: math.sqrt(p*(1-p)/N)
print(f"P(N=1): sim {n1/N:.4f} ± {se(n1/N):.4f}   formula {P1:.4f}")
print(f"P(N=2): sim {n2/N:.4f} ± {se(n2/N):.4f}   formula {P2:.4f}")
m = sum(x2)/len(x2); sd = math.sqrt(sum((v-m)**2 for v in x2)/len(x2))/math.sqrt(len(x2))
print(f"E[node height | N=2]: sim {m:.4f} ± {sd:.4f}   formula {Ex2:.4f}")
