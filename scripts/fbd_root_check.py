#!/usr/bin/env python3
"""Numerical check of law (A) of the fossilized birth-death process conditioned on the root age
(CODEPhylo/phylolean#20) against BEAST's SABirthDeathModel (CompEvol/sampled-ancestors).

Two densities of a sampled-ancestor tree whose root is a bifurcation at age R are compared.

* `beast_log_density`: a line-by-line port of `SABirthDeathModel.calculateLogP` with
  `conditionOnRoot = true`, and `conditionOnSampling` or `conditionOnRhoSampling`.

* `lean_log_density`: the density of law (A) as stated in Lean. It is REIMPLEMENTED here from the
  Lean statements, not exported from Lean:

      f = 2^(n-1)/n! * g(R)^2 * prod_{a in A} psi (1-r)/2 * prod_{i not in A} saTip(d_i)
            * prod_{branching j below the root} lam g(x_j)  /  (1 - p0(R))^2,

  with `orientConst = 2^(n-1)/n!` (BirthDeath/Forward/Conditional.lean), `saTaxa`, `saTip`
  (BirthDeath/SampledAncestors.lean), `saRootH`, `saRootDens`
  (BirthDeath/SampledAncestorsRootAge.lean), `bdsC1`, `bdsC2`, `bdsB`, `bdsB'`, `bdsP0`,
  `bdsG = 1/B^2` (BirthDeath/SamplingFunctions.lean), and, for the conditioning on a sample at
  the present on each side of the root, `(1 - bdsrPHat0(R))^2` in place of `(1 - p0(R))^2`
  (`bdsrPHat0`, `bdsrLaw_prod_extant`, BirthDeath/Forward/ExtantSA.lean).

Checks (exit status 1 if any fails):

1. conditionOnSampling: for each tree, log f_BEAST - log f_Lean is the same number for all
   parameter values (lam, mu, psi, rho, r), r = 0, 0 < r < 1 and r = 1.
2. conditionOnRhoSampling at r = 0: the same.
3. conditionOnRhoSampling at r > 0: BEAST's `oneMinusP0Hat` omits psi and r; the difference is
   then not constant, and becomes constant again when `oneMinusP0Hat` is replaced by
   1 - bdsrPHat0.
4. p-hat-0: `oneMinusP0Hat` = 1 - bdsrPHat0 at r = 0; they differ for r > 0, and an RK4
   integration of the first-step equation and a simulation of the process agree with bdsrPHat0.
"""

import math
import random
import sys

TOL = 1e-9

# --------------------------------------------------------------------------------------------
# Trees.  ("tip", height) | ("sa", height, child) | ("node", height, left, right).
# ("sa", h, child) is a sampled ancestor at height h on the lineage above `child`: in BEAST a
# "fake" node at h with a direct-ancestor leaf (zero branch) and `child`.
# --------------------------------------------------------------------------------------------


def tip(h):
    return ("tip", h)


def sa(h, child):
    return ("sa", h, child)


def node(h, left, right):
    return ("node", h, left, right)


TREES = [
    ("n=2, two extant tips", node(1.0, tip(0.0), tip(0.0))),
    ("n=2, one fossil tip", node(1.3, tip(0.0), tip(0.4))),
    ("n=3, one sampled ancestor", node(2.0, sa(0.7, tip(0.0)), tip(0.0))),
    ("n=3, fossil tip, no ancestor", node(2.0, node(0.9, tip(0.0), tip(0.3)), tip(0.0))),
    ("n=4, balanced, extant only", node(3.0, node(1.1, tip(0.0), tip(0.0)),
                                        node(2.2, tip(0.0), tip(0.0)))),
    ("n=4, ancestor above a cherry", node(2.5, sa(1.6, node(0.8, tip(0.0), tip(0.2))), tip(1.0))),
    ("n=5, two ancestors on one lineage", node(3.1, sa(2.0, sa(1.2, tip(0.0))),
                                               node(1.5, tip(0.0), tip(0.6)))),
    ("n=7, ancestors and fossil tips", node(4.0,
                                            node(2.7, sa(1.9, tip(0.5)), tip(0.0)),
                                            sa(3.2, node(1.4, tip(0.0), sa(0.9, tip(0.0)))))),
    ("n=6, caterpillar, no ancestor", node(5.0, node(4.0, node(3.0, node(2.0, node(1.0,
                                           tip(0.0), tip(0.0)), tip(0.5)), tip(0.0)), tip(1.5)),
                                           tip(0.0))),
]


def summarize(t):
    """(tip heights not ancestors, ancestor heights, branching heights), in any order."""
    tips, ancs, branch = [], [], []

    def go(u):
        if u[0] == "tip":
            tips.append(u[1])
        elif u[0] == "sa":
            ancs.append(u[1])
            go(u[2])
        else:
            branch.append(u[1])
            go(u[2])
            go(u[3])

    go(t)
    return tips, ancs, branch


# --------------------------------------------------------------------------------------------
# BEAST: SABirthDeathModel, ported.  Line numbers are those of SABirthDeathModel.java.
# --------------------------------------------------------------------------------------------


class Beast:
    def __init__(self, lam, mu, psi, rho, r):
        # updateParameters(), lines 338-361
        self.lam, self.mu, self.psi, self.rho, self.r = lam, mu, psi, rho, r
        self.c1 = math.sqrt((lam - mu - psi) * (lam - mu - psi) + 4 * lam * psi)   # line 354
        self.c2 = -(lam - mu - 2 * lam * rho - psi) / self.c1                      # line 355

    def p0(self, t):
        c1, c2 = self.c1, self.c2
        return (self.lam + self.mu + self.psi
                - c1 * ((1 + c2) - math.exp(-c1 * t) * (1 - c2))
                / ((1 + c2) + math.exp(-c1 * t) * (1 - c2))) / (2 * self.lam)

    def p0s(self, t):                                                              # lines 258-261
        return self.r + (1 - self.r) * self.p0(t)

    def one_minus_p0(self, t):                                                     # lines 268-270
        return 1 - self.p0(t)

    def one_minus_p0_hat(self, t):                                                 # lines 276-278
        lam, mu, rho = self.lam, self.mu, self.rho
        return rho * (lam - mu) / (lam * rho + (lam * (1 - rho) - mu) * math.exp((mu - lam) * t))

    def q(self, t):                                                                # lines 288-290
        c1, c2 = self.c1, self.c2
        return (math.exp(c1 * t) * (1 + c2) * (1 + c2) + math.exp(-c1 * t) * (1 - c2) * (1 - c2)
                + 2 * (1 - c2 * c2))


def beast_log_density(tree, lam, mu, psi, rho, r, condition_on_sampling, condition_on_rho,
                      one_minus_p0_hat=None):
    """calculateLogP (lines 364-466) with conditionOnRoot = true and no taxon input.
    `one_minus_p0_hat` replaces BEAST's oneMinusP0Hat when given (used for check 3)."""
    b = Beast(lam, mu, psi, rho, r)
    hat = one_minus_p0_hat if one_minus_p0_hat is not None else b.one_minus_p0_hat
    tips, ancs, branch = summarize(tree)
    leaf_count = len(tips) + len(ancs)            # tree.getLeafNodeCount()
    direct_ancestors = len(ancs)                  # tree.getDirectAncestorNodeCount()
    x1 = tree[1]                                  # line 399: height of the root
    if r == 1 and direct_ancestors > 0:           # line 401
        return -math.inf
    if tree[0] != "node":                         # lines 409-412: the root is not a fake node
        return -math.inf
    logp = -math.log(b.q(x1))                     # line 414
    if condition_on_sampling:                     # line 420 (conditionOnRoot branch)
        logp -= math.log(lam * b.one_minus_p0(x1) * b.one_minus_p0(x1))
    if condition_on_rho:                          # line 434 (conditionOnRoot branch)
        logp -= math.log(lam * hat(x1) * hat(x1))
    internal_node_count = leaf_count - direct_ancestors - 1       # line 440
    logp += internal_node_count * math.log(2)                     # line 442
    for h in tips:                                # lines 445-452: leaves that are not ancestors
        if h > 0.000000000005 or rho == 0.0:
            logp += math.log(psi) + math.log(b.q(h)) + math.log(b.p0s(h))         # line 448
        else:
            logp += math.log(4 * rho)                                              # line 450
    for _ in ancs:                                # lines 454-459: fake nodes
        logp += math.log(psi) + math.log(1 - r)                                    # line 459
    for h in branch:                              # line 461: the other internal nodes, root included
        logp += math.log(lam) - math.log(b.q(h))
    return logp


# --------------------------------------------------------------------------------------------
# Lean: reimplemented from the definitions.
# --------------------------------------------------------------------------------------------


def bdsC1(lam, mu, psi):
    return math.sqrt((lam - mu - psi) ** 2 + 4 * lam * psi)


def bdsC2(lam, mu, psi, rho):
    return -(lam - mu - 2 * lam * rho - psi) / bdsC1(lam, mu, psi)


def bdsB(lam, mu, psi, rho, t):
    c1, c2 = bdsC1(lam, mu, psi), bdsC2(lam, mu, psi, rho)
    return math.exp(-(c1 * t / 2)) * (1 - c2) + math.exp(c1 * t / 2) * (1 + c2)


def bdsBprime(lam, mu, psi, rho, t):
    c1, c2 = bdsC1(lam, mu, psi), bdsC2(lam, mu, psi, rho)
    return c1 / 2 * (math.exp(c1 * t / 2) * (1 + c2) - math.exp(-(c1 * t / 2)) * (1 - c2))


def bdsP0(lam, mu, psi, rho, t):
    return (lam + mu + psi
            - 2 * (bdsBprime(lam, mu, psi, rho, t) / bdsB(lam, mu, psi, rho, t))) / (2 * lam)


def bdsG(lam, mu, psi, rho, t):
    return 1 / bdsB(lam, mu, psi, rho, t) ** 2


def saTip(lam, mu, psi, rho, r, y):
    if y == 0:
        return 4 * rho
    return psi * (r + (1 - r) * bdsP0(lam, mu, psi, rho, y)) / bdsG(lam, mu, psi, rho, y)


def bdsrPHat0(lam, mu, psi, rho, r, t):
    d = lam - (mu + r * psi)
    if d == 0:
        return 1 - rho / (1 + lam * rho * t)
    return 1 - rho * d / (lam * rho + (lam * (1 - rho) - (mu + r * psi)) * math.exp(-(d * t)))


def lean_log_density(tree, lam, mu, psi, rho, r, extant):
    """log of orientConst * g(R)^2 * (density of saRootMeasure) / normaliser."""
    tips, ancs, branch = summarize(tree)
    n = len(tips) + len(ancs)
    R = tree[1]
    below = sorted(branch)[:-1]                     # the branching vertices below the root
    assert max(branch) == R
    logf = (n - 1) * math.log(2) - math.lgamma(n + 1)                 # orientConst
    logf += 2 * math.log(bdsG(lam, mu, psi, rho, R))                  # g(R)^2
    for _ in ancs:                                                    # saTaxa, ancestors
        logf += math.log(psi * (1 - r) / 2) if r < 1 else -math.inf
    for y in tips:                                                    # saTaxa, tips
        logf += math.log(saTip(lam, mu, psi, rho, r, y))
    for x in below:                                                   # saRootH
        logf += math.log(lam * bdsG(lam, mu, psi, rho, x))
    if extant:
        logf -= 2 * math.log(1 - bdsrPHat0(lam, mu, psi, rho, r, R))
    else:
        logf -= 2 * math.log(1 - bdsP0(lam, mu, psi, rho, R))
    return logf


# --------------------------------------------------------------------------------------------
# p-hat-0 by two independent routes
# --------------------------------------------------------------------------------------------


def phat0_rk4(lam, mu, psi, rho, r, t, steps=4000):
    """P' = lam P^2 + (psi (1-r) - (lam+mu+psi)) P + mu + r psi, P(0) = 1 - rho: the derivative
    of the first-step equation `bdsrExtantNone_eq`."""
    def f(p):
        return lam * p * p + (psi * (1 - r) - (lam + mu + psi)) * p + mu + r * psi
    p, h = 1 - rho, t / steps
    for _ in range(steps):
        k1 = f(p)
        k2 = f(p + h / 2 * k1)
        k3 = f(p + h / 2 * k2)
        k4 = f(p + h * k3)
        p += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return p


def phat0_simulate(lam, mu, psi, rho, r, t, reps, rng):
    """Simulate the process from one lineage for time t: each lineage gives birth at rate lam,
    dies at rate mu, is sampled at rate psi and then removed with probability r.  Returns the
    mean and standard error of (1 - rho)^N, N the number of lineages at the present."""
    tot = tot2 = 0.0
    for _ in range(reps):
        n, s = 1, 0.0
        while n > 0:
            s += rng.expovariate(n * (lam + mu + psi))
            if s >= t:
                break
            u = rng.random() * (lam + mu + psi)
            if u < lam:
                n += 1
            elif u < lam + mu:
                n -= 1
            elif rng.random() < r:
                n -= 1
        v = (1 - rho) ** n
        tot += v
        tot2 += v * v
    mean = tot / reps
    return mean, math.sqrt(max(tot2 / reps - mean * mean, 0.0) / reps)


# --------------------------------------------------------------------------------------------


def draws(rng, rs, count):
    out = []
    for r in rs:
        for _ in range(count):
            lam = rng.uniform(0.3, 3.0)
            mu = rng.uniform(0.05, 2.5)
            psi = rng.uniform(0.05, 2.0)
            rho = rng.uniform(0.05, 1.0)
            if abs(lam - mu) < 0.05 or abs(lam - mu - r * psi) < 0.05:
                continue                      # BEAST's oneMinusP0Hat is 0/0 at lam = mu
            out.append((lam, mu, psi, rho, r))
    return out


def spread(tree, params, **kw):
    diffs = []
    for (lam, mu, psi, rho, r) in params:
        if r == 1 and summarize(tree)[1]:
            continue                          # both densities are 0 with ancestors at r = 1
        b = beast_log_density(tree, lam, mu, psi, rho, r, kw["cs"], kw["cr"],
                              kw.get("hat") and (lambda t: 1 - bdsrPHat0(lam, mu, psi, rho, r, t)))
        l = lean_log_density(tree, lam, mu, psi, rho, r, kw["cr"])
        diffs.append(b - l)
    return min(diffs), max(diffs), len(diffs)


def main():
    rng = random.Random(20)
    ok = True
    all_r = draws(rng, [0.0, 0.25, 0.6, 0.9, 1.0], 40)
    r0 = [p for p in all_r if p[4] == 0.0]
    rpos = [p for p in all_r if p[4] > 0.0]

    print("1. conditionOnRoot + conditionOnSampling, r in {0, 0.25, 0.6, 0.9, 1}")
    print("   log f_BEAST - log f_Lean, with f_Lean including orientConst = 2^(n-1)/n!")
    for name, t in TREES:
        tips, ancs, branch = summarize(t)
        n, k = len(tips) + len(ancs), len(ancs)
        lo, hi, cnt = spread(t, all_r, cs=True, cr=False)
        want = math.lgamma(n + 1)
        good = hi - lo < TOL and abs(lo - want) < TOL
        ok &= good
        print(f"   {name:36s} n={n} k={k} internal={n - k - 1}: const = {lo:.12f}"
              f" (spread {hi - lo:.1e}, {cnt} draws)  log n! = {want:.12f}  {'ok' if good else 'FAIL'}")
    print("   => the constant is log n!: BEAST's density is that of the tree with its n samples")
    print("      distinguishable (no 1/n!), Lean's is for a uniformly random labelling.  The")
    print("      orientation factor agrees: BEAST's 2^(n-k-1) (log 2 per branching node) is Lean's")
    print("      2^(n-1) of orientConst times the 1/2 of each of the k ancestors in saTaxa.  Against")
    print("      g(R)^2 * saRootMeasure / (1-p0)^2 alone (no orientConst) the constant is (n-1) log 2.")
    print("      BEAST's lam / lam: -log q(R) + [log lam - log q(R)] - log(lam (1-p0)^2) = log(g(R)^2/(1-p0)^2).")

    print("2. conditionOnRoot + conditionOnRhoSampling, r = 0")
    for name, t in TREES:
        n = len(summarize(t)[0]) + len(summarize(t)[1])
        lo, hi, cnt = spread(t, r0, cs=False, cr=True)
        good = hi - lo < TOL and abs(lo - math.lgamma(n + 1)) < TOL
        ok &= good
        print(f"   {name:36s} const = {lo:.12f} (spread {hi - lo:.1e}, {cnt} draws)"
              f"  {'ok' if good else 'FAIL'}")

    print("3. conditionOnRoot + conditionOnRhoSampling, r > 0")
    for name, t in TREES:
        n = len(summarize(t)[0]) + len(summarize(t)[1])
        lo, hi, cnt = spread(t, rpos, cs=False, cr=True)
        lo2, hi2, _ = spread(t, rpos, cs=False, cr=True, hat=True)
        bug = hi - lo > 1e-3
        fixed = hi2 - lo2 < TOL and abs(lo2 - math.lgamma(n + 1)) < TOL
        ok &= bug and fixed
        print(f"   {name:36s} BEAST oneMinusP0Hat: diff in [{lo:.4f}, {hi:.4f}] (not constant: "
              f"{'as claimed' if bug else 'UNEXPECTED'}); with 1 - bdsrPHat0: const = {lo2:.12f}"
              f" (spread {hi2 - lo2:.1e}) {'ok' if fixed else 'FAIL'}")

    print("4. p-hat-0: BEAST oneMinusP0Hat vs 1 - bdsrPHat0 (Lean), RK4 and simulation")
    worst0 = 0.0
    for (lam, mu, psi, rho, r) in r0:
        for t in (0.3, 1.0, 2.5, 6.0):
            worst0 = max(worst0, abs(Beast(lam, mu, psi, rho, r).one_minus_p0_hat(t)
                                     - (1 - bdsrPHat0(lam, mu, psi, rho, r, t))))
    good = worst0 < TOL
    ok &= good
    print(f"   r = 0: max |oneMinusP0Hat - (1 - bdsrPHat0)| over {4 * len(r0)} points = {worst0:.2e}"
          f"  {'ok' if good else 'FAIL'}")
    worst_rk = 0.0
    for (lam, mu, psi, rho, r) in all_r:
        for t in (0.3, 1.0, 2.5):
            worst_rk = max(worst_rk, abs(phat0_rk4(lam, mu, psi, rho, r, t)
                                         - bdsrPHat0(lam, mu, psi, rho, r, t)))
    good = worst_rk < 1e-8
    ok &= good
    print(f"   all r: max |RK4 of the first-step equation - bdsrPHat0| = {worst_rk:.2e}"
          f"  {'ok' if good else 'FAIL'}")
    print("   r > 0, 1 - p-hat-0 at height t (simulation: 200000 runs, mean +- s.e.):")
    print("     lam   mu    psi   rho   r     t     BEAST      Lean       RK4        simulation")
    for (lam, mu, psi, rho, r, t) in [(1.5, 0.5, 1.0, 0.5, 0.5, 2.0), (1.0, 0.3, 2.0, 0.8, 1.0, 1.5),
                                      (2.0, 1.0, 0.5, 0.3, 0.25, 1.0), (1.2, 0.2, 1.5, 0.6, 0.9, 3.0)]:
        be = Beast(lam, mu, psi, rho, r).one_minus_p0_hat(t)
        le = 1 - bdsrPHat0(lam, mu, psi, rho, r, t)
        rk = 1 - phat0_rk4(lam, mu, psi, rho, r, t)
        m, se = phat0_simulate(lam, mu, psi, rho, r, t, 200000, rng)
        sim = 1 - m
        lean_ok = abs(sim - le) < 4 * se
        beast_off = abs(sim - be) > 4 * se
        ok &= lean_ok and beast_off
        print(f"     {lam:<5} {mu:<5} {psi:<5} {rho:<5} {r:<5} {t:<5} {be:.6f}   {le:.6f}   {rk:.6f}"
              f"   {sim:.6f} +- {se:.6f}  Lean {'ok' if lean_ok else 'FAIL'},"
              f" BEAST {'off by %.1f s.e.' % (abs(sim - be) / se) if beast_off else 'NOT REJECTED'}")
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
