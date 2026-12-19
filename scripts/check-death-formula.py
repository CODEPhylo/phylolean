#!/usr/bin/env python3
"""Check the closed form of the pure-death transition probabilities (PopulationForward.lean).

`deathCoef j k i` is computed here by the same recursion as the Lean definition, in exact rational
arithmetic, and compared, coefficient by coefficient, with

  * Tavaré's (1984) closed form for the number of ancestral lineages of the coalescent,
      P(k -> j over t) = sum_{i=j}^{k} e^{-C(i,2) t} (2i-1)(-1)^{i-j} j_(i-1) k_[i]
                                       / (j! (i-j)! k_(i)),
    with a_(r) = a(a+1)...(a+r-1) and a_[r] = a(a-1)...(a-r+1);
  * conservation of probability: sum_{j=1}^{k} P(k -> j over t) = 1 for every t, so the
    coefficients of e^{-C(i,2) t} summed over j are 1 for i = 1 and 0 for i >= 2.

Exit status 0 when every coefficient agrees exactly.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

KMAX = 25


def rate(i):
    return Fraction(comb(i, 2))


@lru_cache(maxsize=None)
def death_coef(j, k, i):
    """The Lean recursion `deathCoef j k i`, for j >= 1."""
    if k < j:
        return Fraction(0)
    if k == j:
        return Fraction(1 if i == j else 0)
    r = rate(k)
    if i < k:
        return r / (r - rate(i)) * death_coef(j, k - 1, i)
    if i == k:
        return -sum(r / (r - rate(l)) * death_coef(j, k - 1, l) for l in range(k))
    return Fraction(0)


def rising(a, r):
    out = 1
    for m in range(r):
        out *= a + m
    return out


def falling(a, r):
    out = 1
    for m in range(r):
        out *= a - m
    return out


def tavare(j, k, i):
    if not j <= i <= k:
        return Fraction(0)
    return Fraction((2 * i - 1) * (-1) ** (i - j) * rising(j, i - 1) * falling(k, i),
                    factorial(j) * factorial(i - j) * rising(k, i))


def main():
    bad = 0
    checked = 0
    for k in range(1, KMAX + 1):
        for j in range(1, k + 1):
            for i in range(k + 1):
                checked += 1
                if death_coef(j, k, i) != tavare(j, k, i):
                    bad += 1
                    print(f"FAIL Tavaré k={k} j={j} i={i}: {death_coef(j, k, i)} vs {tavare(j, k, i)}")
        for i in range(k + 1):
            checked += 1
            total = sum(death_coef(j, k, i) for j in range(1, k + 1))
            if total != (1 if i == 1 else 0):
                bad += 1
                print(f"FAIL conservation k={k} i={i}: {total}")
    print(f"{checked - bad} of {checked} coefficients agree (k <= {KMAX}, exact)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
