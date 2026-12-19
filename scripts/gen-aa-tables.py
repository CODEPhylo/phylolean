#!/usr/bin/env python3
"""Generate the amino-acid tables of PhyloLean/Spec/AminoAcid.lean from PAML's data files.

    python3 scripts/gen-aa-tables.py PAML_DAT_DIR > tables.lean

reads wag.dat, jones.dat and lg.dat (abacus-gene/paml, dat/), and prints each table exactly as natural
numbers in a fixed unit (10^-7 for WAG; 10^-6 for LG and JTT's frequencies; 1 for JTT's exchangeabilities, which are integers): the 190
exchangeabilities of the lower triangle, row by row, and the 20 frequencies, both in PAML's order
A R N D C Q E G H I L K M F P S T W Y V. The Lean file reorders them to A C D ... Y by definition.
"""
import os
import re
import sys
from decimal import Decimal

# (name, file, decimals of the exchangeabilities, decimals of the frequencies)
TABLES = (("wag", "wag.dat", 7, 7), ("jtt", "jones.dat", 0, 6), ("lg", "lg.dat", 6, 6))


def read(path):
    text = open(path, encoding="utf-8").read().split("//")[0]
    return re.findall(r"\d*\.?\d+", text)[:210]


def as_units(xs, digits):
    out = []
    for x in xs:
        v = Decimal(x) * (10 ** digits)
        if v != v.to_integral_value():
            sys.exit(f"{x} has more than {digits} decimals")
        out.append(int(v))
    return out


def lean_list(ns, per_line=10):
    rows = [", ".join(str(n) for n in ns[i:i + per_line]) for i in range(0, len(ns), per_line)]
    return "[\n    " + ",\n    ".join(rows) + "]"


def main():
    d = sys.argv[1]
    for name, f, digits, fdigits in TABLES:
        xs = read(os.path.join(d, f))
        if len(xs) != 210:
            sys.exit(f"{f}: {len(xs)} numbers, expected 210")
        ex, fr = as_units(xs[:190], digits), as_units(xs[190:], fdigits)
        unit = f"units of `10^-{digits}`" if digits else "whole numbers"
        print(f"/-- PAML's `{f}`: the 190 exchangeabilities of the lower triangle in {unit}, "
              f"row by row, in the order `A R N D … V`. -/")
        print(f"def {name}ExchTable : List ℕ := {lean_list(ex)}\n")
        print(f"/-- PAML's `{f}`: the 20 frequencies in units of `10^-{fdigits}`, in the order "
              f"`A R N D … V`. -/")
        print(f"def {name}FreqTable : List ℕ := {lean_list(fr)}\n")


if __name__ == "__main__":
    main()
