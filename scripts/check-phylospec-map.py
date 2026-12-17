"""Check phylolean's PhyloSpec mapping against PhyloSpec's component library.

Usage: python3 scripts/check-phylospec-map.py phylolean-map.json phylospec-core-component-library.json

phylolean-map.json is written by `lake exe phylospec-map`. For each tagged Lean definition the
check finds the PhyloSpec overload it gives a meaning to: the same component, every Lean argument
name an argument of the overload, every required argument of the overload present, and each Lean
argument type at least as strict as the PhyloSpec type. Then every distribution overload of the
library must be mapped or covered by the `unformalised` list. Exit status 1 on any failure.
"""
import json
import re
import sys

# The PhyloSpec types each Lean argument type is contained in, before closing under `extends`.
LEAN_IN = {
    "PositiveReal": {"PositiveReal"},
    "NonNegativeReal": {"NonNegativeReal"},
    "Probability": {"Probability"},
    "PosProbability": {"Probability", "PositiveReal"},   # (0, 1]
    "Turnover": {"Probability", "PositiveReal"},          # (0, 1)
    "FullTree": {"Tree"},
    "TimeTree": {"Tree"},
    "QMatrix": {"QMatrix"},
}


def base(t):
    return re.split(r"[<\s]", t.strip(), maxsplit=1)[0]


def main(map_path, lib_path):
    m = json.load(open(map_path))
    lib = json.load(open(lib_path))["componentLibrary"]
    parent = {t["name"]: base(t["extends"]) for t in lib["types"] if t.get("extends")}

    def supertypes(t):
        out = {t}
        while t in parent:
            t = parent[t]
            out.add(t)
        return out

    def lean_ok(lean_type, ps_type):
        name = base(lean_type.replace("PhyloLean.Spec.", ""))
        if name not in LEAN_IN:
            return False
        return any(base(ps_type) in supertypes(t) for t in LEAN_IN[name])

    dists = [g for g in lib["generators"] if g["namespace"].startswith("phylospec.distributions")]
    full = lambda g: g["namespace"] + "." + g["name"]
    failures = []
    mapped = {}

    for e in m["entries"]:
        names = e["arguments"] + e["data"]
        if len(e["argumentTypes"]) != len(e["arguments"]):
            failures.append(f"{e['lean']}: {len(e['arguments'])} argument names but "
                            f"{len(e['argumentTypes'])} argument types")
            continue
        found = None
        problems = []
        for i, g in enumerate(dists):
            if full(g) != e["component"]:
                continue
            args = {a["name"]: a for a in g["arguments"]}
            extra = [n for n in names if n not in args]
            missing = [a for a, v in args.items() if v["required"] and a not in names]
            loose = [f"{n}: {t} is not within {args[n]['type']}"
                     for n, t in zip(e["arguments"], e["argumentTypes"])
                     if n in args and not lean_ok(t, args[n]["type"])]
            if not extra and not missing and not loose:
                found = i
                break
            problems.append(f"overload ({', '.join(args)}): extra {extra}, missing {missing}, {loose}")
        if found is None:
            failures.append(f"{e['lean']} matches no overload of {e['component']}: " + "; ".join(problems))
            continue
        g = dists[found]
        omitted = [a["name"] for a in g["arguments"] if a["name"] not in names]
        mapped.setdefault(found, []).append((e, omitted))

    def covering(g):
        """The unformalised entries for the overload's component, the closest arguments first."""
        names = {a["name"] for a in g["arguments"]}
        us = [u for u in m["unformalised"]
              if u["component"] in (full(g), g["namespace"])]
        overlap = lambda u: len(names & {a.split(":")[0].strip() for a in u["arguments"]})
        return sorted(us, key=overlap, reverse=True)

    print(f"{'PhyloSpec overload':70} status")
    for i, g in enumerate(dists):
        sig = f"{g['name']}({', '.join(a['name'] for a in g['arguments'])})"
        if i in mapped:
            for e, omitted in mapped[i]:
                note = f"; fixes optional {', '.join(omitted)} at their defaults" if omitted else ""
                con = "; constraint across arguments" if e.get("constraint") else ""
                print(f"{sig:70} {e['lean'].split('.')[-1]} ({e['status']}{con}{note})")
        elif covering(g):
            print(f"{sig:70} unformalised: {covering(g)[0]['reason']}")
        else:
            print(f"{sig:70} MISSING: neither mapped nor listed as unformalised")
            failures.append(f"{full(g)} {sig} is neither mapped nor listed as unformalised")

    for f in failures:
        print("FAIL:", f, file=sys.stderr)
    n = sum(len(v) for v in mapped.values())
    print(f"\n{n} definitions map {len(mapped)} of {len(dists)} distribution overloads; "
          f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
