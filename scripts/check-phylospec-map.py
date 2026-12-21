"""Check phylolean's PhyloSpec mapping against PhyloSpec's component library.

Usage: python3 scripts/check-phylospec-map.py phylolean-map.json phylospec-core-component-library.json

phylolean-map.json is written by `lake exe phylospec-map`. For each tagged Lean definition the
check finds the PhyloSpec overload it gives a meaning to: the same component, every Lean argument
name an argument of the overload, every required argument of the overload present, and each Lean
argument type of the same kind as the PhyloSpec type (a number, a vector of numbers, a tree, ...).
An argument whose value is a nested generator (`argumentTypes` holds `{component, arguments,
argumentTypes}` in its place) is matched the same way against the generator's overloads, and the
generator's type must be within the argument's type. A data argument that the map gives a Lean type
(`dataTypes`: an index of the binding, as the weights and the mean of `weightedDirichlet`) is
matched and compared like a random argument. Of several overloads that match, the one whose types
the Lean types equal by name at the most arguments is taken. Then every distribution overload of the
library, and every generator of the type of a nested argument, must be mapped or covered by the
`unformalised` list.

**Domains.** For each mapped definition the check then compares two domains over the leaf
arguments (nested generators' arguments included):
  PhyloSpec: each argument in its PhyloSpec type, and the `constraints` of the overload and of its
             nested generators;
  Lean:      each argument in its Lean type, the vector lengths that the Lean types fix (`Fin k`,
             `Fin (k + 1)`), and the definition's constraint (`constraintData`).
Each domain is a conjunction of atoms. A point in the PhyloSpec domain that violates a Lean atom is
a PhyloSpec model with no formal meaning: FAIL (NARROWER). A point in the Lean domain that violates
a PhyloSpec atom is a domain PhyloSpec restricts more than the mathematics needs: a finding (WIDER),
not a failure. The first counterexample point is reported for each atom.

THIS IS BOUNDARY TESTING OF CONSTRAINT CONTAINMENT, NOT A PROOF. The points are the products of
test values per argument: 0, ±1e-6, ±1, 1±1e-6, 2, ±1e6, every constant of either side's constraints
and that constant ±1e-6, so that equalities and near-equalities between arguments and with the
constants are exercised; vectors of lengths 0 to 3 that are increasing, constant, decreasing, or
hold a zero or a negative entry. A containment that fails only between test points is missed.

Further findings, not failures: UNCHECKED (a constraint outside the grammar either side
understands, e.g. one over the data), ABSENT (a PhyloSpec constraint naming an argument the mapped
overload omits, or a data argument), ACCEPTED (a NARROWER point that the map's `accepted` list
excludes on purpose, with the reason). An `accepted` entry that matches no NARROWER finding is a
failure (STALE), so the list cannot outlive the narrowing it excuses. Exit status 1 on any failure.
"""
import math
import itertools
import json
import re
import sys

# The PhyloSpec types each opaque (non-numeric) Lean argument type is contained in.
LEAN_IN = {
    "FullTree": {"Tree"},
    "TimeTree": {"Tree"},
    "QMatrix": {"QMatrix"},
    "Simplex": {"Simplex"},
    "CovMatrix": {"Matrix"},
}

# The numeric Lean types, as sets of reals.
LEAN_DOM = {
    "ℝ": lambda x: True,
    "PositiveReal": lambda x: x > 0,
    "NonNegativeReal": lambda x: x >= 0,
    "Probability": lambda x: 0 <= x <= 1,
    "PosProbability": lambda x: 0 < x <= 1,
    "Turnover": lambda x: 0 <= x < 1,
    "PosTurnover": lambda x: 0 < x < 1,
    "PositiveInteger": lambda x: float(x).is_integer() and x > 0,
    "ℕ": lambda x: float(x).is_integer() and x >= 0,
    "ℤ": lambda x: float(x).is_integer(),
}

# The numeric PhyloSpec types, as sets of reals; a type that extends one of these (Rate, Age, ...)
# is taken to be that set.
PS_DOM = {
    "Real": lambda x: True,
    "NonNegativeReal": lambda x: x >= 0,
    "PositiveReal": lambda x: x > 0,
    "Probability": lambda x: 0 <= x <= 1,
    "Integer": lambda x: float(x).is_integer(),
    "NonNegativeInteger": lambda x: float(x).is_integer() and x >= 0,
    "PositiveInteger": lambda x: float(x).is_integer() and x > 0,
}

EPS = 1e-6
# simple values first, so that the first counterexample found is a readable one
CORE = [1.0, 0.0, -1.0, 2.0, 1e6, -1e6, EPS, -EPS, 1 - EPS, 1 + EPS]
VECTORS = list(dict.fromkeys(tuple(v[:n]) for n in range(4) for v in
                             ([1, 2, 3], [1, 1, 1], [3, 2, 1], [0, 1, 2], [-1, 1, 2], [1, 2, 0])))
PS_OPS = {"equals": lambda x, y: x == y, "notEquals": lambda x, y: x != y,
          "lessThan": lambda x, y: x < y, "lessThanOrEqual": lambda x, y: x <= y,
          "greaterThan": lambda x, y: x > y, "greaterThanOrEqual": lambda x, y: x >= y}
LEAN_OPS = {"le": lambda x, y: x <= y, "lt": lambda x, y: x < y, "eq": lambda x, y: x == y,
            "ne": lambda x, y: x != y}
OP_SYM = {"le": "≤", "lt": "<", "eq": "=", "ne": "≠", "equals": "=", "notEquals": "≠",
          "lessThan": "<", "lessThanOrEqual": "≤", "greaterThan": ">", "greaterThanOrEqual": "≥"}


def base(t):
    return re.split(r"[<\s]", t.strip(), maxsplit=1)[0]


def fin_elem(lean_type):
    """`Fin n → T` (a vector of length n): T, else None."""
    m = re.match(r"^Fin\s+(\([^()]*\)|\S+)\s*→\s*(.+)$", lean_type.strip())
    return m.group(2) if m else None


def fin_len(lean_type):
    """The length of `Fin n → T` as (variable or None, offset): `Fin (k + 1)` is ("k", 1)."""
    m = re.match(r"^Fin\s+(\([^()]*\)|\S+)", lean_type.strip())
    n = m.group(1).strip("()").replace(" ", "")
    if n.isdigit():
        return None, int(n)
    v = re.match(r"^([A-Za-z_][\w']*)(?:\+(\d+))?$", n)
    return (v.group(1), int(v.group(2) or 0)) if v else (n, 0)


def show(x):
    if isinstance(x, tuple):
        return "[" + ", ".join(show(y) for y in x) + "]"
    if isinstance(x, float) and x.is_integer():
        return str(int(x))
    return repr(x) if not isinstance(x, float) else f"{x:g}" if abs(x) >= 1e-3 or x == 0 else f"{x:.0e}"


def lean_terms(c, out):
    """The constants and argument paths of a Lean constraint."""
    if isinstance(c, dict):
        if "const" in c:
            out.add(("const", c["const"]))
        for v in c.values():
            lean_terms(v, out)
    elif isinstance(c, list):
        for v in c:
            lean_terms(v, out)
    return out


def lean_eval(c, pt):
    op = c["op"]
    if op == "and":
        return all(lean_eval(x, pt) for x in c["args"])
    if op == "or":
        return any(lean_eval(x, pt) for x in c["args"])
    if op == "not":
        return not lean_eval(c["args"][0], pt)
    if op == "strictMono":
        v = pt[c["arg"]]
        return all(a < b for a, b in zip(v, v[1:]))
    term = lambda t: t["const"] if "const" in t else pt[t["arg"]]
    return LEAN_OPS[op](term(c["lhs"]), term(c["rhs"]))


def lean_show(c):
    op = c["op"]
    if op in ("and", "or"):
        return "(" + f" {'∧' if op == 'and' else '∨'} ".join(lean_show(x) for x in c["args"]) + ")"
    if op == "not":
        return "¬" + lean_show(c["args"][0])
    if op == "strictMono":
        return f"StrictMono {c['arg']}"
    term = lambda t: show(t["const"]) if "const" in t else t["arg"]
    return f"{term(c['lhs'])} {OP_SYM[op]} {term(c['rhs'])}"


# the PhyloSpec type a Lean value type stands for, to instantiate a type parameter
LEAN_PS = {"ℝ": "Real", "PositiveReal": "PositiveReal", "NonNegativeReal": "NonNegativeReal",
           "Probability": "Probability", "ℕ": "NonNegativeInteger", "ℤ": "Integer",
           "PositiveInteger": "PositiveInteger"}


def vector_elem(ps_type):
    """`Vector<T>`: T, else None."""
    m = re.match(r"^Vector<(.+)>$", ps_type.strip())
    return m.group(1) if m else None


def main(map_path, lib_path, json_out=None):
    m = json.load(open(map_path))
    lib = json.load(open(lib_path))["componentLibrary"]
    # deliberate narrowings (PhyloSpecMap.lean's `accepted`): reported as findings, not failures
    accepted = {(x["lean"], x["atom"]): x["reason"] for x in m.get("accepted", [])}
    used = set()
    parent = {t["name"]: base(t["extends"]) for t in lib["types"] if t.get("extends")}

    def supertypes(t):
        out = {t}
        while t in parent:
            t = parent[t]
            out.add(t)
        return out

    def ps_dom(ps_type):
        for t in [base(ps_type)] + sorted(supertypes(base(ps_type)) - {base(ps_type)}):
            if t in PS_DOM:
                return t
        return None

    def compatible(lean_type, ps_type):
        """The Lean and PhyloSpec types are of the same kind, so their domains can be compared."""
        lean_type = lean_type.replace("PhyloLean.Spec.", "")
        le, pe = fin_elem(lean_type), vector_elem(ps_type)
        if le is not None or pe is not None:
            return le is not None and pe is not None and compatible(le, pe)
        name = base(lean_type)
        if name in LEAN_DOM:
            return ps_dom(ps_type) is not None
        return name in LEAN_IN and any(base(ps_type) in supertypes(t) for t in LEAN_IN[name])

    full = lambda g: g["namespace"] + "." + g["name"]
    dists = [g for g in lib["generators"] if g["namespace"].startswith("phylospec.distributions")]
    gens = lib["generators"]
    failures = []
    findings = []
    mapped = {}       # index in gens -> [(entry, omitted, notes)]
    nested_types = set()

    def exact(lean_type, ps_type):
        """The Lean type is the PhyloSpec type by name (element-wise for vectors)."""
        lean_type = lean_type.replace("PhyloLean.Spec.", "")
        le, pe = fin_elem(lean_type), vector_elem(ps_type)
        if le is not None and pe is not None:
            return exact(le, pe)
        return base(lean_type) == base(ps_type)

    def match(cands, names, types, data, where, prefix="", data_types=None):
        """The overload among `cands` that the arguments match, as (index, (omitted, dom)),
        `dom` the leaves `(path, Lean type, PhyloSpec type)`, the PhyloSpec constraints with
        `prefix`ed argument paths, and the paths of omitted arguments; or (None, problems). Nested
        generators are matched recursively, and recorded in `mapped`. A data argument with a Lean
        type (`data_types`, an index of the binding) is a leaf like a random argument. Of several
        matching overloads (`WeightedDirichlet` with real and with integer weights), the one whose
        types the Lean types equal by name at the most arguments; the first of those."""
        problems = []
        data_types = data_types or {}
        if len(types) != len(names):
            return None, [f"{len(names)} argument names but {len(types)} argument types"]
        typed = [n for n in data if n in data_types]
        names = names + typed
        types = types + [data_types[n] for n in typed]
        data = [n for n in data if n not in data_types]
        best = None
        for i, g in cands:
            args = {a["name"]: a for a in g["arguments"]}
            extra = [n for n in names + data if n not in args]
            missing = [a for a, v in args.items() if v["required"] and a not in names + data]
            loose, inner, leaves = [], [], []
            for n, t in zip(names, types):
                if n not in args:
                    continue
                pt = args[n]["type"]
                if isinstance(t, dict):
                    sub = [(j, h) for j, h in enumerate(gens) if full(h) == t["component"]]
                    if not sub:
                        loose.append(f"{n}: no generator {t['component']}")
                        continue
                    # a vector of generated values (`Vector<Distribution<T>>`, the components of a
                    # `Mixture`): the generator's arguments are vectors, one entry per value
                    ve = vector_elem(pt)
                    gt = ve if ve is not None else pt
                    arg_types = t["argumentTypes"]
                    if ve is not None:
                        arg_types = [fin_elem(a.replace("PhyloLean.Spec.", "")) if isinstance(a, str)
                                     else a for a in arg_types]
                        if any(a is None for a in arg_types):
                            loose.append(f"{n}: the arguments of {t['component']} are not vectors")
                            continue
                    if not any(base(gt) in supertypes(base(h["generatedType"])) for _, h in sub):
                        loose.append(f"{n}: {t['component']} does not generate {pt}")
                        continue
                    j, r = match(sub, t["arguments"], arg_types, [], where, f"{prefix}{n}.")
                    if j is None:
                        loose.append(f"{n}: {t['component'].split('.')[-1]} matches no overload: "
                                     + "; ".join(r))
                        continue
                    inner.append((j, t, r, gt))
                    continue
                if pt in (g.get("typeParameters") or []):
                    # a type parameter (`lower: T` of `Truncated`): the PhyloSpec type of the Lean one
                    pt = LEAN_PS.get(base(t.replace("PhyloLean.Spec.", "")), pt)
                if not compatible(t, pt):
                    loose.append(f"{n}: {t} is not of the kind of {pt}")
                leaves.append((prefix + n, t.replace("PhyloLean.Spec.", ""), pt))
            if not extra and not missing and not loose:
                omitted = [a for a in args if a not in names + data]
                dom = {"leaves": leaves,
                       "constraints": [(prefix, c) for c in g.get("constraints") or []],
                       "absent": [prefix + a for a in omitted],
                       "data": [prefix + a for a in data]}
                dom["indices"] = [prefix + n for n in typed]
                score = sum(exact(lt, pt) for _, lt, pt in leaves)
                if best is None or score > best[0]:
                    best = (score, i, omitted, dom, inner)
                continue
            problems.append(f"overload ({', '.join(args)}): extra {extra}, missing {missing}, {loose}")
        if best is None:
            return None, problems
        _, i, omitted, dom, inner = best
        for j, t, (om, d), pt in inner:
            nested_types.add(base(pt))
            mapped.setdefault(j, []).append(({**t, "lean": where, "status": None}, om, []))
            for k in dom:
                dom[k] = dom[k] + d.get(k, [])
        return i, (omitted, dom)

    def compare(e, dom):
        """Boundary-test the containment of the PhyloSpec and Lean domains of entry `e`: the
        notes for its row, and the failures and findings."""
        who = e["lean"]
        fails, finds = [], []
        leaves = dom["leaves"]
        paths = {p for p, _, _ in leaves}
        consts = set()
        lean_atoms, ps_atoms = [], []      # (description, predicate on a point)

        # PhyloSpec: types and constraints
        for p, lt, pt in leaves:
            pe = vector_elem(pt)
            if pe is not None and ps_dom(pe):
                f = PS_DOM[ps_dom(pe)]
                ps_atoms.append((f"{p} ∈ {pt}", lambda x, p=p, f=f: all(f(y) for y in x[p])))
            elif pe is None and ps_dom(pt):
                f = PS_DOM[ps_dom(pt)]
                ps_atoms.append((f"{p} ∈ {pt}", lambda x, p=p, f=f: f(x[p])))
        for prefix, c in dom["constraints"]:
            a, o = prefix + c["argument"], prefix + c["otherArgument"] if "otherArgument" in c else None
            desc = (f"{a}.{c['property']} {OP_SYM.get(c['operator'], c['operator'])} "
                    + (f"{o}.{c.get('otherProperty')}" if o else show(c.get("constant"))))
            refs = [r for r in (a, o) if r is not None and r not in paths]
            if refs:
                kinds = [f"{r} (data)" if r in dom["data"] else f"{r} (absent)" for r in refs]
                finds.append(f"ABSENT {who}: PhyloSpec constraint {desc} refers to an argument "
                             f"the mapped overload does not have as a random argument: "
                             f"{', '.join(kinds)}; not checked")
                continue
            # an argument of an opaque Lean type (a Simplex, a tree) has no test points
            testable = {p for p, lt, _ in leaves if fin_elem(lt) is not None or base(lt) in LEAN_DOM}
            opaque = [r for r in (a, o) if r is not None and r not in testable]
            if opaque:
                finds.append(f"UNCHECKED {who}: PhyloSpec constraint {desc} is on "
                             f"{', '.join(opaque)}, of a Lean type the test points do not cover")
                continue
            props = {"value", "num"}
            if c["operator"] not in PS_OPS or c["property"] not in props or (
                    o and c.get("otherProperty") not in props):
                finds.append(f"UNCHECKED {who}: PhyloSpec constraint {desc} is outside the grammar")
                continue
            if not o:
                consts.add(c["constant"])

            def val(x, arg, prop):
                return len(x[arg]) if prop == "num" else x[arg]
            ps_atoms.append((f"{desc} (PhyloSpec constraint)",
                             lambda x, a=a, o=o, c=c: PS_OPS[c["operator"]](
                                 val(x, a, c["property"]),
                                 val(x, o, c["otherProperty"]) if o else c["constant"])))

        # Lean: types, vector lengths, constraint
        lens = []
        for p, lt, pt in leaves:
            le = fin_elem(lt)
            if le is not None:
                # the length is fixed by the type whatever the elements
                lens.append((p, fin_len(lt)))
            if le is not None and base(le) in LEAN_DOM:
                f = LEAN_DOM[base(le)]
                lean_atoms.append((f"{p} : {lt}", lambda x, p=p, f=f: all(f(y) for y in x[p])))
            elif le is None and base(lt) in LEAN_DOM:
                f = LEAN_DOM[base(lt)]
                lean_atoms.append((f"{p} : {lt}", lambda x, p=p, f=f: f(x[p])))
        if lens:
            def lengths_ok(x):
                var = {}
                for p, (v, off) in lens:
                    n = len(x[p]) - off
                    if n < 0 or (v is None and n != 0) or (v is not None and var.setdefault(v, n) != n):
                        return False
                return True
            desc = ", ".join(f"len {p} = {v + ' + ' if v else ''}{off}".replace(" + 0", "")
                             for p, (v, off) in lens)
            lean_atoms.append((f"{desc} for some natural numbers (from the Lean types)", lengths_ok))
        cd = e.get("constraintData")
        if cd is not None and "unparsed" in cd:
            finds.append(f"UNCHECKED {who}: the Lean constraint {cd['unparsed']} is outside the grammar")
        elif cd is not None:
            consts |= {v for k, v in lean_terms(cd, set()) if k == "const"}
            for c in (cd["args"] if cd["op"] == "and" else [cd]):
                lean_atoms.append((f"{lean_show(c)} (Lean constraint)", lambda x, c=c: lean_eval(c, x)))

        # test points
        values = list(dict.fromkeys(CORE + [float(v) + d for v in sorted(consts)
                                             for d in (0, -EPS, EPS)]))
        axes = []
        for p, lt, pt in leaves:
            if fin_elem(lt) is not None:
                axes.append((p, VECTORS))
            elif base(lt) in LEAN_DOM:
                axes.append((p, values))
        names = [p for p, _ in axes]
        narrower, wider = {}, {}
        for vals in itertools.product(*[v for _, v in axes]):
            x = dict(zip(names, vals))
            in_ps = all(f(x) for _, f in ps_atoms)
            in_lean = all(f(x) for _, f in lean_atoms)
            if in_ps and not in_lean:
                for d, f in lean_atoms:
                    if d not in narrower and not f(x):
                        narrower[d] = x
            if in_lean and not in_ps:
                for d, f in ps_atoms:
                    if d not in wider and not f(x):
                        wider[d] = x
        pt_show = lambda x: "{" + ", ".join(f"{k} = {show(v)}" for k, v in x.items()) + "}"
        short = e["lean"].split(".")[-1]
        for d, x in narrower.items():
            msg = f"{who}: the Lean domain requires {d}, excluding the PhyloSpec-valid point {pt_show(x)}"
            if (short, d) in accepted:
                used.add((short, d))
                finds.append(f"ACCEPTED {msg}; {accepted[(short, d)]}")
            else:
                fails.append(f"NARROWER {msg}")
        for d, x in wider.items():
            finds.append(f"WIDER {who}: PhyloSpec requires {d}; the Lean domain also contains "
                         f"{pt_show(x)}")
        notes = []
        na = sum(1 for d in narrower if (short, d) in accepted)
        if len(narrower) > na:
            notes.append(f"{len(narrower) - na} NARROWER")
        if na:
            notes.append(f"{na} accepted narrowing{'s' if na > 1 else ''}")
        if wider:
            notes.append(f"{len(wider)} WIDER")
        return notes, fails, finds

    for e in m["entries"]:
        cands = [(i, g) for i, g in enumerate(gens) if full(g) == e["component"]
                 and g["namespace"].startswith("phylospec.distributions")]
        i, r = match(cands, e["arguments"], e["argumentTypes"], e["data"], e["lean"],
                     data_types=e.get("dataTypes"))
        if i is None:
            failures.append(f"{e['lean']} matches no overload of {e['component']}: " + "; ".join(r))
            continue
        omitted, dom = r
        notes, fs, ns = compare(e, dom)
        failures += fs
        findings += ns
        mapped.setdefault(i, []).append((e, omitted, notes))

    def names_of(g):
        return {a["name"] for a in g["arguments"]}

    def covering(g):
        """The unformalised entries for the overload's component, the closest arguments first."""
        names = {a["name"] for a in g["arguments"]}
        us = [u for u in m["unformalised"]
              if u["component"] in (full(g), g["namespace"])]
        overlap = lambda u: len(names & {a.split(":")[0].strip() for a in u["arguments"]})
        return sorted(us, key=overlap, reverse=True)

    rows = []

    def row(g, i, nested=False):
        sig = f"{g['name']}({', '.join(a['name'] for a in g['arguments'])})"
        r = {"generator": g, "signature": sig, "nested": nested, "lean": []}
        rows.append(r)
        if i in mapped:
            for e, omitted, notes in mapped[i]:
                inner = [f"{a}={t['component'].split('.')[-1]}" for a, t
                         in zip(e["arguments"], e["argumentTypes"]) if isinstance(t, dict)]
                note = "".join(f"; {x}" for x in inner)
                if omitted:
                    note += f"; leaves out optional {', '.join(omitted)}"
                note += "".join(f"; {n}" for n in notes)
                con = "; constraint across arguments" if e.get("constraint") else ""
                who = e["lean"].split(".")[-1] if e["status"] else f"in {e['lean'].split('.')[-1]}"
                status = f"{e['status']}{con}" if e["status"] else "nested"
                print(f"{sig:70} {who} ({status}{note})")
                r["status"] = "mapped"
                r["lean"].append({"lean": e["lean"], "status": status, "note": note.lstrip("; "),
                                  "omitted": omitted})
            # forms of a mapped overload that are not formalised (an optional argument left out)
            r["unformalisedForms"] = [u for u in covering(g) if u["arguments"]
                                      and u["component"] == full(g)
                                      and set(u["arguments"]) <= names_of(g)]
            for u in r["unformalisedForms"]:
                print(f"{'':70} unformalised form: {u['reason']}")
            # each optional argument has a form with it and a form without it, each mapped or listed
            # as an unformalised form (its `arguments` those the form takes)
            for a in g["arguments"]:
                if a["required"]:
                    continue
                n = a["name"]
                takes = [n not in omitted for _, omitted, _ in mapped[i]]
                forms = r["unformalisedForms"]
                # the form without it is a mapped binding at PhyloSpec's default, when that lies in the
                # binding's Lean type, or reads it off the observed value when it is a sample-space
                # argument of the binding (`data`)
                def by_default(e):
                    index = n in e.get("dataTypes", {})
                    if n in e.get("data", []) and not index:
                        return f"{n} is read off the observed value"
                    if "default" not in a or (n not in e["arguments"] and not index):
                        return None
                    t = (e["dataTypes"][n] if index
                         else e["argumentTypes"][e["arguments"].index(n)])
                    try:
                        v = float(a["default"])
                    except (TypeError, ValueError):
                        return None
                    ok = isinstance(t, str) and math.isfinite(v) and LEAN_DOM.get(
                        base(t.replace("PhyloLean.Spec.", "")), lambda x: False)(v)
                    return (f"{n} at its default {a['default']}"
                            + (" (an index of the binding)" if index else "")) if ok else None
                defaults = [d for d in (by_default(e) for e, _, _ in mapped[i]) if d]
                if defaults:
                    print(f"{'':70} form without optional {n}: {defaults[0]}")
                elif not any(not t for t in takes) and not any(n not in u["arguments"] for u in forms):
                    print(f"{'':70} MISSING form without optional {n}")
                    failures.append(f"{full(g)} {sig}: every binding takes the optional {n}, and the "
                                    f"form without it is neither mapped nor listed as unformalised")
                if not any(takes) and not any(n in u["arguments"] for u in forms):
                    print(f"{'':70} MISSING form with optional {n}")
                    failures.append(f"{full(g)} {sig}: no binding takes the optional {n}, and the form "
                                    f"with it is neither mapped nor listed as unformalised")
        elif covering(g):
            print(f"{sig:70} unformalised: {covering(g)[0]['reason']}")
            r["status"], r["reason"] = "unformalised", covering(g)[0]["reason"]
        else:
            print(f"{sig:70} MISSING: neither mapped nor listed as unformalised")
            r["status"] = "missing"
            failures.append(f"{full(g)} {sig} is neither mapped nor listed as unformalised")

    print("Domains compared by boundary testing of constraint containment, not by proof.\n")
    for (short, d) in accepted:
        if (short, d) not in used:
            failures.append(f"STALE accepted narrowing ({short}, {d}) matches no NARROWER finding: "
                            "remove it from `accepted` in PhyloSpecMap.lean or correct its key")
    print(f"{'PhyloSpec overload':70} status")
    for i, g in enumerate(gens):
        if g["namespace"].startswith("phylospec.distributions"):
            row(g, i)
    if nested_types:
        print(f"\n{'Generators of nested arguments (' + ', '.join(sorted(nested_types)) + ')':70}")
        for i, g in enumerate(gens):
            if (not g["namespace"].startswith("phylospec.distributions")
                    and base(g.get("generatedType", "")) in nested_types):
                row(g, i, nested=True)

    for f in findings:
        print("FINDING:", f, file=sys.stderr)
    for f in failures:
        print("FAIL:", f, file=sys.stderr)
    nd = sum(1 for i in mapped if gens[i]["namespace"].startswith("phylospec.distributions"))
    n = sum(len(v) for i, v in mapped.items() if gens[i]["namespace"].startswith("phylospec.distributions"))
    print(f"\n{n} definitions map {nd} of {len(dists)} distribution overloads; "
          f"{len(findings)} findings; {len(failures)} failures")
    if json_out:
        json.dump({"rows": rows, "findings": findings, "failures": failures,
                   "summary": {"definitions": n, "mappedOverloads": nd, "distributionOverloads": len(dists),
                               "findings": len(findings), "failures": len(failures)},
                   "phylospecVersion": lib.get("version")},
                  open(json_out, "w"), ensure_ascii=False, indent=1)
    return 1 if failures else 0


if __name__ == "__main__":
    # check-phylospec-map.py MAP LIBRARY [--json OUT]
    a = sys.argv[1:]
    out = a[a.index("--json") + 1] if "--json" in a else None
    sys.exit(main(a[0], a[1], out))
