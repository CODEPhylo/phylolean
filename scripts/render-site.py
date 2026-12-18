#!/usr/bin/env python3
"""Assemble the PhyloLean site (https://codephylo.github.io/phylolean/).

    python3 scripts/render-site.py MAP CHECK OUT [--commit SHA] [--ref REF]

MAP is `phylolean-map.json` (`lake exe phylospec-map`), CHECK the JSON written by
`scripts/check-phylospec-map.py MAP LIBRARY --json CHECK`, REF the reference log-densities of
`lake exe phylospec-ref`. Copies the static pages of `site/` to OUT and writes
`OUT/data/navigator.json`: for every PhyloSpec overload the checker reports, the generator, its
status, and for each Lean definition that formalises it the map's entry (type, argument types,
constraint, docstring, source line, its law with the source of its theorem and of the Lean names
its prose quotes) with the checker's notes, failures and findings for it, and the reference
log-densities of REF whose `binding` it is, as worked examples, each with the source of its
theorem; and the library's size, counted from the sources.
"""
import json
import os
import re
import shutil
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = "https://github.com/CODEPhylo/phylolean"


def library_size():
    lines = theorems = files = 0
    for d, _, fs in os.walk(os.path.join(ROOT, "PhyloLean")):
        for f in fs:
            if f.endswith(".lean"):
                files += 1
                with open(os.path.join(d, f), encoding="utf-8") as h:
                    for line in h:
                        lines += 1
                        if re.match(r"(private |protected )?(theorem|lemma) ", line):
                            theorems += 1
    return {"files": files, "lines": lines, "theorems": theorems}


def theorem_lines():
    """The declaration line of every theorem of the library, by its last name component."""
    found = {}
    for d, _, fs in os.walk(os.path.join(ROOT, "PhyloLean")):
        for f in fs:
            if f.endswith(".lean"):
                path = os.path.join(d, f)
                mod = os.path.relpath(path, ROOT)[:-len(".lean")].replace(os.sep, ".")
                with open(path, encoding="utf-8") as h:
                    for i, line in enumerate(h, 1):
                        t = re.match(r"(?:private |protected )?(?:theorem|lemma) ([^\s(:{\[]+)", line)
                        if t:
                            found.setdefault(t.group(1).split(".")[-1], []).append((mod, i))
    return found


def main(map_path, check_path, out, commit, ref_path=None):
    m = json.load(open(map_path, encoding="utf-8"))
    check = json.load(open(check_path, encoding="utf-8"))
    entries = {e["lean"]: e for e in m["entries"]}
    ref = commit or "main"

    def src(module, line):
        if module and line:
            return f"{REPO}/blob/{ref}/{module.replace('.', '/')}.lean#L{line}"
        return None

    # worked examples: the reference log-densities, by the binding whose density they are
    examples = {}
    if ref_path:
        lines = theorem_lines()
        for x in json.load(open(ref_path, encoding="utf-8")):
            where = lines.get(x["theorem"].split(".")[-1], [])
            examples.setdefault(x.get("binding"), []).append({
                "tree": x["tree"], "newick": x["newick"], "arguments": x["arguments"],
                "logDensity": x["logDensity"], "theorem": x["theorem"],
                # linked only when the name is unambiguous in the sources
                "theoremSource": src(*where[0]) if len(where) == 1 else None})

    def law(e):
        l = e.get("law")
        if not l:
            return None
        return dict({k: l[k] for k in ("theorem", "statement", "mentions", "latex", "where",
                                        "reference", "normaliser")},
                    source=src(l.get("module"), l.get("line")),
                    names={q: src(n.get("module"), n.get("line")) for q, n in l["names"].items()})

    def about(name, msgs):
        # the checker names the definition right after the kind: "NARROWER PhyloLean.Spec.x: ..."
        return [s for s in msgs if re.match(rf"\w+ {re.escape(name)}:", s)
                or s.startswith(f"{name} matches no overload")]

    rows = []
    for r in check["rows"]:
        g = r["generator"]
        row = {"namespace": g["namespace"], "name": g["name"], "signature": r["signature"],
               "description": g.get("description", ""), "generatedType": g.get("generatedType", ""),
               "arguments": g.get("arguments", []), "constraints": g.get("constraints", []),
               "nested": r["nested"], "status": r["status"], "reason": r.get("reason"), "lean": []}
        for x in r["lean"]:
            e = entries.get(x["lean"], {})
            row["lean"].append({
                "lean": x["lean"], "status": x["status"], "note": x["note"], "omitted": x["omitted"],
                "leanType": e.get("leanType"), "arguments": e.get("arguments", []),
                "argumentTypes": e.get("argumentTypes", []), "data": e.get("data", []),
                "constraint": e.get("constraint"), "doc": e.get("doc"),
                "source": src(e.get("module"), e.get("line")),
                "law": law(e), "examples": examples.get(x["lean"], []),
                "failures": about(x["lean"], check["failures"]),
                "findings": about(x["lean"], check["findings"])})
        rows.append(row)

    site = dict(check["summary"], **library_size(), commit=commit,
                phylospecVersion=check.get("phylospecVersion"))
    if os.path.exists(out):
        shutil.rmtree(out)
    shutil.copytree(os.path.join(ROOT, "site"), out)
    os.makedirs(os.path.join(out, "data"), exist_ok=True)
    with open(os.path.join(out, "data", "navigator.json"), "w", encoding="utf-8") as h:
        json.dump({"site": site, "rows": rows,
                   "unattributed": {"failures": [s for s in check["failures"]
                                                 if not any(s in l["failures"] for r in rows for l in r["lean"])],
                                    "findings": [s for s in check["findings"]
                                                 if not any(s in l["findings"] for r in rows for l in r["lean"])]}},
                  h, ensure_ascii=False)
    print(f"wrote {out}: {len(rows)} overloads, {site['theorems']} theorems, {site['lines']} lines, "
          f"{sum(len(v) for v in examples.values())} worked examples")


if __name__ == "__main__":
    a = sys.argv[1:]
    commit = a[a.index("--commit") + 1] if "--commit" in a else None
    ref_path = a[a.index("--ref") + 1] if "--ref" in a else None
    main(a[0], a[1], a[2], commit, ref_path)
