#!/usr/bin/env python3
"""Assemble the PhyloLean site (https://codephylo.github.io/phylolean/).

    python3 scripts/render-site.py MAP CHECK OUT [--commit SHA] [--ref REF] [--engines REPORT...] [--through REPORT...] [--sampling REPORT...] [--likelihood REPORT...]

MAP is `phylolean-map.json` (`lake exe phylospec-map`), CHECK the JSON written by
`scripts/check-phylospec-map.py MAP LIBRARY --json CHECK`, REF the reference log-densities of
`lake exe phylospec-ref`. Copies the static pages of `site/` to OUT and writes
`OUT/data/navigator.json`: for every PhyloSpec overload the checker reports, the generator, its
status, and for each Lean definition that formalises it the map's entry (type, argument types,
constraint, docstring, source line, its law with the source of its theorem and of the Lean names
its prose quotes) with the checker's notes, failures and findings for it, and the reference
log-densities of REF whose `binding` it is, as worked examples, each with the source of its
theorem; and the library's size, counted from the sources. REF is also copied to
`OUT/data/reference-densities.json`, for engines to download. Each REPORT is the JSON written by
one of the engine checks (`beast-check`, `beastx-check`, `revbayes-check`, with `--json`); from
them `OUT/tree-priors.html` is written, the table of tree priors by engine, and a page for each engine
with a column for each of its configurations, the reports that have the same `engine`; a report of
`--through` is of an engine given its model by PhyloSpec (`phylospec-check`), and has a page as an engine
has and no column of the table by engine (under `OUT/engines.html`, the page of the engines, with `OUT/likelihoods.html` from `--likelihood`), and the counts of families by engine
on `OUT/index.html`, the landing page, which also has the counts of the library; `OUT/sampled-trees.html`, a page under
it, has the trees that each engine's tree moves sample, from the reports of the three sampling checks
(`--sampling`). `OUT/definitions.html` and
the pages under it are written from `docs/definitions*.md`: a link there whose text is one code span and whose target is a
file of `PhyloLean/` names a declaration, and the render fails if that file has no such declaration.
"""
import json
import math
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


# The rows of the engines table: a label, and the pattern of the PhyloSpec side of a family of cases
ENGINE_ROWS = [
    ("Coalescent, constant size", r"^Coalescent\(populationSize(?!\) times)", "coalescent"),
    ("Coalescent, exponential growth, rate ≥ 0", r"exponentialPopulationFunction, growthRate ≥ 0",
     "exponentialCoalescent"),
    ("Coalescent, exponential growth, rate < 0", r"exponentialPopulationFunction, growthRate < 0",
     "exponentialCoalescent"),
    ("Coalescent, Expansion: exponential growth from an ancestral size", r"^Expansion",
     "exponentialAsymCoalescent"),
    ("Coalescent, logistic growth", r"logisticPopulationFunction", "logisticCoalescent"),
    ("Coalescent, exponential growth to a plateau", r"expansionPopulationFunction\)",
     "exponentialPlateauCoalescent"),
    ("the same, from an ancestral size", r"expansionPopulationFunction, ancestralPopulationSize",
     "exponentialPlateauAsymCoalescent"),
    ("Skyline coalescent, group sizes", r"groupSizes", "classicSkylineCoalescent"),
    ("Skyline coalescent, change times", r"changeTimes", "skylineCoalescent"),
    ("Multispecies coalescent", r"^MultispeciesCoalescent", None),
    ("Yule", r"^Yule", "yule"),
    ("Birth-death", r"^BirthDeath\(…, taxa\)", "birthDeathTaxa"),
    ("Birth-death with rates by epoch, given the root age",
     r"^BirthDeath\(…, rootAge\)(?! times).*rates by epoch", None),
    ("Birth-death with rates by epoch, given the origin",
     r"^BirthDeath given the origin(?! times).*rates by epoch", None),
    ("Birth-death given the root age", r"^BirthDeath\(…, rootAge\)(?! times)", "birthDeathRootAge"),
    ("Birth-death under diversified sampling, given the root age",
     r"^BirthDeathDiversified given the root age", None),
    # rates constant within epochs: before the rows of constant rates, the first match being taken
    ("Fossilized birth-death with rates by epoch, given the taxa and their ages, origin given",
     r"^FossilizedBirthDeath given the taxa and ages, origin.*rates by epoch", None),
    ("Fossilized birth-death with rates by epoch, given the taxa and their ages, root age given",
     r"^FossilizedBirthDeath given the taxa and ages, rootAge.*rates by epoch", None),
    ("Fossilized birth-death given the taxa and their ages, origin given",
     r"^FossilizedBirthDeath given the taxa and ages, origin", "fbdGivenAgesTaxa"),
    ("the same, root age given", r"^FossilizedBirthDeath given the taxa and ages, rootAge",
     "fbdGivenAges"),
    # a tree prior times a law of the taxa: the density of the tree and the taxa jointly
    ("Coalescent, constant size, times the Poisson taxa law", r"^Coalescent\(populationSize\) times", None),
    ("Birth-death with rates by epoch, given the origin, times the law of the number of taxa",
     r"^BirthDeath given the origin times.*rates by epoch", None),
    ("Birth-death with rates by epoch, given the root age, times the law of the number of taxa",
     r"^BirthDeath\(…, rootAge\) times.*rates by epoch", None),
    ("Birth-death given the origin, times the law of the number of taxa",
     r"^BirthDeath given the origin times", None),
    ("Birth-death given the root age, times the law of the number of taxa",
     r"^BirthDeath\(…, rootAge\) times", None),
    ("Fossilized birth-death with rates by epoch, times the law of the taxa, origin given",
     r"^FossilizedBirthDeath times the law of the taxa, origin.*rates by epoch", None),
    ("Fossilized birth-death with rates by epoch, times the law of the taxa, root age given",
     r"^FossilizedBirthDeath times the law of the taxa, rootAge.*rates by epoch", None),
    ("Fossilized birth-death times the law of the taxa, origin given",
     r"^FossilizedBirthDeath times the law of the taxa, origin", None),
    ("Fossilized birth-death times the law of the taxa, root age given",
     r"^FossilizedBirthDeath times the law of the taxa, rootAge", None),
    ("Fossilized birth-death given the taxa and their ages, the origin integrated out",
     r"^FossilizedBirthDeath given the taxa and ages, taxa", "fbdGivenAgesTaxa"),
    ("Fossilized birth-death given the numbers of extant and fossil taxa, the ages random",
     r"^FossilizedBirthDeath given the numbers of extant and fossil taxa", None),
    # a law of the taxa alone
    ("The Poisson taxa law, the intensity a power of the population size", r"^the Poisson taxa law", None),
    ("The law of the number of taxa of the birth-death process", r"^The law of the number of taxa of the birth-death", None),
    ("The law of the taxa of the fossilized birth-death process", r"^The law of the taxa of the fossilized", None),
]
# the areas of the references page, by the module of the declaration that carries the attribute
AREAS = [
    ("Combinatorics of trees", ("TreeTopology", "TimeTree")),
    ("Exponential clocks", ("Probability",)),
    ("Substitution models and the likelihood",
     ("Substitution", "Spec.SubstitutionModels", "Spec.Codon", "Spec.AminoAcid", "Spec.Combinators")),
    ("The coalescent", ("Coalescent", "Spec.ClassicSkyline")),
    ("Coalescent point processes", ("PointProcess",)),
    ("Multispecies coalescent", ("MultiSpecies",)),
    ("Birth–death processes", ("BirthDeath", "Spec.Bindings")),
    ("Continuous traits", ("Spec.PhyloBM", "Spec.PhyloOU")),
]
# what a cell says of the engine's density: a multiple of the reference, the density on labelled unoriented trees
ENGINE_STATES = {"reference": "= reference", "oriented": "oriented: reference / 2<sup>n−1</sup>",
                 "constant": "a constant in n × reference", "differs": "differs", "novalue": "no value"}
# the constants of the checks, which are logs, as multiples
ENGINE_CONSTANTS = {"log (n-1)! - (n-1) log 2": "(n−1)! / 2<sup>n−1</sup>",
                    "log (n! (n-1)) - (n-1) log 2": "n! (n−1) / 2<sup>n−1</sup>", "log n!": "n!",
                    "log n! - (n-1) log 2": "n! / 2<sup>n−1</sup>"}
CONVENTION = ", a coalescence at a change time"
# the log of each constant at n taxa, for the worked case of the landing page
ENGINE_CONSTANT_LOGS = {"log (n-1)! - (n-1) log 2": lambda n: math.lgamma(n) - (n - 1) * math.log(2),
                        "log (n! (n-1)) - (n-1) log 2":
                            lambda n: math.lgamma(n + 1) + math.log(n - 1) - (n - 1) * math.log(2),
                        "log n!": lambda n: math.lgamma(n + 1),
                        "log n! - (n-1) log 2": lambda n: math.lgamma(n + 1) - (n - 1) * math.log(2)}


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def code(s):
    """Prose with Lean names and formulas between backquotes, as HTML."""
    parts = s.split("`")
    return "".join(f"<code>{esc(p)}</code>" if i % 2 else esc(p) for i, p in enumerate(parts))


def cite_links(keys, refs):
    """Author–year links to the bibliography of the references page."""
    return "; ".join(f'<a href="references.html#{esc(k)}">{esc(refs[k]["label"])}</a>' for k in keys if k in refs)


def references_page(m, commit):
    """The references page: the results with their sources, by area, and the bibliography; from the
    `@[cites]` attributes and `references.bib`, as `lake exe phylospec-map` writes them."""
    refs = {r["key"]: r for r in m["references"]}
    ref = commit or "main"
    by_area = {name: [] for name, _ in AREAS}
    for c in m["citations"]:
        if not c["result"]:
            continue    # the sources of a model, shown with the model
        mod = c["declarations"][0]["module"].removeprefix("PhyloLean.")
        area = next((name for name, prefixes in AREAS
                     if any(mod == p or mod.startswith(p + ".") for p in prefixes)), None)
        if area is None:
            sys.exit(f"render-site: no area of the references page for the module {mod}")
        by_area[area].append(c)
    tables = ""
    for name, _ in AREAS:
        if not by_area[name]:
            continue
        tables += f'<h2>{esc(name)}</h2>\n<table class="cites">\n<tr><th>Result</th><th>Lean</th><th>Source</th><th>Note</th></tr>\n'
        for c in sorted(by_area[name], key=lambda c: (c["declarations"][0]["module"], c["declarations"][0]["line"])):
            decls = ", ".join(
                f'<a href="{REPO}/blob/{ref}/{d["module"].replace(".", "/")}.lean#L{d["line"]}">'
                f'<code>{esc(d["lean"].removeprefix("PhyloLean."))}</code></a>' for d in c["declarations"])
            tables += (f'<tr><td>{code(c["result"])}</td><td>{decls}</td>'
                       f'<td>{cite_links(c["keys"], refs)}</td><td>{code(c["note"])}</td></tr>\n')
        tables += "</table>\n"
    bib = ""
    for r in sorted(m["references"], key=lambda r: r["reference"].lower()):
        link = (f' <a href="https://doi.org/{esc(r["doi"])}">doi:{esc(r["doi"])}</a>' if r["doi"]
                else f' <a href="{esc(r["url"])}">{esc(r["url"])}</a>' if r["url"] else "")
        bib += f'<li id="{esc(r["key"])}">{esc(r["reference"])}{link}</li>\n'
    with open(os.path.join(ROOT, "site", "references.template.html"), encoding="utf-8") as h:
        page = h.read()
    return (page.replace("<!--TABLES-->", tables).replace("<!--BIBLIOGRAPHY-->", bib)
            .replace("<!--SOURCE-->", f"{REPO}/tree/{ref}"))


def engine_file(engine):
    """The page of an engine, under Engines."""
    return re.sub(r"[^a-z0-9]+", "", engine.lower()) + ".html"


def engine_reports_of(report_paths):
    """The reports of the engine checks by engine, in the order given: a report is of one
    configuration of an engine, its version and the versions or commits of its packages. The first
    report of an engine is the configuration of the table by engine; the others are on the page of
    the engine."""
    engines = {}
    for path in report_paths:
        rep = json.load(open(path, encoding="utf-8"))
        engines.setdefault(rep["engine"], []).append(rep)
    for engine, reps in engines.items():
        names = [r.get("configuration", "") for r in reps]
        if len(set(names)) < len(names) or any(not n for n in names[1:]):
            sys.exit(f"render-site: the configurations of {engine} are not named apart: {names}")
    return engines


def configuration_name(rep):
    """A configuration other than the first of its engine, in words."""
    return f'with {rep["configuration"]}' + ("" if rep.get("released", True) else ", unreleased")


def short_version(v):     # a commit hash, shortened
    return re.sub(r"\b([0-9a-f]{7})[0-9a-f]{33}\b", r"\1", v)


def families_of(rep):
    """The families of a report as rows of a table: the row of the table by engine, the label of
    the engine's side with the qualifier of the family, and the verdict. Two families of one row
    and one label with one verdict are one entry; with different verdicts the render fails, since a
    reader could not tell them apart. A family on the convention at a change time is returned
    apart: it is a note, not a comparison."""
    entries, conventions, unmatched = {}, [], []
    for f in rep["families"]:
        left, _, right = f["family"].partition(" vs ")
        label = right.replace(CONVENTION, "") + (f' ({f["qualifier"]})' if f["qualifier"] else "")
        if CONVENTION in f["family"]:
            conventions.append((label + CONVENTION, f.get("note", "")))
            continue
        row = next((name for name, pattern, _ in ENGINE_ROWS if re.search(pattern, left)), None)
        if row is None:
            unmatched.append(f["family"])
            continue
        constant = f.get("constant", "")
        if constant and constant not in ENGINE_CONSTANTS:
            sys.exit(f"render-site: no multiple recorded for the constant {constant} of {f['family']}")
        verdict = (f["state"], constant, f.get("detail", ""), f["tolerance"])
        e = entries.setdefault((row, label), {"row": row, "label": label, "verdict": verdict, "cases": 0,
                                              "notes": [], "families": [], "script": f.get("script", "")})
        if e["verdict"] != verdict:
            sys.exit(f"render-site: {rep['engine']}: two families have the label {label} in the row {row} "
                     f"and different verdicts: {e['families'][0]}; {f['family']}")
        e["cases"] += f["cases"]
        e["families"].append(f["family"])
        if f.get("note") and f["note"] not in e["notes"]:
            e["notes"].append(f["note"])
    if unmatched:
        sys.exit("render-site: families with no row in the engines table: " + "; ".join(unmatched))
    return entries, conventions


def verdict_html(e, rep):
    """The verdict of an entry as a state label, with its tolerance where it is not the engine's."""
    state, constant, detail, tolerance = e["verdict"]
    held = f", held to {tolerance:.0e}" if tolerance != rep["tolerance"] else ""
    return (f'<span class="state">{ENGINE_CONSTANTS[constant] + " × reference" if constant else ENGINE_STATES[state]}'
            f'{", " + esc(detail) if detail else ""}{held}</span>')


def agreement_table(report_paths, detail=True):
    """How many families of tree priors of each engine are the reference, from the reports of the
    engine checks: on the landing page and on the page of the engines. A row for each configuration
    of an engine. With `detail`, the priors on which each differs or gives no value are listed
    under the table: on the page of the engines, and not on the landing page."""
    if not report_paths:
        return "<p>Not run in this build.</p>"
    agreement = ('<table>\n<tr><th>Engine</th><th>Families compared</th><th>The reference</th>'
                 '<th>The reference times a constant in the number of taxa <i>n</i></th><th>Differs</th>'
                 '<th>No value</th></tr>\n')
    differ = ""
    for engine, reps in engine_reports_of(report_paths).items():
        for i, rep in enumerate(reps):
            name = (f'<a href="{engine_file(engine)}">{esc(engine)}</a>'
                    + (f"<br>{esc(configuration_name(rep))}" if i else ""))
            # as on the engines page: a family on the convention at a change time is a note there
            fams = [f for f in rep["families"] if CONVENTION not in f["family"]]
            n = {state: sum(1 for f in fams if f["state"] == state) for state in ENGINE_STATES}
            # the constants of the engine, each with the number of families at it
            consts = {}
            for f in fams:
                if f["state"] in ("constant", "oriented"):
                    c = (ENGINE_CONSTANTS.get(f.get("constant", ""), "another constant") if f["state"] == "constant"
                         else "1 / 2<sup>n−1</sup>")
                    consts[c] = consts.get(c, 0) + 1
            agreement += (f'<tr><td>{name}</td><td>{len(fams)}</td><td>{n["reference"]}</td>'
                          f'<td>{"; ".join(f"{k} at {c}" for c, k in consts.items()) or "0"}</td>'
                          f'<td>{n["differs"]}</td><td>{n["novalue"]}</td></tr>\n')
            off = sorted({f["family"].partition(" vs ")[0] for f in fams if f["state"] in ("differs", "novalue")})
            if off:
                differ += (f'<li>{esc(engine)}{" " + esc(configuration_name(rep)) if i else ""}: '
                           + "; ".join(f"<code>{esc(x)}</code>" for x in off) + '</li>\n')
    agreement += "</table>"
    if differ and detail:
        agreement += ('\n<p>The priors where an engine differs from the reference or gives no value:</p>\n<ul>\n'
                      + differ + "</ul>")
    return agreement


def worked_case(ref_path, report_paths):
    """One case of the reference suite with what each engine returns for it, for the landing page:
    the Yule case on the fewest taxa above two, and each family of Yule in the first configuration of each
    engine. The reports have the state of a family and not the value of a case, so the value of an
    engine is the reference plus the log of the family's constant at the taxa of the case, which the
    check holds the engine to on every case of the family."""
    if not ref_path or not report_paths:
        return "<p>Not run in this build.</p>"
    cases = [x for x in json.load(open(ref_path, encoding="utf-8")) if x.get("binding") == "PhyloLean.Spec.yule"]
    if not cases:
        sys.exit("render-site: the reference suite has no case of Yule for the landing page")
    taxa = lambda x: len(re.findall(r"[(,]\s*[^(),:;\s]", x["newick"]))
    # the first of those on the fewest taxa that have more than one tree
    x = min((c for c in cases if taxa(c) >= 3), key=taxa)
    n, ref = taxa(x), x["logDensity"]
    num = lambda v: f"{v:.6f}".replace("-", "−")
    rows = (f'<tr><td>The reference</td><td><code>{esc(x["theorem"].split(".")[-1])}</code></td>'
            f'<td>{num(ref)}</td><td></td></tr>\n')
    for engine, reps in engine_reports_of(report_paths).items():
        rep = reps[0]
        fams = [f for f in rep["families"] if f["family"].startswith("Yule(")]
        if not fams:
            rows += (f'<tr><td><a href="{engine_file(engine)}">{esc(engine)}</a></td><td></td><td></td>'
                     '<td>not compared</td></tr>\n')
        for f in fams:
            if f["state"] == "reference":
                value = num(ref)
            elif f["state"] == "oriented":
                value = num(ref - (n - 1) * math.log(2))
            elif f["state"] == "constant":
                value = num(ref + ENGINE_CONSTANT_LOGS[f["constant"]](n))
            else:
                value = ""
            verdict = verdict_html({"verdict": (f["state"], f.get("constant", ""), f.get("detail", ""),
                                                f["tolerance"])}, rep)
            rows += (f'<tr><td><a href="{engine_file(engine)}">{esc(engine)}</a></td>'
                     f'<td><code>{esc(f["family"].partition(" vs ")[2])}</code></td><td>{value}</td>'
                     f'<td>{verdict}</td></tr>\n')
    args = ", ".join(f"{k} = {v}" for k, v in x["arguments"].items())
    return (f'<p>What is the log-density of the tree <code>{esc(x["newick"])}</code> under '
            f'<code>Yule({esc(args)})</code>? The reference is the log of the density of the law on the '
            f'labelled trees of its {n} taxa, from a program proved equal to it, and each engine is asked '
            'for the same number.</p>\n'
            '<table>\n<tr><th></th><th>Computed by</th><th>Log-density</th><th>Against the reference</th></tr>\n'
            f'{rows}</table>\n'
            f'<p class="fine" style="margin-top:.5rem">An engine\'s value here is the reference plus the log '
            f'of its constant at <i>n</i> = {n}; the build holds the engine to that on every case of the '
            f'family, to <code>{min(r[0]["tolerance"] for r in engine_reports_of(report_paths).values()):.0e}'
            '</code>.</p>')


def landing_page(site, report_paths, commit, ref_path=None):
    """The landing page: `site/index.html` with the counts of the library, a worked case and, from
    the reports of the engine checks, how many families of each engine are the reference."""
    with open(os.path.join(ROOT, "site", "index.html"), encoding="utf-8") as h:
        page = h.read()
    stats = ('<div class="stats">\n'
             f'  <div><b>{site["mappedOverloads"]} / {site["distributionOverloads"]}</b>'
             '<span>PhyloSpec distribution overloads given a law</span></div>\n'
             f'  <div><b>{site["examples"]}</b><span>reference log-densities, each from a program proved '
             'equal to the log of the density</span></div>\n'
             '  <div><b>3</b><span>engines compared with them in every build</span></div>\n'
             '  <div><b>0</b><span><code>sorry</code>s; no axioms beyond Lean\'s standard three</span></div>\n'
             '</div>')
    size = (f'<p class="fine" style="margin-top:.5rem">The library is {site["lines"]:,} lines of Lean in '
            f'{site["files"]} files, with {site["theorems"]:,} theorems and lemmas.</p>')
    narrowings = (f'{site["acceptedNarrowings"]} argument domains, of {site["narrowedComponents"]} components, are '
                  'narrower than PhyloSpec\'s, where no law exists at a value PhyloSpec allows, each with its '
                  'reason.' if site["acceptedNarrowings"] else "")
    tolerance = " and ".join(sorted({f'{reps[0]["tolerance"]:.0e}' for reps in engine_reports_of(report_paths).values()}))
    cover = (f'There are {site["examples"]} cases, for {site["exampleBindings"]} of the {site["bindings"]} '
             f'bindings: {", ".join(f"<code>{esc(n)}</code>" for n in site["exampleNames"])}.')
    built = (f' Built from <a href="{REPO}/commit/{commit}">{commit[:7]}</a>.' if commit
             else " Built from a local build.")
    agreement = agreement_table(report_paths, detail=False)
    return (page.replace("<!--STATS-->", stats)
            .replace("<!--EXAMPLE-->", worked_case(ref_path, report_paths)).replace("<!--SIZE-->", size)
            .replace("<!--NARROWINGS-->", narrowings).replace("<!--REFCOVER-->", cover)
            .replace("<!--BUILT-->", built).replace("<!--AGREEMENT-->", agreement)
            .replace("<!--TOLERANCE-->", f"<code>{tolerance}</code>" if tolerance else "the tolerance of each check"))


def tree_priors_page(report_paths, commit, m):
    """The page of tree priors by engine, from the reports of the engine checks: a column for each
    engine, at the first of its configurations. Where another configuration of the engine has
    another verdict, or a family the first has not, the cell says so and links to the page of the
    engine."""
    refs = {r["key"]: r for r in m["references"]}
    sources = {e["lean"].split(".")[-1]: [s["key"] for s in e["sources"]] for e in m["entries"]}
    engines = engine_reports_of(report_paths)
    parsed = {engine: [families_of(rep)[0] for rep in reps] for engine, reps in engines.items()}

    def cell(row, engine):
        reps, tables = engines[engine], parsed[engine]
        out = "".join(f'<div class="eng {e["verdict"][0]}">{verdict_html(e, reps[0])} <code>{esc(e["label"])}</code></div>'
                      for e in tables[0].values() if e["row"] == row)
        for rep, table in zip(reps[1:], tables[1:]):
            for key, e in table.items():
                if e["row"] == row and (key not in tables[0] or tables[0][key]["verdict"] != e["verdict"]):
                    out += (f'<div class="eng other {e["verdict"][0]}">{verdict_html(e, rep)} <code>{esc(e["label"])}</code> '
                            f'<a href="{engine_file(engine)}">{esc(configuration_name(rep))}</a></div>')
        if not any(e["row"] == row for e in tables[0].values()):
            out = '<div class="none">not compared</div>' + out
        return f"<td>{out}</td>"

    head = "".join(f'<th><a href="{engine_file(engine)}">{esc(engine)}</a><span class="version">'
                   f'{esc(short_version(reps[0]["version"]))}<br>checked {esc(reps[0]["date"])}</span></th>'
                   for engine, reps in engines.items())
    body = "".join(f'<tr><td>{esc(name)}<span class="lit">{cite_links(sources.get(binding, []), refs)}</span></td>'
                   + "".join(cell(name, engine) for engine in engines) + "</tr>\n"
                   for name, _, binding in ENGINE_ROWS)
    pages = "".join(f'<li><a href="{engine_file(engine)}">{esc(engine)}</a>'
                    + (": " + "; ".join(esc(configuration_name(r)) for r in reps[1:]) + " beside it"
                       if len(reps) > 1 else "") + "</li>\n" for engine, reps in engines.items())
    with open(os.path.join(ROOT, "site", "tree-priors.template.html"), encoding="utf-8") as h:
        page = h.read()
    return (page.replace("<!--HEAD-->", head).replace("<!--BODY-->", body).replace("<!--PAGES-->", pages)
            .replace("<!--TOLERANCE-->", " and ".join(sorted({f'{r[0]["tolerance"]:.0e}' for r in engines.values()})))
            .replace("<!--SOURCE-->", f"{REPO}/tree/{commit or 'main'}"))


def engine_page(engine, reps, commit):
    """The page of an engine: every family of cases of its check, a column for each configuration
    of the engine, with the notes of the check; first the families whose verdict is not the same in
    every configuration."""
    tables = [families_of(rep) for rep in reps]
    keys = []       # (row, label), by the rows of the table by engine and then as met
    for name, _, _ in ENGINE_ROWS:
        for entries, _ in tables:
            keys += [k for k in entries if k[0] == name and k not in keys]

    def cell(entries, rep, key):
        e = entries.get(key)
        if e is None:
            return '<td class="none">not compared</td>'
        notes = "".join(f'<span class="lit">{esc(n)}</span>' for n in e["notes"])
        return (f'<td><div class="eng {e["verdict"][0]}">{verdict_html(e, rep)} '
                f'<span class="cases">{e["cases"]} cases</span></div>{notes}</td>')

    def table(ks):
        head = "".join(f'<th>{esc(configuration_name(r)) if i else "As in the table by engine"}</th>'
                       for i, r in enumerate(reps)) if len(reps) > 1 else "<th>Against the reference</th>"
        body, last = "", None
        for k in ks:
            script = next((entries[k]["script"] for entries, _ in tables if k in entries and entries[k]["script"]), "")
            script = f'<details><summary>a script</summary><pre><code>{esc(script.strip())}</code></pre></details>' if script else ""
            body += (f'<tr><td>{esc(k[0]) if k[0] != last else ""}</td><td><code>{esc(k[1])}</code>{script}</td>'
                     + "".join(cell(entries, rep, k) for (entries, _), rep in zip(tables, reps)) + "</tr>\n")
            last = k[0]
        return (f'<table class="engines engine">\n<tr><th>Tree prior</th><th>{esc(engine)}</th>{head}</tr>\n'
                f'{body}</table>\n')

    def same(k):
        return all(k in entries and entries[k]["verdict"] == tables[0][0][k]["verdict"] for entries, _ in tables)

    configs = "".join(
        f'<li>{"<b>" + esc(configuration_name(r)) + "</b>: " if i else ""}{esc(short_version(r["version"]))}, checked '
        f'{esc(r["date"])}' + (f' (<a href="{esc(r["link"])}">{esc(r["configuration"])}</a>)' if r.get("link") else "")
        + "</li>\n" for i, r in enumerate(reps))
    body = ""
    if len(reps) > 1:
        changed = [k for k in keys if not same(k)]
        body += ("<h2>Where the configurations differ</h2>\n"
                 + (table(changed) if changed else "<p>No family has another verdict in another configuration.</p>\n")
                 + "<h2>Every family</h2>\n")
    body += table(keys)
    conventions = []
    for _, cs in tables:
        conventions += [c for c in cs if c not in conventions]
    if conventions:
        body += ("<h2>Conventions</h2>\n<ul>\n" + "".join(f"<li><code>{esc(label)}</code>: {esc(note)}</li>\n"
                                                           for label, note in conventions) + "</ul>\n")
    for i, r in enumerate(reps):
        if r["skipped"]:
            body += (f'<h2>Not compared{", " + esc(configuration_name(r)) if i else ""}</h2>\n<ul>\n'
                     + "".join(f'<li>{esc(s["what"])}</li>\n' for s in r["skipped"]) + "</ul>\n")
    with open(os.path.join(ROOT, "site", "engine.template.html"), encoding="utf-8") as h:
        page = h.read()
    about = "".join(f"<p>{code(r['about'])}</p>\n" for r in reps[:1] if r.get("about"))
    return (page.replace("<!--ENGINE-->", esc(engine)).replace("<!--CONFIGURATIONS-->", configs)
            .replace("<!--ABOUT-->", about)
            .replace("<!--BODY-->", body).replace("<!--SOURCE-->", f"{REPO}/tree/{commit or 'main'}"))


def engines_page(report_paths, likelihood_paths, commit, through_paths=()):
    """The page of the engines: what is compared, with the counts of each engine, and the pages
    under it."""
    with open(os.path.join(ROOT, "site", "engines.template.html"), encoding="utf-8") as h:
        page = h.read()
    summary = ""
    for path in likelihood_paths:
        rep = json.load(open(path, encoding="utf-8"))
        ok = sum(1 for f in rep["families"] if f["state"] == "reference")
        summary += (f'<li>{esc(rep["engine"])}: the reference in {ok} of {len(rep["families"])} '
                    f'{"comparison" if len(rep["families"]) == 1 else "comparisons"}, '
                    f'to {max(f["worst"] for f in rep["families"]):.0e}</li>\n')
    summary = f"<ul>\n{summary}</ul>" if summary else "<p>Not run in this build.</p>"
    return (page.replace("<!--AGREEMENT-->", agreement_table(report_paths))
            .replace("<!--THROUGH-->", agreement_table(through_paths))
            .replace("<!--LIKELIHOOD-SUMMARY-->", summary)
            .replace("<!--SOURCE-->", f"{REPO}/tree/{commit or 'main'}"))


def likelihoods_page(paths, commit):
    """The page under Engines of likelihoods by engine."""
    with open(os.path.join(ROOT, "site", "likelihoods.template.html"), encoding="utf-8") as h:
        page = h.read()
    return (page.replace("<!--LIKELIHOOD-->", likelihood_section(paths))
            .replace("<!--SOURCE-->", f"{REPO}/tree/{commit or 'main'}"))


def likelihood_section(paths):
    """The table of likelihoods by engine, from the reports of the likelihood checks: a row for
    each rate matrix of the reference cases, a column for each engine."""
    reports = [json.load(open(p, encoding="utf-8")) for p in paths]
    if not reports:
        return "<p>No report of the likelihood checks was given to this build of the site.</p>"
    rows = []       # the PhyloSpec side of each family, in the order met
    for rep in reports:
        for f in rep["families"]:
            left = f["family"].partition(" vs ")[0]
            if left not in rows:
                rows.append(left)

    def cell(row, rep):
        fams = [f for f in rep["families"] if f["family"].partition(" vs ")[0] == row]
        if not fams:
            return '<td class="none">not compared</td>'
        return "<td>" + "".join(
            f'<div class="eng {f["state"]}"><span class="state">{ENGINE_STATES[f["state"]]}</span> '
            f'<code>{esc(f["family"].partition(" vs ")[2])}</code><br>{f["cases"]} cases, the largest difference '
            f'{f["worst"]:.0e}, held to {f["tolerance"]:.0e}</div>' for f in fams) + "</td>"

    head = "".join(f'<th>{esc(r["engine"])}<span class="version">{esc(r["version"])}</span></th>' for r in reports)
    body = "".join(f"<tr><td><code>{esc(row)}</code></td>" + "".join(cell(row, r) for r in reports) + "</tr>\n"
                   for row in rows)
    notes = "".join(f'<li>{esc(r["engine"])}, <code>{esc(f["family"].partition(" vs ")[2])}</code>: {esc(f["note"])}</li>\n'
                    for r in reports for f in r["families"] if f.get("note"))
    return (f'<table class="engines">\n  <tr><th>Likelihood</th>{head}</tr>\n{body}</table>\n'
            + (f"<ul>\n{notes}</ul>\n" if notes else ""))


def sampling_page(paths, commit):
    """The page under Engines on the trees a sampler samples."""
    with open(os.path.join(ROOT, "site", "sampled-trees.template.html"), encoding="utf-8") as h:
        page = h.read()
    return (page.replace("<!--SAMPLING-->", sampling_section(paths))
            .replace("<!--SOURCE-->", f"{REPO}/tree/{commit or 'main'}"))


def sampling_section(paths):
    """What the tree moves of each engine sample, from the reports of the three sampling checks
    (`SamplingCheck` of beast-check, `BeastXSamplingCheck` of beastx-check, `SamplingCheck.java` of
    revbayes-check)."""
    if not paths:
        return "<p>Not run in this build.</p>\n"
    reports = [json.load(open(p, encoding="utf-8")) for p in paths]
    out = ('<table>\n<tr><th>Engine</th><th>On three taxa, the cherry is the first child of the root</th>'
           '<th>Frequency of a stored tree over that of its topology, times 2<sup><i>n</i>−1</sup>, on three taxa</th></tr>\n')
    for rep in reports:
        three = next(r for r in rep["runs"] if r.get("taxa") == 3)
        out += (f'<tr><td>{esc(rep["engine"])}</td><td>{100 * three["cherryFirst"]:.1f}% of the time</td>'
                f'<td>{three["shareMin"]:.2f} to {three["shareMax"]:.2f}</td></tr>\n')
    out += ('</table>\n<p>Equally frequent orientations would give 50% and 1 throughout.</p>\n')
    for rep in reports:
        yule = [r for r in rep["runs"] if not r.get("fossilized")]
        fossil = next((r for r in rep["runs"] if r.get("fossilized")), None)
        out += (f'<h2>{esc(rep["engine"])}</h2>\n<p>{esc(rep["version"])}, checked {esc(rep["date"])}; '
                f'{yule[0]["steps"]:,} steps a run, with fixed seeds.</p>\n'
                '<table>\n<tr><th>Yule, taxa</th><th>Topologies</th><th>Largest difference of a topology\'s frequency from its '
                'exact value</th><th>Stored trees visited</th><th>Frequency of a stored tree over that of its topology, '
                'times 2<sup><i>n</i>−1</sup></th><th>The furthest from 1, in standard errors</th></tr>\n')
        for r in yule:
            out += (f'<tr><td>{r["taxa"]}</td><td>{r["topologies"]}</td><td>{r["topologyWorst"]:.5f}</td>'
                    f'<td>{r["storedVisited"]} of {r["stored"]}</td><td>{r["shareMin"]:.2f} to {r["shareMax"]:.2f}</td>'
                    f'<td>{r["shareZ"]:.1f}</td></tr>\n')
        out += '</table>\n'
        if fossil:
            out += ('<table>\n<tr><th>Fossilized birth-death, sampled ancestors <i>k</i></th><th>Sampled</th>'
                    '<th>From the density on unoriented trees</th><th>From that density × 2<sup>−<i>k</i></sup></th>'
                    '<th>From that density × 2<sup><i>k</i></sup></th></tr>\n')
            for r in fossil["byAncestors"]:
                out += (f'<tr><td>{r["k"]}</td><td>{r["sampled"]:.4f}</td><td>{r["density"]:.4f}</td>'
                        f'<td>{r["half"]:.4f}</td><td>{r["double"]:.4f}</td></tr>\n')
            out += (f'</table>\n<p>Over the {fossil["topologies"]} topologies of the three taxa, a sampled ancestor being part '
                    f'of the topology, the largest difference between a sampled frequency and the one from the density is '
                    f'{fossil["topologyWorst"]:.5f}.</p>\n')
    return out


class Definitions:
    """The definitions pages, one from each Markdown file of `SOURCES`. The Markdown they read: headings, paragraphs,
    pipe tables, `-` and `1.` lists, one level deep, `>` boxes, code spans, bold, italics, links and
    mathematics between dollars. Its links, all of which work on GitHub too, are checked:

    - [`name`](../PhyloLean/X/Y.lean): the declaration `name` of that file, by its full name, the
      name without `PhyloLean.` or `PhyloLean.Spec.`, or its last components. It is linked to its line.
      The render fails if the file has no such declaration or several, and if a code span outside
      a link is the name of a declaration of the library that is linked on none of the pages;
    - [Author year](../references.bib#key): an entry of the bibliography, under its label;
    - the other files of `SOURCES`, by their relative path, with a section: the page made from it;
    - the pages of the site by their full address, the files of the repository, sections of the page."""

    # the Markdown file in docs/, the page made from it, its title, and its name in the menu of the pages
    SOURCES = [
        ("definitions.md", "definitions.html", "Definitions", "The definitions"),
        ("definitions-tree-priors.md", "definitions-tree-priors.html", "Tree priors · Definitions", "Tree priors"),
        ("definitions-coalescent.md", "definitions-coalescent.html", "The coalescent · Definitions", "The coalescent"),
        ("definitions-birth-death.md", "definitions-birth-death.html", "Birth-death processes · Definitions",
         "Birth-death processes"),
        ("definitions-substitution.md", "definitions-substitution.html", "Substitution models · Definitions",
         "Substitution models and other distributions"),
    ]

    SITE = "https://codephylo.github.io/phylolean/"
    TOKEN = re.compile(r"\[(?P<text>(?:`[^`]*`|[^\]`])+)\]\((?P<href>[^)\s]+)\)|`(?P<code>[^`]+)`"
                       r"|\$(?P<math>[^$]+)\$|\*\*(?P<bold>.+?)\*\*|\*(?P<em>[^*\s][^*]*)\*", re.S)

    def __init__(self, m, commit, pages):
        self.ref = commit or "main"
        self.pages = pages
        self.labels = {r["key"]: r["label"] for r in m["references"]}
        self.declarations = m["declarations"]
        self.by_file = {}
        for d in self.declarations:
            self.by_file.setdefault(d["module"].replace(".", "/") + ".lean", []).append(d)
        self.problems, self.linked, self.plain, self.anchors = [], set(), set(), set()
        self.html = {"docs/" + md: html for md, html, _, _ in self.SOURCES}
        self.cross = []     # (the file that links, the page linked, its section)

    def declaration(self, name, path):
        ds = self.by_file.get(path, [])
        found = ([d for d in ds if d["lean"] in (name, "PhyloLean." + name, "PhyloLean.Spec." + name)]
                 or [d for d in ds if d["lean"].endswith("." + name)])
        if len(found) != 1:
            self.problems.append(f"{path} has no declaration {name}" if not found else
                                 f"{name} is ambiguous in {path}: " + ", ".join(d["lean"] for d in found))
            return "#"
        self.linked |= {name, found[0]["lean"]}
        return f'{REPO}/blob/{self.ref}/{path}#L{found[0]["line"]}'

    def target(self, text, href):
        if href.startswith("#"):
            self.anchors.add(href[1:])
            return href
        if href.startswith(self.SITE):
            page = href[len(self.SITE):] or "./"
            if page != "./" and page.split("#")[0] not in self.pages:
                self.problems.append(f"the site has no page {page}")
            return page
        if re.match(r"https?://", href):
            return href
        path, _, key = href.partition("#")
        path = os.path.normpath(os.path.join("docs", path)).replace(os.sep, "/")
        if path in self.html:
            if key:
                self.cross.append((self.source, self.html[path], key))
            return self.html[path] + (f"#{key}" if key else "")
        if path == "references.bib":
            if self.labels.get(key) != text:
                self.problems.append(f"[{text}] is not the label of {key!r} in references.bib"
                                     + (f": {self.labels[key]}" if key in self.labels else ""))
            return f"references.html#{key}"
        if path.startswith("PhyloLean/") and re.fullmatch(r"`[^`]+`", text):
            return self.declaration(text[1:-1], path)
        if not os.path.exists(os.path.join(ROOT, path)):
            self.problems.append(f"no file {path}")
        return f"{REPO}/blob/{self.ref}/{path}" + (f"#{key}" if key else "")

    def inline(self, s):
        def token(t):
            if t["href"]:
                href = self.target(t["text"], t["href"])
                return f'<a href="{esc(href)}">{code(t["text"])}</a>'
            if t["code"]:
                self.plain.add(t["code"])
                return f'<code>{esc(t["code"])}</code>'
            if t["math"]:
                return f'<span class="math">{esc(t["math"])}</span>'
            return f'<b>{self.inline(t["bold"])}</b>' if t["bold"] else f'<i>{self.inline(t["em"])}</i>'
        out, at = "", 0
        for t in self.TOKEN.finditer(s):
            out += esc(s[at:t.start()]) + token(t)
            at = t.end()
        return out + esc(s[at:])

    def block(self, b):
        lines = b.split("\n")
        h = re.match(r"(#+) (.*)", b)
        if h:
            slug = re.sub(r"[^\w\- ]", "", h[2].lower()).replace(" ", "-")
            self.ids.add(slug)
            return f'<h{len(h[1])} id="{slug}">{self.inline(h[2])}</h{len(h[1])}>'
        if b.startswith("> "):
            return f'<div class="hint">{self.inline(chr(10).join(l.removeprefix(">").lstrip() for l in lines))}</div>'
        if b.startswith("|"):
            rows = [[self.inline(c.strip()) for c in l.strip().strip("|").split("|")] for l in lines]
            if len({len(r) for r in rows}) != 1:
                self.problems.append(f"a table with rows of different lengths: {lines[0]}")
            cells = lambda r, t: "<tr>" + "".join(f"<{t}>{c}</{t}>" for c in r) + "</tr>\n"
            return (f'<table class="defs c{len(rows[0])}">\n' + cells(rows[0], "th")
                    + "".join(cells(r, "td") for r in rows[2:]) + "</table>")
        item = re.match(r"(-|\d+\.) ", b)
        if item:
            items = re.split(r"\n(?=(?:-|\d+\.) )", b)
            body = "".join(f"<li>{self.inline(re.sub(r'^(-|[0-9]+[.]) ', '', i))}</li>\n" for i in items)
            return (f"<ul>\n{body}</ul>" if item[1] == "-"
                    else f'<ol start="{item[1][:-1]}">\n{body}</ol>')
        return f"<p>{self.inline(b)}</p>"

    def render(self):
        """The pages, by file name."""
        with open(os.path.join(ROOT, "site", "definitions.template.html"), encoding="utf-8") as h:
            template = h.read()
        out, ids = {}, {}
        for md, html, title, _ in self.SOURCES:
            self.source, self.anchors, self.ids = md, set(), set()
            with open(os.path.join(ROOT, "docs", md), encoding="utf-8") as h:
                blocks = [b.strip("\n") for b in re.split(r"\n\s*\n", h.read().strip())]
            body = "\n\n".join(self.block(b) for b in blocks)
            self.problems += [f"{md}: no section #{a}" for a in sorted(self.anchors - self.ids)]
            ids[html] = self.ids
            menu = " · ".join(f'<a href="{h}"' + (' aria-current="page"' if h == html else "") + f">{esc(name)}</a>"
                              for _, h, _, name in self.SOURCES)
            out[html] = (template.replace("<!--SOURCE-->", f"{REPO}/blob/{self.ref}").replace("<!--FILE-->", md)
                         .replace("<!--TITLE-->", esc(title)).replace("<!--MENU-->", menu)
                         .replace("<!--BODY-->", body))
        self.problems += [f"{md}: {page} has no section #{a}" for md, page, a in self.cross if a not in ids[page]]
        names = {d["lean"].removeprefix("PhyloLean.").removeprefix("Spec.") for d in self.declarations}
        self.problems += [f"`{n}` is a declaration of the library, and is linked on none of the pages"
                          for n in sorted((self.plain & names) - self.linked)]
        if self.problems:
            sys.exit("render-site: the definitions pages: " + "; ".join(self.problems))
        return out


def main(map_path, check_path, out, commit, ref_path=None, engine_reports=(), sampling=None, likelihood=(),
         through=()):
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
            # above five taxa the page has the tree by name and size, and no list of the taxa: the
            # Newick string and the ages are in reference-densities.json
            taxa = x["newick"].count(",") + 1
            large = taxa > 5
            examples.setdefault(x.get("binding"), []).append({
                "tree": x["tree"], "newick": None if large else x["newick"], "taxa": taxa,
                "arguments": {k: v for k, v in x["arguments"].items() if not (large and k == "taxa")},
                "logDensity": x["logDensity"], "theorem": x["theorem"],
                "logDensityOriented": x.get("logDensityOriented"),
                "orientedBinding": x.get("orientedBinding"),
                # linked only when the name is unambiguous in the sources
                "theoremSource": src(*where[0]) if len(where) == 1 else None})

    def law(e):
        l = e.get("law")
        if not l:
            return None
        return dict({k: l[k] for k in ("theorem", "statement", "mentions", "where",
                                        "reference", "normaliser")},
                    source=src(l.get("module"), l.get("line")),
                    # the formulas, generated by the exporter from the statements of the display
                    # theorems (PhyloLean/Spec/Latex.lean); none is written by hand
                    display=[dict({k: d.get(k, "") for k in ("theorem", "statement", "latex", "kind",
                                                       "measure")},
                                  source=src(d.get("module"), d.get("line")))
                             for d in l.get("display", [])],
                    displayPending=l.get("displayPending"),
                    names={q: src(n.get("module"), n.get("line")) for q, n in l["names"].items()})

    def tree_space(e):
        """How a binding that is a law on trees is carried to oriented trees
        (PhyloLean/Spec/Oriented.lean): `density`, a `PSDistribution` on time-trees, which has the
        oriented form `PSDistribution.oriented`; `ancestors`, a law on sampled-ancestor trees;
        `rootAge`, a kernel into time-trees; None for a law that is not on trees."""
        t = (e.get("leanType") or "").split("→")[-1]
        if "PhyloLean.TimeTree" in t:
            return "density" if "PSDistribution" in t else "rootAge"
        if "PhyloLean.SATree" in t:
            return "ancestors"
        return None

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
               "nested": r["nested"], "status": r["status"], "reason": r.get("reason"),
               "unformalisedForms": r.get("unformalisedForms", []), "lean": []}
        for x in r["lean"]:
            e = entries.get(x["lean"], {})
            row["lean"].append({
                "lean": x["lean"], "status": x["status"], "note": x["note"], "omitted": x["omitted"],
                "leanType": e.get("leanType"), "arguments": e.get("arguments", []),
                "argumentTypes": e.get("argumentTypes", []), "data": e.get("data", []),
                "constraint": e.get("constraint"), "doc": e.get("doc"),
                "source": src(e.get("module"), e.get("line")),
                "sources": e.get("sources", []),
                "law": law(e), "examples": examples.get(x["lean"], []),
                "treeSpace": tree_space(e),
                "failures": about(x["lean"], check["failures"]),
                "findings": about(x["lean"], check["findings"])})
        rows.append(row)

    bindings = list({l["lean"]: l for r in rows for l in r["lean"]}.values())
    site = dict(check["summary"], **library_size(), commit=commit,
                phylospecVersion=check.get("phylospecVersion"),
                # what the landing page counts: the bindings with a generated formula, the reference
                # log-densities and the bindings they cover, and the accepted narrowings
                bindings=len(bindings),
                displayedBindings=sum(1 for l in bindings if l["law"] and l["law"]["display"]),
                examples=sum(len(l["examples"]) for l in bindings),
                exampleBindings=sum(1 for l in bindings if l["examples"]),
                exampleNames=sorted(l["lean"].split(".")[-1] for l in bindings if l["examples"]),
                orientedBindings=sum(1 for l in bindings if l["treeSpace"] == "density"),
                treeBindings=sum(1 for l in bindings if l["treeSpace"]),
                acceptedNarrowings=len({s for l in bindings for s in l["findings"]
                                        if s.startswith("ACCEPTED ")}),
                # the components, overloads and generators, with a narrowing: the navigator's filter
                narrowedComponents=sum(1 for r in rows if any(s.startswith("ACCEPTED ") for l in r["lean"]
                                                              for s in l["findings"])))
    if os.path.exists(out):
        shutil.rmtree(out)
    shutil.copytree(os.path.join(ROOT, "site"), out)
    os.remove(os.path.join(out, "engines.template.html"))
    os.remove(os.path.join(out, "tree-priors.template.html"))
    os.remove(os.path.join(out, "engine.template.html"))
    os.remove(os.path.join(out, "likelihoods.template.html"))
    os.remove(os.path.join(out, "sampled-trees.template.html"))
    os.remove(os.path.join(out, "references.template.html"))
    os.remove(os.path.join(out, "definitions.template.html"))
    if engine_reports:
        with open(os.path.join(out, "tree-priors.html"), "w", encoding="utf-8") as h:
            h.write(tree_priors_page(engine_reports, commit, m))
        for engine, reps in engine_reports_of(engine_reports).items():
            with open(os.path.join(out, engine_file(engine)), "w", encoding="utf-8") as h:
                h.write(engine_page(engine, reps, commit))
    with open(os.path.join(out, "engines.html"), "w", encoding="utf-8") as h:
        h.write(engines_page(engine_reports, likelihood, commit, through))
    # an engine given its model by PhyloSpec: a page as for an engine, and no column of the table by engine
    for engine, reps in engine_reports_of(through).items():
        with open(os.path.join(out, engine_file(engine)), "w", encoding="utf-8") as h:
            h.write(engine_page(engine, reps, commit))
    with open(os.path.join(out, "likelihoods.html"), "w", encoding="utf-8") as h:
        h.write(likelihoods_page(likelihood, commit))
    with open(os.path.join(out, "index.html"), "w", encoding="utf-8") as h:
        h.write(landing_page(site, engine_reports, commit, ref_path))
    with open(os.path.join(out, "sampled-trees.html"), "w", encoding="utf-8") as h:
        h.write(sampling_page(sampling, commit))
    with open(os.path.join(out, "references.html"), "w", encoding="utf-8") as h:
        h.write(references_page(m, commit))
    # tree-priors.html is a page of the site even when this render was given no engine reports
    pages = ({f for f in os.listdir(out) if f.endswith(".html")} | {"tree-priors.html"}
             | {html for _, html, _, _ in Definitions.SOURCES})
    for name, page in Definitions(m, commit, pages).render().items():
        with open(os.path.join(out, name), "w", encoding="utf-8") as h:
            h.write(page)
    os.makedirs(os.path.join(out, "data"), exist_ok=True)
    shutil.copyfile(os.path.join(ROOT, "references.bib"), os.path.join(out, "data", "references.bib"))
    if ref_path:
        # the reference log-densities, for engines to download, each with the sources of its law:
        # those of the binding, or of the declaration that the case names
        refs = {r["key"]: r for r in m["references"]}

        def sources_of(name):
            if name in entries:
                return entries[name]["sources"]
            keys = [k for c in m["citations"] if any(d["lean"] == name for d in c["declarations"])
                    for k in c["keys"]]
            return [refs[k] for k in dict.fromkeys(keys)]
        cases = json.load(open(ref_path, encoding="utf-8"))
        for x in cases:
            x["sources"] = [{"key": s["key"], "reference": s["reference"], "doi": s["doi"]}
                            for s in sources_of(x.get("binding"))]
        with open(os.path.join(out, "data", "reference-densities.json"), "w", encoding="utf-8") as h:
            json.dump(cases, h, ensure_ascii=False, indent=1)
            h.write("\n")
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
    engines = []
    if "--engines" in a:
        for x in a[a.index("--engines") + 1:]:
            if x.startswith("--"):
                break
            engines.append(x)
    sampling = []
    if "--sampling" in a:
        i = a.index("--sampling")
        while i + 1 < len(a) and not a[i + 1].startswith("--"):
            sampling.append(a.pop(i + 1))
    likelihood = []
    if "--likelihood" in a:
        i = a.index("--likelihood")
        while i + 1 < len(a) and not a[i + 1].startswith("--"):
            likelihood.append(a.pop(i + 1))
    through = []
    if "--through" in a:
        i = a.index("--through")
        while i + 1 < len(a) and not a[i + 1].startswith("--"):
            through.append(a.pop(i + 1))
    main(a[0], a[1], a[2], commit, ref_path, engines, sampling, likelihood, through)
