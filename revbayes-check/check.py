#!/usr/bin/env python3
"""RevBayes's tree priors against phylolean's reference densities.

Usage: check.py reference-densities.json path/to/rb [--strict] [--json report.json] [--build NOTE]

Writes a Rev script that builds each tree prior of the reference suite (`lake exe phylospec-ref`)
for which RevBayes has a distribution, clamps the reference tree and prints `lnProbability()`,
runs it with the given `rb`, and compares the values with the reference log-densities, on labelled
unoriented trees (`logDensity`), and with the log-densities of the same laws carried to labelled
oriented trees (`logDensityOriented`), the reference less (n-1) log 2.

A family of cases is one of the two when every difference is below 1e-9. The cases are
run in a few Rev scripts; an error ends a script, and the case it ended on is tried alone with up
to 3 seeds, because `x ~ dn…` draws a tree before the reference tree is clamped and that draw can fail. For dnBDP with
condition "time" or "survival" the reference, which is the density given the root age and the
number of taxa, is multiplied by the probability of that number of taxa (see `log_prob_n`).
With --strict the exit code is 1 unless every family is in the state recorded in EXPECTED, a family
of KNOWN differs by the amount recorded, and every
family recorded there was compared.
"""
import json
import math
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
import sys
import tempfile

TOL = 1e-9
REFERENCE = "is the reference"
ORIENTED = "is the reference over 2^(n-1): the density on oriented trees"
DIFFERS = "DIFFERS"
NO_VALUE = "no value: RevBayes stops with an error"

SEEDS = 3       # seeds tried before a case is given up as having no value
T_END = 100.0   # dfExponential is defined on [t0, t1] only: an age beyond every tree of the suite

EXPECTED = {}
# The families that differ from the reference by a known amount that is not a constant, and what it
# is. The check fails under --strict when the difference of a case is another.
KNOWN = {}
NOTES = {}


def expect(family, state, note=None):
    EXPECTED[family] = state
    if note:
        NOTES[family] = note


COAL = "Coalescent(populationSize, taxa) vs dnCoalescent"
COAL_D = "Coalescent(populationSize, dated taxa) vs dnCoalescent"
EXP_POS = "Coalescent(exponentialPopulationFunction, growthRate ≥ 0) vs dnCoalescentDemography(dfExponential)"
EXP_NEG = "Coalescent(exponentialPopulationFunction, growthRate < 0) vs dnCoalescentDemography(dfExponential)"
PLATEAU = "exponential plateau: Coalescent(expansionPopulationFunction) vs dnCoalescentDemography(dfConstant, dfExponential)"
SKY = "SkylineCoalescent(populationSizes, groupSizes) vs dnCoalescentSkyline(method=events)"
SKY_T = "SkylineCoalescent(populationSizes, changeTimes) vs dnCoalescentSkyline(method=specified)"
SKY_TD = "SkylineCoalescent(populationSizes, changeTimes, dated taxa) vs dnCoalescentSkyline(method=specified)"
BD = "BirthDeath(…, rootAge) vs dnBDP(rootAge, condition=%s)"
BD_EQ = "BirthDeath(…, rootAge), deathRate = birthRate vs dnBDP(rootAge, condition=%s)"

FBD = "FossilizedBirthDeath given the taxa and ages, %s vs dnFBDP(%s, condition=%s)"

AT_CHANGE = ", a coalescence at a change time"
DATED_ONE = ", dated taxa, one function"
DATED_TWO = ", dated taxa, as two pieces"

for f in (COAL, COAL_D, EXP_POS, EXP_POS + DATED_TWO, PLATEAU, SKY, SKY_T, SKY_TD):
    expect(f, REFERENCE)
for f in (SKY_T, SKY_TD):
    expect(f + AT_CHANGE, DIFFERS,
           "One tree, with a coalescence exactly at a change time: RevBayes takes the size on the younger side "
           "there and the reference the size on the older side, so they differ by the log of the ratio of the "
           "two sizes (log 4 here). Such trees have probability 0; this is a convention, not a difference "
           "between the densities.")
for f in (EXP_POS, EXP_NEG):
    expect(f + DATED_ONE, NO_VALUE,
           "dnCoalescentDemography with a single demographic function and no change point stops with "
           "\"Vector index out of range: 0 of 0\" when the taxa are dated. The same size given as two "
           "pieces with a change point is evaluated.")
expect(EXP_NEG + DATED_TWO, DIFFERS, "As with taxa at the present: RevBayes = reference + log Z.")
KNOWN[EXP_NEG] = KNOWN[EXP_NEG + DATED_TWO] = "log Z, Z the probability that the coalescent completes"
expect(EXP_NEG, DIFFERS,
       "RevBayes = reference + log Z, with Z < 1 the probability that the coalescent completes: "
       "the density is not divided by Z, so when the growth rate or the size is sampled the posterior is "
       "multiplied by Z on the negative side only. (dfExponential ends at its t1, here %g, where the size is "
       "N0 e^{-g t1}; Z is that of the size continued beyond.)" % T_END)
expect(BD % "nTaxa", REFERENCE)
expect(BD % "survival", REFERENCE + ", times the probability of n taxa given survival")
expect(BD % "time", REFERENCE + ", times the probability of n taxa")
for form, age in (("origin", "originAge"), ("rootAge", "rootAge")):
    # dnFBDP is a density of the tree and the sampling ages jointly; the reference is the law of the
    # tree given the ages, and is multiplied by the density of the ages before the comparison
    expect(FBD % (form, age, "time"), REFERENCE + ", times the density of the sampling ages")
    expect(FBD % (form, age, "sampling"), REFERENCE + ", times the density of the sampling ages given a sample")
    expect(FBD % (form, age, "survival"), DIFFERS,
           "Against the reference times the density of the sampling ages given a sample at the present: "
           "RevBayes = that + log rho for each lineage at the start (one from the origin, two from the "
           "root), and is equal to it at rho = 1. pSurvival(age, 0) is (1 - E(age)) / (1 - E(0)), and 1 - E(0) is "
           "rho, so the density is divided by the probability of a sample at the present over rho: it "
           "integrates to rho, or rho^2, not 1.")
    KNOWN[FBD % (form, age, "survival")] = "log rho for each lineage at the start"
for cond in ("nTaxa", "survival", "time"):
    expect(BD_EQ % cond, NO_VALUE,
           "`x ~ dnBDP(lambda, mu, …)` with mu = lambda stops with \"Unexpected number of taxa … in tree "
           "simulation\": the tree drawn to initialise the node cannot be simulated, so the density is "
           "not reached. On two taxa the tree is drawn and the density is nan.")


def named(call):
    return {k: float(v) for k, v in re.findall(r"(\w+)=([-+0-9.eE]+)", call)}


def log_prob_n(b, d, rho, t, n, survival):
    """log P(n sampled taxa at the present | two lineages at the root age t), and given that both
    lineages have sampled descendants when `survival`."""
    r = b - d
    if abs(r) < 1e-12:
        p0 = 1 - rho / (1 + rho * b * t)
        u = rho * b * t / (1 + rho * b * t)
    else:
        e = math.exp(-r * t)
        den = rho * b + (b * (1 - rho) - d) * e
        p0 = 1 - rho * r / den
        u = rho * b * (1 - e) / den
    lp = math.log(n - 1) + 2 * math.log1p(-u) + (n - 2) * math.log(u)
    return lp if survival else lp + 2 * math.log1p(-p0)


def internal_ages(newick):
    """The ages of the internal nodes of a Newick tree, the youngest tip at age 0."""
    tips, inner = [], []
    pos = 0

    def parse(depth):
        nonlocal pos
        is_inner = newick[pos] == "("
        start = pos
        if is_inner:                # find the end of the children, to read this node's length first
            level = 0
            while True:
                level += {"(": 1, ")": -1}.get(newick[pos], 0)
                pos += 1
                if level == 0:
                    break
        m = re.match(r"[^(),;:]*(?::([-+0-9.eE]+))?", newick[pos:])
        here = depth + (float(m.group(1)) if m.group(1) else 0.0)
        end = pos + m.end()
        if is_inner:
            inner.append(here)
            pos = start + 1
            while True:
                parse(here)
                if newick[pos] != ",":
                    break
                pos += 1
        else:
            tips.append(here)
        pos = end

    parse(0.0)
    top = max(tips)
    return [top - d for d in inner]


def rev(x):
    return repr(float(x))


def vec(xs):
    return "[" + ", ".join(rev(x) for x in xs) + "]"


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: check.py reference-densities.json path/to/rb [--strict] [--json report.json]")
    strict = "--strict" in sys.argv[3:]
    json_path = sys.argv[sys.argv.index("--json") + 1] if "--json" in sys.argv[3:] else None
    cases = json.load(open(sys.argv[1]))
    work = tempfile.mkdtemp(prefix="revbayes-check-")
    head = ['setOption("outputPrecision", 17)']
    rows, skipped, trees = [], {}, {}

    def skip(what):
        skipped[what] = skipped.get(what, 0) + 1

    def add(family, c, dist, shift=0.0, late=(), known=None):
        # `late`: (variable, value for the draw of a tree, value for the density)
        # `known`: for a family of KNOWN, what RevBayes less the reference is on this case
        i = len(rows)
        rows.append(dict(family=family, tree=c["tree"], un=c["logDensity"] + shift, known=known,
                         ori=c["logDensityOriented"] + shift, rb=None, error="",
                         rev=[l for v, a, _ in late for l in ("%s ~ dnUniform(0.0, 1.0E9)" % v, "%s.setValue(%s)" % (v, a))]
                         + ["x ~ %s" % dist, "x.clamp(%s)" % trees[c["tree"]]]
                         + ["%s.setValue(%s)" % (v, b) for v, _, b in late] + [
                              'print("CASE", %d, x.lnProbability())' % i]))

    for c in cases:
        if "logDensityOriented" not in c:
            continue    # not a tree prior
        a = c["arguments"]
        dist = c["distribution"].split(".")[-1]
        name = c["tree"]
        if name not in trees:
            path = os.path.join(work, name + ".nwk")
            open(path, "w").write(c["newick"] + "\n")
            trees[name] = "t_" + name
            head.append('t_%s <- readTrees("%s")[1]' % (name, path))
            head.append("taxa_%s <- t_%s.taxa()" % (name, name))
        taxa = "taxa=taxa_" + name
        pop = a.get("populationSize")
        if dist == "Coalescent" and isinstance(pop, float):
            add(COAL_D if "taxa" in a else COAL, c, "dnCoalescent(theta=%s, %s)" % (rev(pop), taxa))
        elif dist == "Coalescent":
            q = named(pop)
            if pop.startswith("exponentialPopulationFunction") and "ancestralPopulationSize" not in q:
                n0, g = q["populationSize"], q["growthRate"]
                family = EXP_NEG if g < 0 else EXP_POS
                end = rev(n0 * math.exp(-g * T_END))
                # at g < 0 a tree is drawn at the constant size n0 and the size then changed: the draw
                # at g completes with probability Z only, about e^-8 on 100 taxa
                one = ("dnCoalescentDemography([dfExponential(N0=%s, N1=%s, t0=0.0, t1=%s)], %s)"
                       % (rev(n0), "n1" if g < 0 else end, rev(T_END), taxa))
                late = [("n1", rev(n0), end)] if g < 0 else ()
                if "taxa" in a:
                    h = T_END / 2
                    mid = n0 * math.exp(-g * h)
                    add(family + DATED_ONE, c, one, late=late)
                    add(family + DATED_TWO, c, known=c.get("logNormaliser"), late=[("nm", rev(n0), rev(mid)), ("n1", rev(n0), end)] if g < 0 else (), dist=
                        "dnCoalescentDemography([dfExponential(N0=%s, N1=%s, t0=0.0, t1=%s), "
                        "dfExponential(N0=%s, N1=%s, t0=%s, t1=%s)], changePoints=[%s], %s)"
                        % (rev(n0), "nm" if g < 0 else rev(mid), rev(h), "nm" if g < 0 else rev(mid),
                           "n1" if g < 0 else end, rev(h), rev(T_END),
                           rev(h), taxa))
                else:
                    add(family, c, one, late=late, known=c.get("logNormaliser"))
            elif pop.startswith("expansionPopulationFunction") and "ancestralPopulationSize" not in q:
                # growth at rate g up to the size N_C, reached at age x and kept since
                nc, g, x = q["populationSize"], q["growthRate"], q["transitionAge"]
                add(PLATEAU, c,
                    "dnCoalescentDemography([dfConstant(%s), dfExponential(N0=%s, N1=%s, t0=%s, t1=%s)], "
                    "changePoints=[%s], %s)"
                    % (rev(nc), rev(nc), rev(nc * math.exp(-g * (T_END - x))), rev(x), rev(T_END), rev(x), taxa))
            else:
                skip("Coalescent(%s%s)" % (pop.split("(")[0],
                                           ", ancestralPopulationSize" if "ancestralPopulationSize" in q else ""))
        elif dist == "SkylineCoalescent" and "groupSizes" in a:
            add(SKY, c, 'dnCoalescentSkyline(theta=%s, events_per_interval=[%s], method="events", %s)'
                % (vec(a["populationSizes"]), ", ".join(str(int(g)) for g in a["groupSizes"]), taxa))
        elif dist == "SkylineCoalescent":
            if not a["changeTimes"]:
                add(SKY_TD if "taxa" in a else SKY_T, c,
                    "dnCoalescent(theta=%s, %s)" % (rev(a["populationSizes"][0]), taxa))
            else:
                at = any(abs(h - t) < 1e-9 for h in internal_ages(c["newick"]) for t in a["changeTimes"])
                add((SKY_TD if "taxa" in a else SKY_T) + (AT_CHANGE if at else ""), c,
                    'dnCoalescentSkyline(theta=%s, times=%s, method="specified", %s)'
                    % (vec(a["populationSizes"]), vec(a["changeTimes"]), taxa))
        elif dist == "BirthDeath" and "rootAge" in a:
            b, d, rho, t = a["birthRate"], a["deathRate"], a["samplingProbability"], a["rootAge"]
            n = c["newick"].count(",") + 1
            for cond in ("nTaxa", "survival", "time"):
                shift = 0.0 if cond == "nTaxa" else log_prob_n(b, d, rho, t, n, cond == "survival")
                add((BD_EQ if b == d else BD) % cond, c, 'dnBDP(lambda=%s, mu=%s, rho=%s, rootAge=%s, condition="%s", %s)'
                    % (rev(b), rev(d), rev(rho), rev(t), cond, taxa), shift)
        elif (dist == "FossilizedBirthDeathGivenOrigin" or dist == "FossilizedBirthDeath" and "rootAge" in a):
            lam, mu, psi, rho = (a["speciationRate"], a["extinctionRate"], a["serialSamplingRate"],
                                 a["samplingProbability"])
            root = "rootAge" in a
            t = a["rootAge"] if root else a["origin"]
            n = len(re.findall(r"[(,]\s*[A-Za-z]", c["newick"]))
            c1 = math.sqrt((lam - mu - psi) ** 2 + 4 * lam * psi)
            c2 = -(lam - mu - 2 * lam * rho - psi) / c1
            e = math.exp(-c1 * t)
            p0 = (lam + mu + psi - c1 * ((1 + c2) - e * (1 - c2)) / ((1 + c2) + e * (1 - c2))) / (2 * lam)
            log_g = -2 * math.log(math.exp(-c1 * t / 2) * (1 - c2) + math.exp(c1 * t / 2) * (1 + c2))
            # the probability of a sample at the present, without removal
            extant = rho * (lam - mu) / (lam * rho + (lam * (1 - rho) - mu) * math.exp((mu - lam) * t))
            lineages = 2 if root else 1
            # the density of the ages under the labelled law: the normaliser times 2^(n-1)/n!, and
            # g(R)^2 for the two lineages at the root
            ages = (n - 1) * math.log(2) - math.lgamma(n + 1) + c["logNormaliser"] + (2 * log_g if root else 0.0)
            for cond, given in (("time", 0.0), ("sampling", math.log(1 - p0)), ("survival", math.log(extant))):
                add(FBD % ("rootAge" if root else "origin", "rootAge" if root else "originAge", cond), c,
                    'dnFBDP(%s=%s, lambda=%s, mu=%s, psi=%s, rho=%s, condition="%s", %s)'
                    % ("rootAge" if root else "originAge", rev(t), rev(lam), rev(mu), rev(psi), rev(rho), cond, taxa),
                    ages - lineages * given, known=lineages * math.log(rho) if cond == "survival" else None)
        elif dist in ("BirthDeath", "Yule"):
            skip("%s(%s) without a root age (dnBDP is given a root age or an origin)" % (dist, ", ".join(a)))
        else:
            skip("%s(%s)" % (dist, ", ".join(a)))
    # The cases are run in a few scripts, one for each processor, each case under seed 1. An error
    # in Rev ends a script: the case it ended on is then run alone, and the script is run again
    # from the case after it, so that rb is started once for each batch and for each error
    # `x ~ dn…` draws a tree before the reference tree is clamped, and the draw can fail, so a case
    # that fails is tried alone with several seeds
    rb = os.path.abspath(os.path.expanduser(sys.argv[2]))

    def rb_run(name, ids, seed):
        script = os.path.join(work, name + ".Rev")
        lines = list(head)
        for i in ids:
            lines += ["seed(%d)" % seed] + rows[i]["rev"]
        open(script, "w").write("\n".join(lines + ["q()"]) + "\n")
        out = subprocess.run([rb, script], capture_output=True, text=True, cwd=work).stdout
        got = {int(m.group(1)): m.group(2) for m in re.finditer(r"CASE\s+(\d+)\s+(\S+)", out)}
        e = re.search(r"Error:\s*(.*)", out)
        return got, (e.group(1).strip() if e else "no output")

    def record(i, text):
        r = rows[i]
        r["rb"] = float(text)
        if not math.isfinite(r["rb"]):      # nan or an infinity is no value
            r["rb"], r["error"] = None, "RevBayes prints " + text

    def batch(k, ids):
        part = 0
        while ids:
            part += 1
            got, error = rb_run("batch%d_%d" % (k, part), ids, 1)
            done = 0
            while done < len(ids) and ids[done] in got:
                record(ids[done], got[ids[done]])
                done += 1
            if done < len(ids):     # the script ended on this case
                i = ids[done]
                rows[i]["error"] = error
                for attempt in range(2, SEEDS + 1):
                    got, error = rb_run("case%d" % i, [i], attempt)
                    if i in got:
                        record(i, got[i])
                        break
                    rows[i]["error"] = error
                done += 1
            ids = ids[done:]

    workers = os.cpu_count() or 1
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(lambda k: batch(k, list(range(k, len(rows), workers))), range(workers)))
    version = subprocess.run([sys.argv[2], "--version"], capture_output=True, text=True).stdout.strip()
    version = version.splitlines()[0] if version else ""
    if "--build" in sys.argv[3:]:     # what the binary was built from, when it is not a release
        version += " (" + sys.argv[sys.argv.index("--build") + 1] + ")"
    print("RevBayes " + (version or "(version not printed)"))

    moved = False
    report = []
    families = {}
    for r in rows:
        families.setdefault(r["family"], []).append(r)
    for family, rs in families.items():
        print("\n" + family)
        print("  %-8s %22s %22s %22s %14s %14s" % ("tree", "RevBayes", "reference", "oriented", "RB-ref.", "RB-orient."))
        for r in rs:
            if r["rb"] is None:
                print("  %-8s %22s %22.15f %22.15f   %s" % (r["tree"], "no value", r["un"], r["ori"], r["error"][:90]))
            else:
                print("  %-8s %22.15f %22.15f %22.15f %14.3e %14.3e"
                      % (r["tree"], r["rb"], r["un"], r["ori"], r["rb"] - r["un"], r["rb"] - r["ori"]))
        ok = all(r["rb"] is not None and math.isfinite(r["rb"]) for r in rs)
        missing = sum(r["rb"] is None for r in rs)
        if 0 < missing < len(rs):   # a value for some cases only is no recorded state
            moved = True
            print("  !! no value for %d of %d cases" % (missing, len(rs)))
        if all(r["rb"] is None for r in rs):
            state = NO_VALUE
        elif ok and all(abs(r["rb"] - r["un"]) < TOL for r in rs):
            state = REFERENCE
        elif ok and all(abs(r["rb"] - r["ori"]) < TOL for r in rs):
            state = ORIENTED
        else:
            state = DIFFERS
        expected = EXPECTED.get(family, "nothing recorded for this family")
        print("  => " + state)
        report.append({"family": family,
                       "state": {REFERENCE: "reference", ORIENTED: "oriented", DIFFERS: "differs",
                                 NO_VALUE: "novalue"}[state],
                       "detail": expected[len(state) + 2:] if expected.startswith(state + ", ") else "",
                       "cases": len(rs), "note": NOTES.get(family, "")})
        if not expected.startswith(state):
            moved = True
            print("  !! expected: " + expected)
        elif expected != state:
            print("     (the reference %s)" % expected[len(state) + 2:])
        if family in NOTES:
            print("     " + NOTES[family])
        # a family that differs by a known amount: the difference is that amount, case by case
        if family in KNOWN:
            if all(r["rb"] is not None and r["known"] is not None for r in rs):
                worst = max(abs(r["rb"] - r["un"] - r["known"]) for r in rs)
                if worst < TOL:
                    print("     RevBayes - reference = %s, to %.1e" % (KNOWN[family], worst))
                else:
                    moved = True
                    print("  !! the difference is not %s: off by up to %.3e" % (KNOWN[family], worst))
            else:
                moved = True
                print("  !! the difference is not %s: a case has no value or no amount to compare with"
                      % KNOWN[family])
    if skipped:
        print("\nReference cases with no distribution used here in RevBayes, not compared:")
        for what, k in skipped.items():
            print("  %s: %d cases" % (what, k))
    if json_path:
        import datetime
        with open(json_path, "w", encoding="utf-8") as h:
            json.dump({"engine": "RevBayes", "version": version, "date": datetime.date.today().isoformat(),
                       "families": report,
                       "skipped": [{"what": what, "cases": k} for what, k in skipped.items()]},
                      h, ensure_ascii=False, indent=1)
            h.write("\n")
    # a comparison that is lost is a failure too: a family recorded in EXPECTED with no case compared
    lost = [family for family in EXPECTED if family not in families]
    if lost:
        print("\nRecorded in EXPECTED, with no case compared:")
        for family in lost:
            print("  !! " + family)
    if moved:
        print("\nA family is not in its recorded state.")
    sys.exit(1 if strict and (moved or lost) else 0)


if __name__ == "__main__":
    main()
