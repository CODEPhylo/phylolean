#!/usr/bin/env python3
"""RevBayes's tree priors against phylolean's reference densities.

Usage: check.py reference-densities.json path/to/rb [--strict] [--json report.json] [--build NOTE]

Writes a Rev script that builds each tree prior of the reference suite (`lake exe phylospec-ref`)
for which RevBayes has a distribution, clamps the reference tree and prints `lnProbability()`,
runs it with the given `rb`, and compares the values with the reference log-densities, on labelled
unoriented trees (`logDensity`), and with the log-densities of the same laws carried to labelled
oriented trees (`logDensityOriented`), the reference less (n-1) log 2.

A family of cases is one of the two when every difference is below 1e-9. The cases are
run in a few Rev scripts; an error ends a script, and the case it ended on has no value. The value
of RevBayes is compared as it is: nothing is taken off it or put on the reference.
With --strict the exit code is 1 unless every family is in the state recorded in EXPECTED, a family
of KNOWN differs by the amount recorded, a family of LOSES_DIGITS differs by more than the tolerance and by
less than its bound, and every family recorded in EXPECTED was compared.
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
# The qualifiers of the families of this check: a restriction of the cases of a family, after the
# name of its prior, which the report gives as a field of its own so that two families of one prior
# and one distribution of the engine are told apart
QUALIFIERS = ["deathRate = birthRate", "deathRate near birthRate", "individuals of a species sampled at different ages",
              "rates by epoch, deathRate = birthRate in an epoch", "extantSpecies = number of taxa"]


def qualifier(family):
    prior = family.partition(" vs ")[0]
    return next((q for q in QUALIFIERS if prior.endswith(", " + q)), "")


def unnamed(dist, arguments):
    """A reference case of a law of the library that has no name in PhyloSpec, in words."""
    if dist == "FossilizedBirthDeathGivenTaxa":
        return ("the fossilized birth-death prior given the numbers of extant and fossil taxa, the ages random "
                "(a law of the library with no name in PhyloSpec)")
    return "%s(%s)" % (dist, ", ".join(arguments))
REFERENCE = "is the reference"
ORIENTED = "is the reference over 2^(n-1): the density on oriented trees"
DIFFERS = "DIFFERS"
NO_VALUE = "no value: RevBayes stops with an error"

T_END = 100.0   # dfExponential is defined on [t0, t1] only: an age beyond every tree of the suite

EXPECTED = {}
# The families that differ from the reference by a known amount that is not a constant, and what it
# is. The check fails under --strict when the difference of a case is another.
KNOWN = {}
# The families whose cases have a death rate near the birth rate, on which RevBayes loses digits to
# cancellation, and what the difference is counted from (the reference, or the reference plus an amount
# computed with the case). The difference is a rounding error, which depends on the machine, so no amount is
# recorded: it is held below rounding_bound, and the check fails under --strict when a case is above it, and
# when every case is within the tolerance, the digits being there.
LOSES_DIGITS = {}
NOTES = {}


def near(b, d):
    """Whether the death rate is near the birth rate and not equal to it: a rule on the arguments alone."""
    return 0 < abs(b - d) <= 1e-4 * b


def rounding_bound(b, d, n):
    """The bound on a difference from lost digits: for each of the n taxa, a rounding error 2^-52 multiplied by
    b / |b - d|, which is what subtracting two numbers of that size that differ by about 1 does to it."""
    return n * 2.0 ** -52 * b / abs(b - d)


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
BD_NEAR = "BirthDeath(…, rootAge), deathRate near birthRate vs dnBDP(rootAge, condition=%s)"

# Diversified sampling: the number m of species at the present is an argument of the reference, and dnBDP
# takes it as the nearest integer to n/rho, so it is given rho = n/m
BD_DIV = "BirthDeathDiversified given the root age%s vs dnBDP(rootAge, samplingStrategy=diversified, condition=%s)"
DIV_ALL = ", extantSpecies = number of taxa"
DIV_EQ = ", deathRate = birthRate"
DIV_NEAR = ", deathRate near birthRate"

FBD = "FossilizedBirthDeath given the taxa and ages, %s vs dnFBDP(%s, condition=%s)"

# The density of the tree and the taxa jointly: the tree prior given the taxa and their ages times
# the law of the taxa, their number and ages, given a sample (on each side of the root, given the
# root age). Its reference is logDensity + logTaxaDensity of the case.
BD_JOINT = 'BirthDeath given the origin times the law of the number of taxa vs dnFBDP(originAge, psi=0, condition=sampling)'
BD_JOINT_EQ = BD_JOINT.replace(' vs ', ', deathRate = birthRate vs ')
BD_ROOT_JOINT = 'BirthDeath(…, rootAge) times the law of the number of taxa vs dnBDP(rootAge, condition=survival)'
BD_ROOT_JOINT_EQ = BD_ROOT_JOINT.replace(' vs ', ', deathRate = birthRate vs ')
BD_ROOT_JOINT_FBDP = ('BirthDeath(…, rootAge) times the law of the number of taxa vs '
                      'dnFBDP(rootAge, psi=0, condition=sampling)')
BD_ROOT_JOINT_FBDP_EQ = BD_ROOT_JOINT_FBDP.replace(' vs ', ', deathRate = birthRate vs ')
BD_JOINT_NEAR, BD_ROOT_JOINT_NEAR, BD_ROOT_JOINT_FBDP_NEAR = (
    family.replace(' vs ', ', deathRate near birthRate vs ') for family in (BD_JOINT, BD_ROOT_JOINT, BD_ROOT_JOINT_FBDP))
FBD_JOINT = 'FossilizedBirthDeath times the law of the taxa, %s vs dnFBDP(%s, condition=sampling)'

# The rates constant within epochs: lists from the present backwards, and the change times as the
# timeline of dnFBDP, which orders them the same way. rho is a scalar: at the present only.
FBD_EPOCH = "FossilizedBirthDeath given the taxa and ages, %s, rates by epoch vs dnFBDP(%s, timeline, condition=%s)"
FBD_EPOCH_JOINT = ('FossilizedBirthDeath times the law of the taxa, %s, rates by epoch vs '
                   'dnFBDP(%s, timeline, condition=sampling)')
# the same family on the cases with the death rate equal to the birth rate in an epoch, for the condition
# under which dnFBDP has no value there
FBD_EPOCH_EQ = FBD_EPOCH.replace("rates by epoch vs", "rates by epoch, deathRate = birthRate in an epoch vs")

# The birth-death prior with rates constant within epochs, the taxa all at the present: dnEpisodicBirthDeath,
# which is given a root age, and dnFBDP at psi = 0, given a root age or an origin. Both take the rates
# from the present backwards and the change times as ages.
BD_LAW = {True: "BirthDeath(…, rootAge)", False: "BirthDeath given the origin"}
BD_EPOCH = ", rates by epoch"
BD_EPOCH_EQ = ", rates by epoch, deathRate = birthRate in an epoch"
BD_COUNT = " times the law of the number of taxa"
EBDP_VS = " vs dnEpisodicBirthDeath(rootAge, condition=%s)"
FBDP_0_VS = {True: " vs dnFBDP(rootAge, psi=0, timeline, condition=%s)",
             False: " vs dnFBDP(originAge, psi=0, timeline, condition=%s)"}
EBDP_REFUSAL = "Cannot simulate a tree under the EBD model for the given parameters."
PRINTS_NAN = "RevBayes prints nan"

MSC = "MultispeciesCoalescent(speciesTree, populationSizes, taxa) vs dnMultiSpeciesCoalescent"
MSC_D = MSC.replace(" vs ", ", individuals of a species sampled at different ages vs ")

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
expect(BD % "survival", DIFFERS,
       "dnBDP with condition=\"survival\" is the density given the root age and sampled descendants on both "
       "sides of the root, where the reference is given the number of taxa: another law, whose density "
       "differs from the reference by an amount that depends on the rates.")
expect(BD % "time", DIFFERS,
       "dnBDP with condition=\"time\", the default, is the density given the root age alone, where the "
       "reference is given the number of taxa: another law, whose density differs from the reference by an "
       "amount that depends on the rates.")
for form, age in (("origin", "originAge"), ("rootAge", "rootAge")):
    # dnFBDP is a density of the tree and the sampling ages jointly; the reference is the law of the
    # tree given the ages
    for cond, given in (("time", ""), ("sampling", ", given a sample"), ("survival", ", given a sample at the present")):
        expect(FBD % (form, age, cond), DIFFERS,
               "dnFBDP is the density of the tree and the sampling ages jointly%s, where the reference is the "
               "density of the tree given the ages: another law, whose density differs from the reference by an "
               "amount that depends on the rates and the ages." % given)
for form, age in (("origin", "originAge"), ("rootAge", "rootAge")):
    # dnFBDP given a sample is the density of the tree and the taxa jointly, the taxa labelled
    expect(FBD_JOINT % (form, age), REFERENCE)
# The same with rates by epoch. Given a sample the amount is logTaxaDensity, the law of the taxa with rates
# by epoch being proved. Under the other conditions no law of the taxa is proved, and the amount is computed
# in the check, from logNormaliser, the constant 2^(n-1)/n! of dnFBDP and the functions by epoch (epoch_p0_g)
for form, age, start, given in (
        ("origin", "originAge", "", " - log((1 - q0(T))/rho)"),
        ("rootAge", "rootAge", " + 2 log g(R)", " - 2 log((1 - q0(R))/rho)")):
    for cond, what in (("time", ""), ("sampling", ", given a sample"), ("survival", ", given a sample at the present")):
        family = FBD_EPOCH % (form, age, cond)
        each = " on each side of the root" if start and what else ""
        KNOWN[family] = ("logTaxaDensity" if cond == "sampling" else
                         "logNormaliser + log(2^(n-1)/n!)%s%s" % (start, given if cond == "survival" else ""))
        where = ("" if cond == "time" and not start else ", %s the age at the start%s%s"
                 % ("T" if form == "origin" else "R",
                    ", g the density of a lineage (1/4 at the present)" if start else "",
                    ", q0 the probability of no sample at the present: RevBayes divides by 1 - q0 over rho, where the "
                    "probability of a sample at the present is 1 - q0 (revbayes/revbayes#1190)" if cond == "survival" else ""))
        expect(family, DIFFERS,
               "dnFBDP is the density of the tree and the sampling ages jointly%s, where the reference is the "
               "density of the tree given the ages: RevBayes = reference + %s%s. %s The check holds every case to "
               "this amount."
               % (what + each, KNOWN[family], where,
                  "That is the log-density of the taxa under the law of the taxa given a sample%s." % each
                  if cond == "sampling" else
                  "The amount is computed in the check%s and is not a value of the suite, where no law of the taxa "
                  "%s is proved." % (" from logNormaliser" if cond == "time" and not start else
                                     " from logNormaliser and the functions by epoch",
                                     "without a condition on a sample" if cond == "time" else
                                     "given a sample at the present" + each)))
    expect(FBD_EPOCH_JOINT % (form, age), REFERENCE,
           "The reference is logDensity + logTaxaDensity: the density of the tree and the taxa jointly, given a "
           "sample%s, with rates by epoch." % (" on each side of the root" if start else ""))
    expect(FBD_EPOCH_EQ % (form, age, "survival"), NO_VALUE,
           "With deathRate = birthRate in an epoch dnFBDP with condition=\"survival\" prints nan, the sampling rate being "
           "positive there or not. For the probability of no sample at the present it solves the process with the sampling "
           "rate left out, in prepareProbComputation and E of BirthDeathSamplingTreatmentProcess, and divides by lambda - mu (revbayes/revbayes#1192). "
           "With condition=\"time\" and condition=\"sampling\" it has a value on these cases, and they are in the families "
           "of those conditions.")
# dnFBDP with psi = 0, given a sample, is the birth-death density of the tree and its number of tips
# jointly: the prior given the origin and the number of taxa times the law of that number
expect(BD_JOINT, REFERENCE)
expect(BD_JOINT_EQ, NO_VALUE, "dnFBDP with psi = 0 and mu = lambda prints nan.")
expect(BD_ROOT_JOINT, REFERENCE,
       "dnBDP with condition=\"survival\" is the density of the tree and its number of tips jointly, given "
       "the root age and a sampled descendant on each side of the root: the birth-death prior given the root "
       "age and the number of taxa times the probability of that number. The reference here is "
       "logDensity + logTaxaDensity.")
expect(BD_ROOT_JOINT_EQ, NO_VALUE,
       "dnBDP with mu = lambda refuses the tree (\"Unexpected number of taxa\"), on each of the 12 cases.")
expect(BD_ROOT_JOINT_FBDP, REFERENCE)
expect(BD_ROOT_JOINT_FBDP_EQ, NO_VALUE, "dnFBDP with psi = 0 and mu = lambda prints nan.")
# the death rate near the birth rate: what the densities above are, with digits lost
NEAR_BDP = ("The expression is 1 + mu/(mu - lambda) (e^((mu - lambda) t) - 1), in "
            "ConstantRateBirthDeathProcess::computeProbabilitySurvival: the exponential is rounded near 1 before 1 is "
            "taken off it, and the error is divided by mu - lambda.")
NEAR_FBDP = ("The expression is 1 + B + e^(-A t) (1 - B), in lnD and E of BirthDeathSamplingTreatmentProcess, with A = "
             "|lambda - mu| at psi = 0: B is divided by A, and two numbers as large as lambda/A are added to give "
             "one of the size of 1.")
for family, start, sizes, where in (
        (BD_NEAR % "nTaxa", "the reference", ("8.6e-4", "2.9e-9", "1.5e-12"), NEAR_BDP),
        (BD_NEAR % "time", "the reference + log((n-1) (4 rho)^n g(R)^2 u(R)^(n-2)), which is the density given the root "
         "age alone (R the root age, g the density of a lineage, 1/4 at the present, and u the integral of lambda g from "
         "the present, which the check computes),", ("8.5e-4", "2.2e-9", "1.3e-12"), NEAR_BDP),
        (BD_ROOT_JOINT_NEAR, "the reference", ("4.7e-4", "1.5e-9", "8.9e-13"), NEAR_BDP),
        (BD_ROOT_JOINT_FBDP_NEAR, "the reference", ("4.7e-4", "1.5e-9", "8.9e-13"), NEAR_FBDP),
        (BD_JOINT_NEAR, "the reference", ("5.5e-4", "2.1e-9", "8.4e-13"), NEAR_FBDP)):
    LOSES_DIGITS[family] = start.partition(", which")[0]
    expect(family, DIFFERS,
           ("With the death rate near the birth rate RevBayes loses digits. The largest difference from %s is %s at "
            "lambda = 1, mu = 1 - 1e-13, %s at lambda = 1, mu = 1 + 1e-9, and %s at lambda = 2, mu = 1.9999. "
            % ((start,) + sizes)) + where + " The difference is a rounding error, which depends on the machine. The check "
           "holds each case below n 2^-52 lambda/|lambda - mu|, n the number of taxa.")
expect(BD_NEAR % "survival", DIFFERS,
       "Another law, as at the other rates, and with the death rate near the birth rate RevBayes loses digits: the same "
       "value is compared with the reference times the law of the number of taxa, and held to a bound there.")
# the birth-death prior with rates by epoch
EBDP_NO_VALUE = ("With deathRate = birthRate in an epoch `x ~ dnEpisodicBirthDeath(…)` stops with \"" + EBDP_REFUSAL + "\": "
                 "the tree drawn to initialise the node cannot be simulated. On two taxa the tree is drawn and the "
                 "density is nan, and with the tree given as initialTree the density is nan on every tree.")
FBDP_0_NO_VALUE = "dnFBDP with psi = 0 and mu = lambda in an epoch prints nan."
COUNT = {True: "log((n-1) (4 rho)^n g(R)^2 u(R)^(n-2))", False: "log((4 rho)^n g(T) u(T)^(n-1))"}
COUNT_WHERE = ", %s, g the density of a lineage (1/4 at the present) and u the integral of lambda g from the present"
for root in (True, False):
    age, sides = ("R", "2 ") if root else ("T", "")
    start = "R the root age" if root else "T the origin"
    each = " on each side of the root" if root else ""
    # given a sample the amount is logTaxaDensity, and with no sampling through time a sample is a sample at
    # the present; with no condition on a sample no law of the number of taxa is proved, and the amount is
    # computed in the check (log_count)
    free = ("%s. The amount is computed in the check from the functions by epoch and is not a value of the suite, where "
            "no law of the number of taxa without a condition on a sample is proved." % (COUNT_WHERE % start))
    suite = ". logTaxaDensity is the log of the probability of the number of taxa given a sample%s." % each
    for vs, cond, given, amount, more in (
            [(EBDP_VS, "survival", ", given a sampled descendant on each side of the root", "logTaxaDensity", suite),
             (EBDP_VS, "time", "", COUNT[root], free)] if root else []) + [
            (FBDP_0_VS[root], "time", "", COUNT[root], free),
            (FBDP_0_VS[root], "sampling", ", given a sample" + each, "logTaxaDensity", suite),
            (FBDP_0_VS[root], "survival", ", given a sample at the present" + each, "logTaxaDensity + %slog rho" % sides,
             suite + " RevBayes divides by 1 - p0 over rho, p0 the probability of no sample, where the probability of a "
             "sample at the present is 1 - p0 (revbayes/revbayes#1190).")]:
        family = BD_LAW[root] + BD_EPOCH + vs % cond
        KNOWN[family] = amount
        expect(family, DIFFERS,
               "RevBayes is the density of the tree and its number of tips jointly, given %s%s, where the reference "
               "is given the number of taxa: RevBayes = reference + %s%s The check holds every case to this amount."
               % ("the root age" if root else "the origin", given, amount, more))
        expect(BD_LAW[root] + BD_EPOCH_EQ + vs % cond, NO_VALUE, EBDP_NO_VALUE if vs == EBDP_VS else FBDP_0_NO_VALUE)
    for vs, cond in ([(EBDP_VS, "survival")] if root else []) + [(FBDP_0_VS[root], "sampling")]:
        expect(BD_LAW[root] + BD_COUNT + BD_EPOCH + vs % cond, REFERENCE,
               "The reference is logDensity + logTaxaDensity: the birth-death prior given %s and the number of taxa "
               "times the probability of that number given a sample%s, with rates by epoch."
               % ("the root age" if root else "the origin", each))
        expect(BD_LAW[root] + BD_COUNT + BD_EPOCH_EQ + vs % cond, NO_VALUE,
               EBDP_NO_VALUE if vs == EBDP_VS else FBDP_0_NO_VALUE)
# diversified sampling: every density below is given m species at the present
DIV_TIME = "log P(n) - log C(m-2, n-2)"
DIV_WHERE = ("m = extantSpecies, n the number of taxa, P(n) = (n-1) (p1(R))^2 W(R)^(n-2) the probability of n species at "
             "the present given the root age R and every species sampled. The check computes the amount from the "
             "functions of epoch_functions; it is not a value of the suite.")
DIV_RHO = ("dnBDP takes the number of species as the nearest integer to n/rho and is given rho = n/m. The times have the "
           "density with every species sampled, times (W(x)/W(R))^(m-n), x the lowest branching")
for cond, amount, more in (
        ("time", DIV_TIME, ". It is not divided by the probability of the numbers of species and taxa, and leaves out "
         "the number of choices C(m-1, n-1) and the factor W(R)^(m-n) of their joint density."),
        ("survival", DIV_TIME + " - log S(n/m)", ". It is divided by S(n/m), the probability of a sampled descendant on each "
         "side of the root with each species sampled at random with probability n/m; under diversified sampling both "
         "sides have a taxon when both have a species, which has the probability S(1)."),
        ("nTaxa", DIV_TIME + " - log P(n; n/m)", ". It is divided by P(n; n/m), the probability of n taxa with each species "
         "sampled at random with probability n/m, where the density of the times has every species sampled: the two cancel "
         "at m = n only. At m > n the density given the root age and the number of taxa is not normalised, by an amount "
         "that depends on the rates: on two taxa, where the root age is the whole tree, it is not 1.")):
    KNOWN[BD_DIV % ("", cond)] = amount
    expect(BD_DIV % ("", cond), DIFFERS, DIV_RHO + more + " RevBayes = reference + " + amount + ", " + DIV_WHERE)
    expect(BD_DIV % (DIV_EQ, cond), NO_VALUE,
           "dnBDP with mu = lambda prints nan, or stops with \"Unexpected number of taxa\" when the tree is drawn.")
    LOSES_DIGITS[BD_DIV % (DIV_NEAR, cond)] = "the reference + " + amount
    expect(BD_DIV % (DIV_NEAR, cond), DIFFERS,
           "The amount of the other rates, and RevBayes loses digits with the death rate near the birth rate: the largest "
           "difference from the reference + %s is 2.8e-7, at lambda = 2, mu = 1.9999 on 100 taxa of 1000 species. " % amount
           + NEAR_BDP + " The error of W(x) is there divided by W(x), which is small at the lowest branching, and multiplied "
           "by m-n. The difference is a rounding error, which depends on the machine. The check holds each case below "
           "(n + (m-n)/W(x)) 2^-52 lambda/|lambda - mu|.")
expect(BD_DIV % (DIV_ALL, "nTaxa"), REFERENCE,
       "With as many species as taxa rho = 1 and dnBDP is the birth-death density with every species sampled.")
expect(BD_LAW[True] + BD_EPOCH + EBDP_VS % "nTaxa", REFERENCE,
       "dnEpisodicBirthDeath takes the rates from the present backwards, and the change times as ages. At a "
       "branching exactly at a change time the epoch it takes the birth rate of depends on the rounding of the ages "
       "and on the number of change times; the reference takes the older. On the trees here with such a branching "
       "it is the older.")
expect(BD_LAW[True] + BD_EPOCH_EQ + EBDP_VS % "nTaxa", NO_VALUE, EBDP_NO_VALUE)
expect(MSC, REFERENCE,
       "Ne of dnMultiSpeciesCoalescent is twice the population size of the reference, a pair of lineages "
       "coalescing at the rate 2/Ne, and its vector has an entry for each node of the species tree in the "
       "numbering of RevBayes: the check gives it twice the sizes, in that numbering.")
expect(MSC_D, DIFFERS,
       "Two individuals of one species sampled at different ages: dnMultiSpeciesCoalescent counts the "
       "pair as present in the branch of the species from the bottom of the branch, where the reference "
       "counts it from the age of the later sample. RevBayes is the reference less that time over the "
       "population size of the branch (revbayes/revbayes#1191).")
for cond in ("nTaxa", "survival", "time"):
    expect(BD_EQ % cond, NO_VALUE,
           "`x ~ dnBDP(lambda, mu, …)` with mu = lambda stops with \"Unexpected number of taxa … in tree "
           "simulation\": the tree drawn to initialise the node cannot be simulated, so the density is "
           "not reached. On two taxa the tree is drawn and the density is nan.")


def named(call):
    return {k: float(v) for k, v in re.findall(r"(\w+)=([-+0-9.eE]+)", call)}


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


def newick_tips(newick):
    """The names of the tips of a Newick tree and their ages, the youngest at age 0."""
    pos = 0

    def parse():
        nonlocal pos
        if newick[pos] == "(":
            pos += 1
            kids = [parse()]
            while newick[pos] == ",":
                pos += 1
                kids.append(parse())
            pos += 1
            node = [t for k in kids for t in k]
        else:
            m = re.match(r"[^(),;:]+", newick[pos:])
            pos += m.end()
            node = [[m.group(0), 0.0]]
        m = re.match(r":([-+0-9.eE]+)", newick[pos:])
        if m:
            pos += m.end()
            for t in node:
                t[1] += float(m.group(1))
        return node

    tips = parse()
    top = max(d for _, d in tips)
    return [(name, top - d) for name, d in tips]


def indexed_clades(newick):
    """The species below each node of a tree RevBayes printed, by the index RevBayes gives the node."""
    out, pos = {}, 0

    def parse():
        nonlocal pos
        if newick[pos] == "(":
            pos += 1
            clade = parse()
            while newick[pos] == ",":
                pos += 1
                clade = clade | parse()
            pos += 1
        else:
            m = re.match(r"[^(),;:\[]+", newick[pos:])
            pos += m.end()
            clade = frozenset([m.group(0)])
        m = re.match(r"\[&index=(\d+)\]", newick[pos:])
        pos += m.end()
        out[int(m.group(1))] = clade
        m = re.match(r":[-+0-9.eE]+", newick[pos:])
        if m:
            pos += m.end()
        return clade

    parse()
    return out


def clade_order(newick):
    """The clades of a species tree in the order in which a vector is read: the species ranked by
    name, by code point; the clades by size and then by the sum of 2^rank over their species."""
    names = sorted(name for name, _ in newick_tips(newick))
    clades, pos = [], 0

    def parse():
        nonlocal pos
        if newick[pos] == "(":
            pos += 1
            clade = parse()
            while newick[pos] == ",":
                pos += 1
                clade = clade | parse()
            pos += 1
        else:
            m = re.match(r"[^(),;:]+", newick[pos:])
            pos += m.end()
            clade = frozenset([m.group(0)])
        m = re.match(r":[-+0-9.eE]+", newick[pos:])
        if m:
            pos += m.end()
        clades.append(clade)
        return clade

    parse()
    return sorted(clades, key=lambda c: (len(c), sum(2 ** names.index(x) for x in c)))


def epoch_functions(lam, mu, psi, times, rho, t):
    """p0(t), g(t) and u(t), the integral of lambda g from 0 to t, of the process with rates by epoch: the
    formulas of PhyloLean/Exec/EpochBD.lean, which divide by nothing that vanishes at psi = 0 or at
    mu = lambda. In each epoch they are those of constant rates, restarted at each change time from 1 - p0,
    4 g and u there. g(0) = 1/4."""
    start, w, u = 0.0, 1.0, 0.0
    for j, (l, m, s) in enumerate(zip(lam, mu, psi)):
        last = j == len(times) or t < times[j]
        h = (t if last else times[j]) - start
        x = l - m - s
        c = math.sqrt(x * x + 4 * l * s)
        e = math.exp(-c * h)
        area = -math.expm1(-c * h) / (2 * c) if c > 0 else h / 2
        beta = e + (c - x + 2 * l * rho) * area
        u += w * l * area / (2 * beta)
        w *= e / beta ** 2
        rho = (rho * e + (2 * s + rho * (c + x)) * area) / beta
        if last:
            return 1 - rho, w / 4, u
        start = times[j]


def epoch_p0_g(lam, mu, psi, times, rho, t):
    """p0(t) and g(t) of the process with rates by epoch."""
    return epoch_functions(lam, mu, psi, times, rho, t)[:2]


def log_count(lam, mu, times, rho, t, root, n):
    """The log of the probability of n sampled tips at the present with rates by epoch and no sampling
    through time, given the origin t or, with `root`, the root age t; and the log of the probability
    of a sample, on each side of the root given the root age, which the first is not conditioned on."""
    p0, g, u = epoch_functions(lam, mu, [0.0] * len(lam), times, rho, t)
    if root:
        return (math.log(n - 1) + n * math.log(4 * rho) + 2 * math.log(g) + (n - 2) * math.log(u),
                2 * math.log(1 - p0))
    return n * math.log(4 * rho) + math.log(g) + (n - 1) * math.log(u), math.log(1 - p0)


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
    msc = []

    def skip(what):
        skipped[what] = skipped.get(what, 0) + 1

    # the cases on which the log-density of the taxa given a sample, computed from the functions of
    # epoch_functions, is not the logTaxaDensity of the case: the amounts under the other conditions are made
    # of the same functions
    miscounted = []

    def check_taxa(c, computed):
        if not abs(computed - c["logTaxaDensity"]) < TOL:
            miscounted.append("%s on %s: %.15f, and %.15f in the reference"
                              % (c["distribution"], c["tree"], computed, c["logTaxaDensity"]))

    def add(family, c, dist, late=(), known=None, shift=0.0, error=None, terms=None):
        # `late`: (variable, value for the draw of a tree, value for the density)
        # `known`: for a family of KNOWN, what RevBayes less the reference is on this case
        # `shift`: added to the reference of the case, for a family whose reference is a sum of fields
        # `terms`: for a family of LOSES_DIGITS, the number of rounding errors of its bound, the number of taxa if
        # not given
        # `error`: for a family with no value, what RevBayes is recorded as saying on this case
        i = len(rows)
        a = c["arguments"]
        bound = (rounding_bound(a["birthRate"], a["deathRate"], terms or len(newick_tips(c["newick"])))
                 if family in LOSES_DIGITS else None)
        rows.append(dict(family=family, tree=c["tree"], un=c["logDensity"] + shift, known=known, bound=bound,
                         ori=c["logDensityOriented"] + shift, rb=None, error="", refusal=error,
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
            close = near(b, d)
            count, some = log_count([b], [d], [], rho, t, True, len(newick_tips(c["newick"])))
            check_taxa(c, count - some)
            for cond in ("nTaxa", "survival", "time"):
                add((BD_EQ if b == d else BD_NEAR if close else BD) % cond, c, known=count if cond == "time" else None, dist='dnBDP(lambda=%s, mu=%s, rho=%s, rootAge=%s, condition="%s", %s)'
                    % (rev(b), rev(d), rev(rho), rev(t), cond, taxa))
            # the density of the tree and its number of tips jointly, given the root age and a sampled
            # tip on each side of the root: the prior times the law of the number of taxa
            add(BD_ROOT_JOINT_EQ if b == d else BD_ROOT_JOINT_NEAR if close else BD_ROOT_JOINT, c,
                'dnBDP(lambda=%s, mu=%s, rho=%s, rootAge=%s, condition="survival", %s)'
                % (rev(b), rev(d), rev(rho), rev(t), taxa), shift=c["logTaxaDensity"])
            add(BD_ROOT_JOINT_FBDP_EQ if b == d else BD_ROOT_JOINT_FBDP_NEAR if close else BD_ROOT_JOINT_FBDP, c,
                'dnFBDP(rootAge=%s, lambda=%s, mu=%s, psi=0.0, rho=%s, condition="sampling", %s)'
                % (rev(t), rev(b), rev(d), rev(rho), taxa), shift=c["logTaxaDensity"])
        elif (dist == "FossilizedBirthDeathGivenOrigin" or dist == "FossilizedBirthDeath" and "rootAge" in a):
            lam, mu, psi, rho = (a["speciationRate"], a["extinctionRate"], a["serialSamplingRate"],
                                 a["samplingProbability"])
            root = "rootAge" in a
            t = a["rootAge"] if root else a["origin"]
            for cond in ("time", "sampling", "survival"):
                call = ('dnFBDP(%s=%s, lambda=%s, mu=%s, psi=%s, rho=%s, condition="%s", %s)'
                        % ("rootAge" if root else "originAge", rev(t), rev(lam), rev(mu), rev(psi), rev(rho), cond, taxa))
                add(FBD % ("rootAge" if root else "origin", "rootAge" if root else "originAge", cond), c, call)
                # the same value against the density of the tree and the taxa jointly, given a sample
                if cond == "sampling":
                    add(FBD_JOINT % ("rootAge" if root else "origin", "rootAge" if root else "originAge"), c, call,
                        shift=c["logTaxaDensity"])
        elif dist in ("FossilizedBirthDeathEpochsGivenOrigin", "FossilizedBirthDeathEpochsGivenRootAge"):
            lam, mu, psi, times, rho = (a["speciationRates"], a["extinctionRates"], a["serialSamplingRates"],
                                        a["changeTimes"], a["samplingProbability"])
            root = "rootAge" in a
            t = a["rootAge"] if root else a["origin"]
            form, age = ("rootAge", "rootAge") if root else ("origin", "originAge")
            n = len(newick_tips(c["newick"]))
            p0, g = epoch_p0_g(lam, mu, psi, times, rho, t)
            q0, _ = epoch_p0_g(lam, mu, [0.0] * len(psi), times, rho, t)
            lineages = 2 if root else 1
            ages = (c["logNormaliser"] + (n - 1) * math.log(2) - math.lgamma(n + 1)
                    + (2 * math.log(g) if root else 0.0))
            check_taxa(c, ages - lineages * math.log(1 - p0))
            for cond, known in (("time", ages), ("sampling", c["logTaxaDensity"]),
                                ("survival", ages - lineages * math.log((1 - q0) / rho))):
                call = ('dnFBDP(%s=%s, lambda=%s, mu=%s, psi=%s, timeline=%s, rho=%s, condition="%s", %s)'
                        % (age, rev(t), vec(lam), vec(mu), vec(psi), vec(times), rev(rho), cond, taxa))
                if cond == "survival" and any(l == m for l, m in zip(lam, mu)):
                    add(FBD_EPOCH_EQ % (form, age, cond), c, call, error=PRINTS_NAN)
                else:
                    add(FBD_EPOCH % (form, age, cond), c, call, known=known)
                # the same value against the density of the tree and the taxa jointly, given a sample
                if cond == "sampling":
                    add(FBD_EPOCH_JOINT % (form, age), c, call, shift=c["logTaxaDensity"])
        elif dist == "BirthDeathGivenOrigin":
            # the birth-death density of the tree and its number of tips jointly, given the origin and
            # a sample: dnBDP takes no origin, and dnFBDP does, here at psi = 0
            b, d, rho, t = a["birthRate"], a["deathRate"], a["samplingProbability"], a["origin"]
            add(BD_JOINT_EQ if b == d else BD_JOINT_NEAR if near(b, d) else BD_JOINT, c, 'dnFBDP(originAge=%s, lambda=%s, mu=%s, psi=0.0, rho=%s, condition="sampling", %s)'
                % (rev(t), rev(b), rev(d), rev(rho), taxa), shift=c["logTaxaDensity"])
        elif dist in ("BirthDeathEpochsGivenRootAge", "BirthDeathEpochsGivenOrigin"):
            lam, mu, times, rho = (a["speciationRates"], a["extinctionRates"], a["changeTimes"],
                                   a["samplingProbability"])
            root = "rootAge" in a
            t = a["rootAge"] if root else a["origin"]
            n = len(newick_tips(c["newick"]))
            equal = any(l == m for l, m in zip(lam, mu))
            epochs = BD_EPOCH_EQ if equal else BD_EPOCH
            count, some = log_count(lam, mu, times, rho, t, root, n)
            check_taxa(c, count - some)
            taxa_law = c["logTaxaDensity"]
            lineages = 2 if root else 1
            calls = [(FBDP_0_VS[root], cond,
                      'dnFBDP(%s=%s, lambda=%s, mu=%s, psi=%s, timeline=%s, rho=%s, condition="%s", %s)'
                      % ("rootAge" if root else "originAge", rev(t), vec(lam), vec(mu), vec([0.0] * len(lam)),
                         vec(times), rev(rho), cond, taxa), known)
                     for cond, known in (("time", count), ("sampling", taxa_law),
                                         ("survival", taxa_law + lineages * math.log(rho)))]
            if root:
                calls += [(EBDP_VS, cond,
                           'dnEpisodicBirthDeath(lambdaRates=%s, lambdaTimes=%s, muRates=%s, muTimes=%s, rho=%s, '
                           'rootAge=%s, condition="%s", %s)'
                           % (vec(lam), vec(times), vec(mu), vec(times), rev(rho), rev(t), cond, taxa), known)
                          for cond, known in (("nTaxa", None), ("survival", taxa_law), ("time", count))]
            for vs, cond, call, known in calls:
                error = None if not equal else EBDP_REFUSAL if vs == EBDP_VS and n > 2 else PRINTS_NAN
                add(BD_LAW[root] + epochs + vs % cond, c, call, known=known, error=error)
                # the same value against the density of the tree and its number of tips jointly, given a sample
                if (vs, cond) in ((EBDP_VS, "survival"), (FBDP_0_VS[root], "sampling")):
                    add(BD_LAW[root] + BD_COUNT + epochs + vs % cond, c, call, shift=taxa_law, error=error)
        elif dist == "BirthDeathDiversifiedGivenRootAge":
            b, d, m, t = a["birthRate"], a["deathRate"], a["extantSpecies"], a["rootAge"]
            n = len(newick_tips(c["newick"]))
            # the log of the probability of n tips given the root age with every species sampled, and with
            # the fraction n/m of them sampled uniformly, which dnBDP uses for its conditions
            count, _ = log_count([b], [d], [], 1.0, t, True, n)
            uniform, some = log_count([b], [d], [], n / m, t, True, n)
            count -= math.log(math.comb(m - 2, n - 2))
            # W at the lowest branching, to the power m - n in the density
            lowest = 4 * epoch_functions([b], [d], [0.0], [], 1.0, min(internal_ages(c["newick"])))[2]
            for cond, known in (("nTaxa", count - uniform), ("survival", count - some),
                                ("time", count)):
                which = DIV_EQ if b == d else DIV_NEAR if near(b, d) else DIV_ALL if cond == "nTaxa" and m == n else ""
                add(BD_DIV % (which, cond), c,
                    'dnBDP(lambda=%s, mu=%s, rho=%s, rootAge=%s, samplingStrategy="diversified", condition="%s", %s)'
                    % (rev(b), rev(d), rev(n / m), rev(t), cond, taxa), known=known, terms=n + (m - n) / lowest)
        elif dist in ("BirthDeathDiversified", "BirthDeathDiversifiedGivenOrigin"):
            skip("%s(%s) without a root age (dnBDP is given a root age)" % (dist, ", ".join(a)))
        elif dist == "BirthDeathEpochs":
            skip("BirthDeathEpochs(%s) without a root age or an origin (dnEpisodicBirthDeath is given a root age, and "
                 "dnFBDP a root age or an origin)" % ", ".join(a))
        elif dist == "MultispeciesCoalescent":
            msc.append(c)
        elif dist in ("BirthDeath", "Yule"):
            skip("%s(%s) without a root age (dnBDP is given a root age or an origin)" % (dist, ", ".join(a)))
        else:
            skip(unnamed(dist, a))
    rb = os.path.abspath(os.path.expanduser(sys.argv[2]))
    # The multispecies coalescent. The vector Ne has an entry for each node of the species tree in
    # the numbering RevBayes gives the nodes when it reads the tree: RevBayes is first asked to print
    # each species tree with that numbering, and the sizes of the case, which are in the order of the
    # clades, are put in it. Ne is twice the population size.
    species = {}
    for c in msc:
        nw = c["arguments"]["speciesTree"]
        if nw not in species:
            path = os.path.join(work, "species%d.nwk" % len(species))
            open(path, "w").write(nw + "\n")
            species[nw] = ("s_%d" % len(species), path)
    if msc:
        script = os.path.join(work, "species.Rev")
        open(script, "w").write("\n".join(
            ['print("SPECIES %s", readTrees("%s")[1])' % (v[2:], p) for v, p in species.values()] + ["q()"]) + "\n")
        out = subprocess.run([rb, script], capture_output=True, text=True, cwd=work).stdout
        numbering = {"s_" + m.group(1): indexed_clades(m.group(2))
                     for m in re.finditer(r"SPECIES (\d+)\s+(\(.*;)", out)}
        for v, p in species.values():
            head.append('%s <- readTrees("%s")[1]' % (v, p))
    for c in msc:
        a = c["arguments"]
        v = species[a["speciesTree"]][0]
        size = dict(zip(clade_order(a["speciesTree"]), a["populationSizes"]))
        nodes = numbering.get(v, {})
        ne = vec([2 * size[nodes[i]] for i in sorted(nodes)])
        of = dict(x.split("=") for x in a["taxa"].split(","))
        tips = newick_tips(c["newick"])
        taxa = "[" + ", ".join('taxon("%s", "%s", %s)' % (t, of[t], rev(age if age > 1e-9 else 0.0)) for t, age in tips) + "]"
        rows.append(dict(family=MSC_D if any(age > 1e-9 for _, age in tips) else MSC, tree=c["tree"],
                         un=c["logDensity"], ori=c["logDensityOriented"], known=None, rb=None, error="", refusal=None,
                         rev=["x ~ dnMultiSpeciesCoalescent(speciesTree=%s, Ne=%s, taxa=%s)" % (v, ne, taxa),
                              "x.clamp(%s)" % trees[c["tree"]],
                              'print("CASE", %d, x.lnProbability())' % len(rows)]))
    # The cases are run in a few scripts, one for each processor, each case under seed 1. An error
    # in Rev ends a script: the case it ended on has no value, and the script is run again from the
    # case after it, so that rb is started once for each batch and for each error
    def rb_run(name, ids):
        script = os.path.join(work, name + ".Rev")
        lines = list(head)
        for i in ids:
            lines += ["seed(1)"] + rows[i]["rev"]
        open(script, "w").write("\n".join(lines + ["q()"]) + "\n")
        out = subprocess.run([rb, script], capture_output=True, text=True, cwd=work).stdout
        got = {int(m.group(1)): m.group(2) for m in re.finditer(r"CASE\s+(\d+)\s+(\S+)", out)}
        e = re.search(r"Error:\s*(.*)", out)
        return got, (e.group(1).strip() if e else "no output")

    def record(i, text):
        r = rows[i]
        r["rb"] = float(text)
        if not math.isfinite(r["rb"]):      # nan or an infinity is no value
            # a nan is printed as "nan" or "-nan" by the C library, the sign bit being of no meaning
            r["rb"], r["error"] = None, "RevBayes prints " + ("nan" if text == "-nan" else text)

    def batch(k, ids):
        part = 0
        while ids:
            part += 1
            got, error = rb_run("batch%d_%d" % (k, part), ids)
            done = 0
            while done < len(ids) and ids[done] in got:
                record(ids[done], got[ids[done]])
                done += 1
            if done < len(ids):     # the script ended on this case: an error, and the case has no value
                rows[ids[done]]["error"] = error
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
        for r in rs:                # a recorded error is the error
            if r["refusal"] is not None and r["error"] != r["refusal"]:
                moved = True
                print("  !! on %s: %s, and recorded: %s" % (r["tree"], r["error"] or "a value", r["refusal"]))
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
        report.append({"family": family, "qualifier": qualifier(family), "tolerance": TOL,
                       "state": {REFERENCE: "reference", ORIENTED: "oriented", DIFFERS: "differs",
                                 NO_VALUE: "novalue"}[state],
                       "detail": "",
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
        # a family on which digits are lost: each difference is below its bound, and not all are within the
        # tolerance
        if family in LOSES_DIGITS and ok:
            off = [abs(r["rb"] - r["un"] - (r["known"] or 0.0)) for r in rs]
            share = max(x / r["bound"] for x, r in zip(off, rs))
            print("     RevBayes differs from %s by up to %.1e, and by up to %.3f of the bound of the case"
                  % (LOSES_DIGITS[family], max(off), share))
            if share >= 1:
                moved = True
                print("  !! a difference is above its bound")
            if max(off) < TOL:
                moved = True
                print("  !! every difference is within the tolerance: no digits are lost")
    if skipped:
        print("\nReference cases with no distribution used here in RevBayes, not compared:")
        for what, k in skipped.items():
            print("  %s: %d cases" % (what, k))
    if json_path:
        import datetime
        with open(json_path, "w", encoding="utf-8") as h:
            json.dump({"engine": "RevBayes", "configuration": "", "released": True, "link": "", "tolerance": TOL,
                       "version": version, "date": datetime.date.today().isoformat(),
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
    if miscounted:
        moved = True
        print("\nThe density of the taxa computed in the check is not the logTaxaDensity of the case:")
        for what in miscounted:
            print("  !! " + what)
    if moved:
        print("\nA family is not in its recorded state.")
    sys.exit(1 if strict and (moved or lost) else 0)


if __name__ == "__main__":
    main()
