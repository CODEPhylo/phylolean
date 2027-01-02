package phylolean;

import bdmmprime.distribution.BirthDeathMigrationDistribution;
import bdmmprime.parameterization.CanonicalParameterization;
import bdmmprime.parameterization.SkylineVectorParameter;
import bdmmprime.parameterization.TimedParameter;
import beast.base.evolution.alignment.Taxon;
import beast.base.evolution.alignment.TaxonSet;
import beast.base.evolution.tree.Node;
import beast.base.evolution.tree.Tree;
import beast.base.evolution.tree.TreeIntervals;
import beast.base.evolution.tree.TreeParser;
import beast.base.evolution.tree.coalescent.Coalescent;
import beast.base.spec.domain.NonNegativeInt;
import beast.base.spec.domain.NonNegativeReal;
import beast.base.spec.domain.PositiveInt;
import beast.base.spec.domain.PositiveReal;
import beast.base.spec.domain.Real;
import beast.base.spec.domain.UnitInterval;
import beast.base.spec.evolution.speciation.BirthDeathGernhard08Model;
import beast.base.spec.evolution.speciation.GeneTreeForSpeciesTreeDistribution;
import beast.base.spec.evolution.speciation.SpeciesTreePopFunction;
import beast.base.spec.evolution.speciation.YuleModel;
import beast.base.spec.evolution.tree.coalescent.BayesianSkyline;
import beast.base.spec.evolution.tree.coalescent.ConstantPopulation;
import beast.base.spec.evolution.tree.coalescent.ExponentialGrowth;
import beast.base.spec.inference.parameter.IntScalarParam;
import beast.base.spec.inference.parameter.IntSimplexParam;
import beast.base.spec.inference.parameter.RealScalarParam;
import beast.base.spec.inference.parameter.RealVectorParam;

import popfunc.beast.evolution.populationmodel.ExpansionGrowth;
import sa.evolution.speciation.SABirthDeathModel;
import popfunc.beast.evolution.populationmodel.LogisticGrowth;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.IntToDoubleFunction;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Evaluates BEAST 3's tree priors on the trees of phylolean's reference suite
 * ({@code lake exe phylospec-ref}) and compares them with the reference log-densities, which are
 * proved in Lean to be the logs of the densities of the PhyloSpec bindings on labelled unoriented
 * trees ({@code logDensity}), the trees the tree moves of BEAST sample. The log-density of the same
 * law carried to labelled oriented trees, its orientation uniform ({@code logDensityOriented}), is
 * the reference less {@code (n-1) log 2}.
 *
 * <p>For each case BEAST's log-density is reported with its difference from the reference and from the
 * density on oriented trees. A family of cases is one of the two when every difference is below the
 * tolerance; it is the reference times a constant when the difference depends only on the number of taxa.
 *
 * <p>The reference integrates to 1 over labelled unoriented trees, so {@code exp(BEAST -
 * reference)} is the total mass of BEAST's density there. Averaging over tree priors, or comparing
 * them by marginal likelihood, needs the same total mass for every prior: a prior with the mass
 * {@code c} has its marginal likelihood multiplied by {@code c}.
 *
 * <p>Usage: {@code BeastCheck reference-densities.json [--strict] [--json report.json]}. With {@code --strict} the exit
 * code is 1 unless every family is in the expected state recorded in {@link #EXPECTED}, a family of {@link #KNOWN} differs by the
 * amount recorded, a family of {@link #LOSES_DIGITS} or {@link #SOLVER_ERRORS} differs by less than its bound, every family recorded there
 * was compared (those of {@link #absent} apart) and no case threw an exception.
 */
public final class BeastCheck {

    static final double TOL = 1e-9;

    /** The qualifiers of the families of this check: a restriction of the cases of a family, after
     * the name of its prior, which the report gives as a field of its own so that two families of
     * one prior and one class of the engine are told apart. */
    static final List<String> QUALIFIERS = List.of("deathRate = birthRate", "deathRate near birthRate",
            "deathRate near birthRate, |b - d| > 1e-6 b", "deathRate near birthRate, |b - d| ≤ 1e-6 b", "dated taxa", "rates by epoch",
            "rates by epoch, a sampled ancestor at a change time", "rates by epoch, a change time above the origin",
            "rates by epoch, a change time above the root age", "rates by epoch, deathRate = birthRate in an epoch",
            "rates by epoch, a branching at a change time", "rates by epoch, more than 10 taxa");

    static String qualifier(String family) {
        String prior = family.contains(" vs ") ? family.substring(0, family.indexOf(" vs ")) : family;
        for (String q : QUALIFIERS) if (prior.endsWith(", " + q)) return q;
        return "";
    }

    /** A reference case of a law of the library that has no name in PhyloSpec, in words. */
    static String unnamed(String dist, java.util.Collection<String> arguments) {
        if (dist.equals("FossilizedBirthDeathGivenTaxa"))
            return "the fossilized birth-death prior given the numbers of extant and fossil taxa, the ages random "
                    + "(a law of the library with no name in PhyloSpec)";
        return dist + "(" + String.join(", ", arguments) + ")";
    }

    /** The tolerance of a family whose engine integrates numerically, where it is not {@link #TOL}. */
    static final Map<String, Double> TOLERANCES = new LinkedHashMap<>();

    static final String FOSSIL_AGES = "FossilizedBirthDeath given the taxa and ages, ";
    static final String FOSSIL_AGES_VS = " vs SABirthDeathModel(conditionOnFossilAges";
    /** The density of the tree and the taxa jointly: the tree prior given the taxa and their ages
     * times the law of the taxa, their number and ages, given a sample (on each side of the root,
     * given the root age). Its reference is {@code logDensity + logTaxaDensity} of the case. */
    static final String FOSSIL_JOINT = "FossilizedBirthDeath times the law of the taxa, ";
    static final Constant FACTORIAL = new Constant("log n!", BeastCheck::logFactorial);
    /** The density of the tree and the fossil ages given the numbers of extant and fossil taxa: the
     * tree prior with the origin integrated out times the law of the fossil ages. */
    static final String FOSSIL_COUNT = "FossilizedBirthDeath given the numbers of extant and fossil taxa, the ages "
            + "random vs SABirthDeathModel(conditionOnFossilAges) times SABirthDeathTaxaModel";
    /** The law of the taxa alone, their number and ages, against the logTaxaDensity of the case. */
    static final String TAXA_VS = " vs SABirthDeathTaxaModel(";
    static final String FOSSIL_TAXA = "The law of the taxa of the fossilized birth-death process, ";
    static final String BD_TAXA = "The law of the number of taxa of the birth-death process, ";
    static final String BD_TAXA_ORIGIN = BD_TAXA + "origin" + TAXA_VS + "origin), samplingRate = 0";
    static final String BD_TAXA_ROOT = BD_TAXA + "rootAge" + TAXA_VS + "conditionOnRoot), samplingRate = 0";
    static final List<String> TAXA_FAMILIES = List.of(FOSSIL_TAXA + "origin" + TAXA_VS + "origin)",
            FOSSIL_TAXA + "rootAge" + TAXA_VS + "conditionOnRoot)",
            BD_TAXA_ORIGIN, BD_TAXA_ROOT);

    /** Whether the sampled-ancestors on the class path has conditionOnFossilAges
     * (CompEvol/sampled-ancestors#38); without it those families are not compared. */
    static final boolean HAS_FOSSIL_AGES = new SABirthDeathModel().getInputs().containsKey("conditionOnFossilAges");

    /** Whether it has SABirthDeathTaxaModel, the law of the taxa (CompEvol/sampled-ancestors#38);
     * without it those families are not compared. */
    static final boolean HAS_TAXA_MODEL = taxaModel() != null;

    /** Whether its SABirthDeathModel is the density of the tree on named taxa, over n!
     * (CompEvol/sampled-ancestors#34); without it the value is the reference plus log n!. */
    static final boolean LABELLED = hasMethod("logLabellings");

    /** Whether it has a value at the death rate equal to the birth rate with no sampling through
     * time (CompEvol/sampled-ancestors#38); without it the value is NaN. */
    static final boolean CRITICAL = hasMethod("c1c2");

    static boolean hasMethod(String name) {
        for (java.lang.reflect.Method m : SABirthDeathModel.class.getDeclaredMethods())
            if (m.getName().equals(name)) return true;
        return false;
    }

    /** A new SABirthDeathTaxaModel, or null where the sampled-ancestors on the class path has none. */
    static SABirthDeathModel taxaModel() {
        try {
            return (SABirthDeathModel) Class.forName("sa.evolution.speciation.SABirthDeathTaxaModel")
                    .getDeclaredConstructor().newInstance();
        } catch (ReflectiveOperationException e) {
            return null;
        }
    }
    /** The families that differ from the reference by a known amount, which is not a constant: the
     * {@code logNormaliser} of each case, here the log of the probability Z that the coalescent
     * completes, or the amount computed with the case (the rates by epoch). The check fails under
     * --strict when the difference of a case is another. */
    /** BirthDeath by SABirthDeathModel, which takes the birth and death rates themselves, where
     * BirthDeathGernhard08Model takes their difference, positive, and their ratio: conditioned on
     * the taxa (conditionOnFossilAges) with no sampling through time, it is the birth-death prior at
     * a death rate above the birth rate too. */
    static final String BD_RATES_TAXA = "BirthDeath(…, taxa)" + FOSSIL_AGES_VS + "), samplingRate = 0";
    static final String BD_RATES_ROOT = "BirthDeath(…, rootAge)" + FOSSIL_AGES_VS + ", conditionOnRoot), samplingRate = 0";
    /** BirthDeath with a root age by BDMM-Prime, which takes the birth and death rates themselves
     * and conditions on sampled descendants on both sides of the root, not on the number of taxa.
     * With its analytical solution, and at deathRate = birthRate, where that solution refuses, with
     * its numerical one. */
    /** The birth-death density of the tree and its number of tips jointly, given the origin and a
     * sampled tip: the prior given the origin and the number of taxa times the law of that number. */
    static final String BD_JOINT = "BirthDeath given the origin times the law of the number of taxa";
    static final String BD_JOINT_BDMM = BD_JOINT + " vs BDMM-Prime BirthDeathMigrationDistribution(origin)";
    static final String BD_JOINT_BDMM_EQ = BD_JOINT + ", deathRate = birthRate vs BDMM-Prime "
            + "BirthDeathMigrationDistribution(origin)";
    static final String BD_JOINT_SA = BD_JOINT + " vs SABirthDeathModel(origin, conditionOnSampling), samplingRate = 0";
    static final String BD_JOINT_SA_EQ = BD_JOINT + ", deathRate = birthRate vs SABirthDeathModel(origin, "
            + "conditionOnSampling), samplingRate = 0";
    /** The same given the root age and a sampled tip on each side of the root: the prior given the
     * root age and the number of taxa times the law of that number (bdTaxaRootAgeLaw). */
    static final String BD_ROOT_JOINT = "BirthDeath(…, rootAge) times the law of the number of taxa";
    static final String BD_ROOT_JOINT_BDMM = BD_ROOT_JOINT + " vs BDMM-Prime BirthDeathMigrationDistribution(conditionOnRoot)";
    static final String BD_ROOT_JOINT_BDMM_EQ = BD_ROOT_JOINT + ", deathRate = birthRate vs BDMM-Prime "
            + "BirthDeathMigrationDistribution(conditionOnRoot), numerical solution";
    static final String BD_ROOT_JOINT_SA = BD_ROOT_JOINT
            + " vs SABirthDeathModel(conditionOnRoot, conditionOnSampling), samplingRate = 0";
    static final String BD_ROOT_JOINT_SA_EQ = BD_ROOT_JOINT + ", deathRate = birthRate"
            + " vs SABirthDeathModel(conditionOnRoot, conditionOnSampling), samplingRate = 0";
    static final String BDMM = "BirthDeath(…, rootAge) vs BDMM-Prime BirthDeathMigrationDistribution(conditionOnRoot)";
    static final String BDMM_EQ = "BirthDeath(…, rootAge), deathRate = birthRate vs BDMM-Prime "
            + "BirthDeathMigrationDistribution(conditionOnRoot), numerical solution";
    static final String POISSON = "Coalescent(populationSize) times the Poisson taxa law on the window from the "
            + "youngest to the oldest taxon, intensity beta N vs BESP";
    /** The multispecies coalescent by the gene tree distribution of *BEAST in beast-base, with the
     * population sizes given, one for each branch of the species tree. */
    static final String MSC = "MultispeciesCoalescent(speciesTree, populationSizes, taxa)"
            + " vs GeneTreeForSpeciesTreeDistribution(ploidy=1)";
    static final String MSC_DATED = MSC.replace(" vs ", ", dated taxa vs ");
    /** What GeneTreeForSpeciesTreeDistribution refuses a gene tree with a tip above age 0 with. */
    static final Pattern MSC_REFUSAL = Pattern.compile("initAndValidate\\(\\) failed! "
            + "Cannot deal with taxon \\S+, which has non-zero height .*");
    /** The cases with a death rate near the birth rate ({@link #near}), each a family of its own. */
    static final String NEAR = ", deathRate near birthRate";
    /** SABirthDeathModel in the released sampled-ancestors has a value on some of them and none on others, so
     * its families have a second rule on the arguments: |b - d| ≤ 1e-6 b or not. */
    static final String CLOSER = NEAR + ", |b - d| ≤ 1e-6 b", LESS_CLOSE = NEAR + ", |b - d| > 1e-6 b";

    static String nearSA(double b, double d) {
        return !near(b, d) ? "" : Math.abs(b - d) <= 1e-6 * b ? CLOSER : LESS_CLOSE;
    }

    /** A family restricted to some of its cases. */
    static String of(String family, String cases) {
        return family.replace(" vs ", cases + " vs ");
    }

    static final String HELD = " The difference is a rounding error, which depends on the machine. The check holds "
            + "each case below ";
    static final Map<String, String> KNOWN = new LinkedHashMap<>();

    /** The cases of rates by epoch on which an engine differs, each a family of its own. */
    static final String ANCESTOR = ", a sampled ancestor at a change time";
    static final String NUMERICAL = ", numerical solution";
    /** The numerical solution with its input relTolerance, 1e-7 by default, at 1e-12. */
    static final double TIGHT = 1e-12;
    static final String NUMERICAL_TIGHT = NUMERICAL + ", relTolerance=1e-12";
    /** The cases of rates by epoch on a tree of more than 10 taxa, for the numerical solution. */
    static final String LARGE = ", more than 10 taxa";
    static final String EQUAL = ", deathRate = birthRate in an epoch";
    static final String BRANCHING = ", a branching at a change time";
    /** What BDMM-Prime's analytical solution refuses an epoch with no sampling through time and the
     * death rate equal to the birth rate with. */
    static final Pattern BDMM_REFUSAL = Pattern.compile("Analytical BDSKY tree prior calculation cannot handle\\s+"
            + "birthRate-deathRate-samplingRate = 0 and samplingRate = 0\\..*", Pattern.DOTALL);

    /** What each family is expected to do; the check fails under --strict when a family moves. */
    static final Map<String, String> EXPECTED = new LinkedHashMap<>();

    /** What is known about a family that does not agree with a reference. */
    static final Map<String, String> NOTES = new LinkedHashMap<>();

    /** For a family that differs by a constant: the constant, BEAST less the reference, as a
     * function of the number of taxa. The check fails under --strict when it is another. */
    record Constant(String formula, IntToDoubleFunction of) {}

    static final Map<String, Constant> CONSTANTS = new LinkedHashMap<>();

    static double logFactorial(int n) {
        double v = 0;
        for (int k = 2; k <= n; k++) v += Math.log(k);
        return v;
    }

    /** The families whose cases have a death rate near the birth rate, on which the engine loses digits
     * to cancellation. The difference is a rounding error, which depends on the machine, so no amount is
     * recorded: on each case the difference from the reference, plus the constant where there is one, is
     * held below {@code n c 2^-52 (b / |b - d|)^power}, {@code n} the number of taxa: the rounding error
     * times what the cancellation multiplies it by. The check fails under --strict when a case is above it,
     * and when every case is within the tolerance, the digits being there. */
    record LosesDigits(Constant constant, double c, int power) {
        double bound(int n, double b, double d) {
            return n * c * Math.ulp(1.0) * Math.pow(b / Math.abs(b - d), power);
        }
    }

    static final Map<String, LosesDigits> LOSES_DIGITS = new LinkedHashMap<>();

    /** The families on trees large enough for the error of a numerical solution to be above the tolerance
     * of its family. The error depends on the steps of the integrator, so no amount is recorded: on each
     * case the difference from the reference is held below {@code 2n - 1}, the number of branches of a tree
     * of {@code n} taxa with the one above its root, times the relative tolerance the engine integrates a branch with. The
     * bound is not a theorem, the tolerance being that of a step and a branch taking several. The check
     * fails under --strict when a case is above it, and when every case is within the tolerance of the family. */
    record SolverError(double relativeTolerance) {
        double bound(int n) {
            return (2 * n - 1) * relativeTolerance;
        }
    }

    static final Map<String, SolverError> SOLVER_ERRORS = new LinkedHashMap<>();

    static final Constant NONE = new Constant("", n -> 0);

    /** Whether the death rate is near the birth rate and not equal to it: a rule on the arguments
     * alone. */
    static boolean near(double b, double d) {
        return b != d && Math.abs(b - d) <= 1e-4 * b;
    }

    static final Constant GERNHARD = new Constant("log (n-1)! - (n-1) log 2", n -> logFactorial(n - 1) - (n - 1) * Math.log(2));
    static final Constant ORIENTED_LABELS =
            new Constant("log n! - (n-1) log 2", n -> logFactorial(n) - (n - 1) * Math.log(2));
    static final String ABOVE_NOTE = " With a change time above the start of the process BDSKY multiplies by the factor of a "
            + "lineage up to that change time, where the process has not started (BEAST2-Dev/bdsky#37).";
    static final String BRANCHING_NOTE = " At a branching whose age is a change time c, as BDSKY computes the two from the "
            + "start of the process, BDSKY with no removalProbability counts the lineages at c without the branching, and "
            + "leaves out the factor of one of its two lineages in the epoch below c: the value is not the limit of its "
            + "values at branchings above c, nor below c. On the other trees here with a branching at a change time the two "
            + "differ by rounding, and BDSKY has the older epoch, as the reference.";
    static final Constant GERNHARD_ROOT =
            new Constant("log (n! (n-1)) - (n-1) log 2",
                    n -> logFactorial(n) + Math.log(n - 1) - (n - 1) * Math.log(2));

    static final String REFERENCE = "is the reference";
    static final String ORIENTED = "is the reference over 2^(n-1): the density on oriented trees";
    static final String CONSTANT = "is the reference times a constant that depends only on the number of taxa";
    static final String DIFFERS = "DIFFERS, and not by a constant";
    /** The engine's value is NaN or an infinity on every case of the family, or it refuses every case
     * with the exception recorded for the family: it gives no density to compare, which is not the same
     * as computing another density. */
    static final String NO_VALUE = "gives no value: NaN, an infinity or a refusal on every case";

    static {
        EXPECTED.put("Yule(birthRate, taxa) vs YuleModel", CONSTANT);
        CONSTANTS.put("Yule(birthRate, taxa) vs YuleModel", GERNHARD);
        NOTES.put("Yule(birthRate, taxa) vs YuleModel",
                "BEAST = reference + log (n-1)! - (n-1) log 2: BEAST's density integrates to (n-1)!/2^(n-1) over "
                + "unoriented trees.");
        EXPECTED.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model", CONSTANT);
        CONSTANTS.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model", GERNHARD);
        NOTES.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model",
                "BEAST = reference + log (n-1)! - (n-1) log 2, as for Yule.");
        EXPECTED.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot)", CONSTANT);
        CONSTANTS.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot)", GERNHARD_ROOT);
        NOTES.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot)",
                "BEAST = reference + log (n! (n-1)) - (n-1) log 2. The reference is the density of the heights below a "
                + "given root age.");
        EXPECTED.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model, type=labeled", REFERENCE);
        EXPECTED.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot), type=labeled",
                REFERENCE);
        EXPECTED.put("Coalescent(populationSize, taxa) vs Coalescent(ConstantPopulation)", REFERENCE);
        EXPECTED.put("Coalescent(populationSize, dated taxa) vs Coalescent(ConstantPopulation)", REFERENCE);
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate ≥ 0) vs Coalescent(ExponentialGrowth)",
                REFERENCE);
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(ExponentialGrowth)",
                DIFFERS);
        KNOWN.put("Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(ExponentialGrowth)",
                "log Z, Z the probability that the coalescent completes");
        NOTES.put("Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(ExponentialGrowth)",
                "BEAST = reference + log Z, Z the probability that the coalescent completes: BEAST does not "
                + "divide by Z, which depends on the parameters and the sampling ages, so its density "
                + "integrates to Z < 1, and when the growth rate or the size is sampled the posterior is multiplied "
                + "by Z on the negative side only.");
        EXPECTED.put("SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkyline", REFERENCE);
        // PopFunc (LinguaPhylo/PopFunc), built from source at the commit in install-popfunc.sh
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate ≥ 0) vs Coalescent(PopFunc ExponentialGrowth)",
                REFERENCE);
        String negPopFunc =
                "Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(PopFunc ExponentialGrowth)";
        EXPECTED.put(negPopFunc, DIFFERS);
        KNOWN.put(negPopFunc, "log Z, Z the probability that the coalescent completes");
        NOTES.put(negPopFunc, "As with ExponentialGrowth of beast-base: BEAST = reference + log Z.");
        EXPECTED.put("Expansion: Coalescent(exponentialPopulationFunction, ancestralPopulationSize) "
                + "vs Coalescent(PopFunc ExponentialGrowth, NA)", REFERENCE);
        String logistic = "Coalescent(logisticPopulationFunction) vs Coalescent(PopFunc LogisticGrowth)";
        EXPECTED.put(logistic, REFERENCE);
        TOLERANCES.put(logistic, 1e-8);
        NOTES.put(logistic, "PopFunc integrates 1/N by quadrature, to the absolute accuracy 1e-8, where the "
                + "other population functions have a closed form. The error is multiplied by the pairs of lineages: "
                + "the difference is below 1e-14 on 3 to 5 taxa and 3e-9 on 100 dated taxa.");
        EXPECTED.put("exponential plateau: Coalescent(expansionPopulationFunction) "
                + "vs Coalescent(PopFunc ExpansionGrowth)", REFERENCE);
        EXPECTED.put("exponential plateau: Coalescent(expansionPopulationFunction, ancestralPopulationSize) "
                + "vs Coalescent(PopFunc ExpansionGrowth)", REFERENCE);
        // sampled-ancestors with conditionOnFossilAges (CompEvol/sampled-ancestors#38): the law itself,
        // normalised over labelled unoriented trees
        for (String f : List.of("taxa" + FOSSIL_AGES_VS + ")", "rootAge" + FOSSIL_AGES_VS + ", conditionOnRoot)",
                "origin" + FOSSIL_AGES_VS + ", origin)"))
            EXPECTED.put(FOSSIL_AGES + f, REFERENCE);
        EXPECTED.put(FOSSIL_COUNT, REFERENCE);
        for (String family : TAXA_FAMILIES) EXPECTED.put(family, REFERENCE);
        // the same option at a sampling rate of zero is the birth-death prior, with the birth and
        // death rates given as they are: every rate but deathRate = birthRate
        for (String family : List.of(BDMM, BDMM_EQ)) {
            EXPECTED.put(family, DIFFERS);
            NOTES.put(family, "BDMM-Prime is given a root age or an origin and conditions on sampled descendants, "
                    + "on both sides of the root here, where the reference is given the number of taxa: another "
                    + "law, whose density differs from the reference by an amount that depends on the rates."
                    + (family.equals(BDMM_EQ) ? " At deathRate = birthRate its analytical solution refuses, and "
                    + "this is its numerical one." : ""));
        }
        EXPECTED.put(BD_RATES_TAXA, REFERENCE);
        EXPECTED.put(BD_RATES_ROOT, REFERENCE);
        // given the origin, the engines' density ranges over the number of taxa: it is compared with
        // the prior given the origin and the number of taxa times the law of that number
        // (bdTaxaOriginLaw, lintegral_bdSampleOriginLaw)
        EXPECTED.put(BD_JOINT_BDMM, REFERENCE);
        NOTES.put(BD_JOINT_BDMM, "BDMM-Prime given the origin conditions on a sampled descendant. Its density is the "
                + "birth-death prior given the origin and the number of taxa times the probability of that number "
                + "given the origin and a sampled tip: the reference here is logDensity + logTaxaDensity.");
        EXPECTED.put(BD_JOINT_BDMM_EQ, REFERENCE);
        TOLERANCES.put(BD_JOINT_BDMM_EQ, 1e-6);
        NOTES.put(BD_JOINT_BDMM_EQ, "At deathRate = birthRate BDMM-Prime's analytical solution refuses, and this is "
                + "its numerical one, compared to 1e-6: the largest difference is 4.3e-7.");
        if (LABELLED) {
            EXPECTED.put(BD_JOINT_SA, REFERENCE);
        } else {
            EXPECTED.put(BD_JOINT_SA, CONSTANT);
            CONSTANTS.put(BD_JOINT_SA, FACTORIAL);
            NOTES.put(BD_JOINT_SA, "BEAST = reference + log n!, as at a positive sampling rate "
                    + "(CompEvol/sampled-ancestors#34): the density of the tree and its number of tips jointly, "
                    + "without the 1/n! of the labellings of the taxa.");
        }
        if (CRITICAL) {
            EXPECTED.put(BD_JOINT_SA_EQ, LABELLED ? REFERENCE : CONSTANT);
            if (!LABELLED) CONSTANTS.put(BD_JOINT_SA_EQ, FACTORIAL);
        } else {
            EXPECTED.put(BD_JOINT_SA_EQ, NO_VALUE);
            NOTES.put(BD_JOINT_SA_EQ, "At deathRate = birthRate and samplingRate = 0 SABirthDeathModel gives NaN, "
                    + "on each of the 12 cases.");
        }
        // the death rate near the birth rate: the same densities, with digits lost
        String bound = "n 2^-52 birthRate / |birthRate - deathRate|, n the number of taxa.";
        for (boolean root : new boolean[]{false, true}) {
            for (boolean labelled : new boolean[]{false, true}) {
                String close = of((root ? "BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot)"
                        : "BirthDeath(…, taxa) vs BirthDeathGernhard08Model") + (labelled ? ", type=labeled" : ""), NEAR);
                Constant constant = labelled ? NONE : root ? GERNHARD_ROOT : GERNHARD;
                EXPECTED.put(close, DIFFERS);
                LOSES_DIGITS.put(close, new LosesDigits(constant, 2, 1));
                NOTES.put(close, "With the death rate near the birth rate BirthDeathGernhard08Model loses digits. The largest "
                        + "difference from the reference" + (labelled ? "" : " + " + constant.formula) + " is "
                        + (root ? "3.1e-3" : "1.4e-3") + " at birth rate 1 and death rate 1 - 1e-13, and "
                        + (root ? "3.6e-12" : "3.3e-12") + " at birth rate 2 and death rate 1.9999; it has no value to "
                        + "compare at a death rate above the birth rate, birthDiffRate being positive. The expression is "
                        + "rho + ((1 - rho) - a) e^(-r h) in calcLogNodeProbability, r the difference of the rates and a their "
                        + "ratio: its value is of the size of r, and is what is left of two numbers of the size of rho."
                        + HELD + "2 " + bound);
            }
            String joint = of(root ? BD_ROOT_JOINT_BDMM : BD_JOINT_BDMM, NEAR);
            EXPECTED.put(joint, DIFFERS);
            LOSES_DIGITS.put(joint, new LosesDigits(NONE, 100, 1));
            NOTES.put(joint, "With the death rate near the birth rate the analytical solution of BDMM-Prime loses digits. "
                    + "The largest difference from the reference is " + (root ? "5.6e-2" : "6.1e-2") + " at birth rate 1 and "
                    + "death rate 1 - 1e-13, 2.9e-5 at birth rate 1 and death rate 1 + 1e-9, and "
                    + "1.2e-10 at birth rate 2 and death rate 1.9999. The expression is the sum of (B + 1) e^(A s) and 1 - B, "
                    + "in get_logq_i and get_log_p_i, with A = |lambda - mu| at a sampling rate of 0: B is divided by A, and "
                    + "two numbers as large as lambda/A are added to give one of the size of 1. logSumExp has them by their "
                    + "logs, whose rounding is a further factor of about the log of lambda/A." + HELD + "100 " + bound);
            // SABirthDeathModel, with the second rule on the arguments
            String sa = root ? BD_ROOT_JOINT_SA : BD_JOINT_SA, less = of(sa, LESS_CLOSE), closer = of(sa, CLOSER);
            if (CRITICAL) {
                for (String close : List.of(less, closer)) {
                    EXPECTED.put(close, LABELLED ? REFERENCE : CONSTANT);
                    if (!LABELLED) CONSTANTS.put(close, FACTORIAL);
                }
            } else {
                EXPECTED.put(less, DIFFERS);
                LOSES_DIGITS.put(less, new LosesDigits(LABELLED ? NONE : FACTORIAL, 1, 2));
                String q = "q(t) = e^(c1 t) (1 + c2)^2 + e^(-c1 t) (1 - c2)^2 + 2 (1 - c2^2), with c1 = |birthRate - "
                        + "deathRate| at samplingRate = 0: c2 is divided by c1, and numbers as large as (birthRate/c1)^2 are "
                        + "added to give one of the size of 1.";
                NOTES.put(less, "With the death rate near the birth rate SABirthDeathModel loses digits. At birth rate 2 and "
                        + "death rate 1.9999 the largest difference from the reference" + (LABELLED ? "" : " + log n!") + " is "
                        + (root ? "2.5e-8" : "2.2e-8") + ". The expression is " + q + HELD
                        + "n 2^-52 (birthRate / |birthRate - deathRate|)^2, n the number of taxa.");
                EXPECTED.put(closer, NO_VALUE);
                NOTES.put(closer, "With the death rate this near the birth rate, and samplingRate = 0, SABirthDeathModel gives an "
                        + "infinite value, on each of the 12 cases (birth rate 1, death rate 1 - 1e-13 and 1 + 1e-9). No digit is "
                        + "left of " + q + " The sum is 0, and the density is divided by it.");
            }
        }
        // the density given the taxa, and the law of the taxa, of the same model with conditionOnFossilAges
        EXPECTED.put(of(BD_RATES_TAXA, NEAR), REFERENCE);
        EXPECTED.put(of(BDMM, NEAR), DIFFERS);
        NOTES.put(of(BDMM, NEAR), "Another law, as at the other rates, and with the death rate near the birth rate BDMM-Prime "
                + "loses digits: the same value is compared with the reference times the law of the number of taxa, and held "
                + "to a bound there.");
        for (String family : List.of(BD_RATES_ROOT, BD_TAXA_ROOT, BD_TAXA_ORIGIN)) {
            String close = of(family, NEAR), k = family.equals(BD_TAXA_ORIGIN) ? "n + 1" : "n + 2";
            String t = family.equals(BD_TAXA_ORIGIN) ? "the origin" : "the root age";
            String sign = family.equals(BD_RATES_ROOT) ? "" : "-";
            EXPECTED.put(close, DIFFERS);
            KNOWN.put(close, sign + "(" + k + ") log (B'(t)/B(t)) where |birthRate - deathRate| t / 2 < 1e-8, and 0 elsewhere");
            NOTES.put(close, "BEAST = reference " + (sign.isEmpty() ? "+" : "-") + " (" + k + ") log (B'(t)/B(t)) where y = "
                    + "|birthRate - deathRate| t / 2 is below 1e-8, t " + t + ", and the reference elsewhere. B(t) = "
                    + "1 + e^(-2y) + a t (1 - e^(-2y))/(2y), a = birthRate (2 rho - 1) + deathRate, and B' has 1 in the place of "
                    + "(1 - e^(-2y))/(2y), which is 1 - y to the first order: FossilAgesNormaliser.logB takes 1 when y is below "
                    + "1e-8. The largest difference is " + (family.equals(BD_TAXA_ORIGIN) ? "5.1e-9" : "3.1e-9") + ", at birth rate 1 "
                    + "and death rate 1 + 1e-9; it is " + (family.equals(BD_TAXA_ORIGIN) ? "5.1e-13" : "3.1e-13")
                    + " at death rate 1 - 1e-13, and 0 to rounding at birth rate 2 and death rate 1.9999. The check holds "
                    + "every case to this amount.");
        }
        // BESP (laduplessis/besp), the coalescent and the sampling of the taxa in one density
        EXPECTED.put(POISSON, CONSTANT);
        CONSTANTS.put(POISSON, FACTORIAL);
        NOTES.put(POISSON, "BESP with one population size and one sampling intensity beta is the coalescent "
                + "density times, for the ages of the tips, the product of the intensity beta N over the tips "
                + "times exp of minus its integral from the youngest tip to the oldest: the coalescent prior "
                + "times the formula of the density of the Poisson taxa law with the window set to the span of "
                + "the taxa, without the 1/n! of the labellings. The window of the reference is read off the taxa after they are sampled, which no generative law can do: the value is the density of neither generative law of the taxa. Against the Poisson taxa law on a window [0, T] given beforehand it lacks exp of minus the integral of the intensity from the oldest taxon to T, and against the arrivals taxa law, given the number of taxa, it has the intensity at the youngest taxon as an extra factor; each depends on the parameters sampled. "
                + "It takes no window, and the cases on a window that ends after the oldest taxon are not "
                + "compared. Its sizes and intensities change at events of the tree and not at fixed times, so "
                + "the cases with a skyline are not compared.");
        // given the root age, the same: the prior given the root age and the number of taxa times
        // the law of that number (bdTaxaRootAgeLaw, lintegral_bdSampleRootAgeLaw)
        EXPECTED.put(BD_ROOT_JOINT_BDMM, REFERENCE);
        NOTES.put(BD_ROOT_JOINT_BDMM, "BDMM-Prime with conditionOnRoot conditions on a sampled descendant on each "
                + "side of the root. Its density is the birth-death prior given the root age and the number of taxa "
                + "times the probability of that number given the root age and that event: the reference here is "
                + "logDensity + logTaxaDensity.");
        EXPECTED.put(BD_ROOT_JOINT_BDMM_EQ, REFERENCE);
        TOLERANCES.put(BD_ROOT_JOINT_BDMM_EQ, 1e-6);
        NOTES.put(BD_ROOT_JOINT_BDMM_EQ, "At deathRate = birthRate BDMM-Prime's analytical solution refuses, and "
                + "this is its numerical one, compared to 1e-6.");
        if (LABELLED) {
            EXPECTED.put(BD_ROOT_JOINT_SA, REFERENCE);
        } else {
            EXPECTED.put(BD_ROOT_JOINT_SA, CONSTANT);
            CONSTANTS.put(BD_ROOT_JOINT_SA, FACTORIAL);
            NOTES.put(BD_ROOT_JOINT_SA, "BEAST = reference + log n!, as given the origin and as at a positive sampling "
                    + "rate (CompEvol/sampled-ancestors#34): the density of the tree and its number of tips jointly, "
                    + "without the 1/n! of the labellings of the taxa.");
        }
        if (CRITICAL) {
            EXPECTED.put(BD_ROOT_JOINT_SA_EQ, LABELLED ? REFERENCE : CONSTANT);
            if (!LABELLED) CONSTANTS.put(BD_ROOT_JOINT_SA_EQ, FACTORIAL);
        } else {
            EXPECTED.put(BD_ROOT_JOINT_SA_EQ, NO_VALUE);
            NOTES.put(BD_ROOT_JOINT_SA_EQ, "At deathRate = birthRate and samplingRate = 0 SABirthDeathModel gives NaN, "
                    + "on each of the 12 cases.");
        }
        // the fossilized birth-death laws with rates by epoch, by BDMM-Prime and by BDSKY
        for (boolean root : new boolean[]{false, true}) {
            String given = root ? "the root age" : "the origin", each = root ? " on each side of the root" : "";
            for (boolean bdsky : new boolean[]{false, true}) {
                String engine = bdsky ? "BDSKY" : "BDMM-Prime", ages = epochs(FOSSIL_AGES, root, bdsky, true, "");
                EXPECTED.put(ages, DIFFERS);
                NOTES.put(ages, engine + " is the density of the tree and the sampling ages jointly, given " + given
                        + " and a sample" + each + ", where the reference is the density of the tree given the ages: "
                        + "another law, whose density differs from the reference by an amount that depends on the "
                        + "rates and the ages.");
                for (boolean sample : root ? new boolean[]{true} : new boolean[]{true, false}) {
                    String joint = epochs(FOSSIL_JOINT, root, bdsky, sample, "");
                    EXPECTED.put(joint, bdsky ? CONSTANT : REFERENCE);
                    if (bdsky) CONSTANTS.put(joint, FACTORIAL);
                    NOTES.put(joint, (bdsky ? "BEAST = reference + log n!, the number of labellings of the taxa. " : "")
                            + "The reference is the density of the tree and the sampling ages jointly, the taxa labelled "
                            + "uniformly at random: logDensity + logNormaliser + (n-1) log 2 - log n!"
                            + (!sample ? ", with no condition on a sample."
                            : root ? " + 2 log (g(R) / (1 - p₀(R))), R the root age, given a sample on each side of the root."
                            : " - log (1 - p₀(T)), T the origin, given a sample.")
                            + " An event at a change time has the rates of the older epoch in " + engine
                            + ", as in the reference.");
                    String ancestor = epochs(FOSSIL_JOINT, root, bdsky, sample, ANCESTOR);
                    EXPECTED.put(ancestor, DIFFERS);
                    KNOWN.put(ancestor, bdsky ? "log n! - log p₀(c), c the change time"
                            : "-log (g(c) / g(s)), c the change time and s the start of the epoch below it");
                    NOTES.put(ancestor, bdsky ? "BEAST = reference + log n! - log p₀(c) at a sampled ancestor whose age is "
                            + "a change time c, p₀(c) the probability that a lineage at c leaves no sample: BDSKY counts "
                            + "the sampled ancestors at c among the samples of an event at c, of which there are none, "
                            + "and divides by p₀(c) (BEAST2-Dev/bdsky#36)."
                            : "BEAST = reference - log (g(c) / g(s)) at a sampled ancestor whose age is a change time c, s "
                            + "the start of the epoch below it: the analytical solution leaves out the factor of the "
                            + "lineage below the ancestor in the epoch below c. The numerical solution has it "
                            + "(tgvaughan/BDMM-Prime#28).");
                    if (bdsky) {
                        String above = epochs(FOSSIL_JOINT, root, true, sample, above(root));
                        EXPECTED.put(above, DIFFERS);
                        KNOWN.put(above, "log n! + log (g(c) / g(s)), c the last change time and s the start of the "
                                + "epoch of " + given);
                        NOTES.put(above, "BEAST = reference + log n! + log (g(c) / g(s)) when a change time c, given as an "
                                + "age, is above " + given + ", s the start of the epoch of " + given + ": BDSKY "
                                + "multiplies by the factor of a lineage from " + given + "'s epoch up to c, where the "
                                + "process has not started. The change time should have no effect, as in the reference "
                                + "(BEAST2-Dev/bdsky#37).");
                    }
                }
            }
            for (boolean tight : new boolean[]{false, true}) {
                String side = tight ? NUMERICAL_TIGHT : NUMERICAL;
                String small = epochs(FOSSIL_JOINT, root, false, true, "") + side;
                String large = epochs(FOSSIL_JOINT, root, false, true, LARGE) + side;
                String ignored = tight ? " The input relTolerance is 1e-12 here and the error is that of the default, 1e-7: "
                        + "P0GeSystem.safeIntegrate, which integrates along the branches, has the relative tolerance "
                        + "1e-7 written in it, and the input reaches only the integration of the probability of no sample "
                        + "from the present to each tip and to the start of the process." : "";
                EXPECTED.put(small, REFERENCE);
                TOLERANCES.put(small, 1e-6);
                NOTES.put(small, "The numerical solution of BDMM-Prime, compared to 1e-6, on every case of at most 10 taxa, "
                        + "with a sampled ancestor at a change time among them: the largest difference is "
                        + (root ? tight ? "3.7e-7" : "3.5e-7" : tight ? "4.1e-7" : "4.5e-7")
                        + ", and it grows with the number of taxa." + ignored);
                EXPECTED.put(large, DIFFERS);
                TOLERANCES.put(large, 1e-6);
                SOLVER_ERRORS.put(large, new SolverError(1e-7));
                NOTES.put(large, "The numerical solution of BDMM-Prime has an error that grows with the number of taxa, about "
                        + "5e-8 for each, and passes 1e-6 on trees of 30: the largest difference from the reference is "
                        + (root ? tight ? "1.8e-6" : "1.9e-6" : tight ? "1.9e-6" : "2.0e-6") + " on 30 taxa and "
                        + (root ? tight ? "4.8e-6" : "4.9e-6" : tight ? "5.1e-6" : "5.2e-6") + " on 100. It is the error of the "
                        + "Dormand-Prince integrator, run along each branch with a relative tolerance of 1e-7, and the errors "
                        + "of the branches add up, BEAST being above the reference on every case." + ignored
                        + " The analytical solution is the reference on these trees. The check holds each case "
                        + "below (2n - 1) 1e-7, n the number of taxa.");
            }
        }
        // the birth-death prior with rates by epoch, the taxa all at the present, by BDMM-Prime and by BDSKY
        for (boolean root : new boolean[]{false, true}) {
            String age = root ? "R" : "T", given = root ? "the root age" : "the origin";
            String sample = root ? "a sample on each side of the root" : "a sample";
            String count = root ? "log ((n-1) (4 rho)^n g(R)^2 u(R)^(n-2)) - 2 log (1 - p₀(R))"
                    : "log ((4 rho)^n g(T) u(T)^(n-1)) - log (1 - p₀(T))";
            String where = ", " + age + " " + given + ", p₀ the probability of no sample, g the density of a lineage (1/4 "
                    + "at the present) and u the integral of birthRate g from the present, which the check computes by epoch";
            for (boolean bdsky : new boolean[]{false, true}) {
                String engine = bdsky ? "BDSKY" : "BDMM-Prime", labels = bdsky ? "log n! - (n-1) log 2" : "";
                for (String cases : !bdsky ? List.of("") : root ? List.of("", above(true))
                        : List.of("", above(false), BRANCHING)) {
                    boolean above = cases.equals(above(root)), branching = cases.equals(BRANCHING);
                    String extra = above ? " + log (g(c) / g(s)), c the last change time and s the start of the epoch of "
                            + given : branching ? " - log (g(c) / g(s)), c the change time and s the start of the epoch "
                            + "below it" : "";
                    String more = above ? ABOVE_NOTE : branching ? BRANCHING_NOTE : "";
                    String law = bdEpochs(false, root, bdsky, cases), joint = bdEpochs(true, root, bdsky, cases);
                    EXPECTED.put(law, DIFFERS);
                    KNOWN.put(law, count + (bdsky ? " + " + labels : "") + extra);
                    NOTES.put(law, engine + " is the density of the tree and its number of tips jointly, given " + given
                            + " and " + sample + ", where the reference is given the number of taxa: BEAST = reference + "
                            + KNOWN.get(law) + where + "." + more);
                    EXPECTED.put(joint, above || branching ? DIFFERS : bdsky ? CONSTANT : REFERENCE);
                    if (above || branching) KNOWN.put(joint, labels + extra);
                    else if (bdsky) CONSTANTS.put(joint, ORIENTED_LABELS);
                    NOTES.put(joint, (bdsky ? "BEAST = reference + " + labels + extra + ": with no removalProbability BDSKY is "
                            + "the density of the oriented tree without the 1/n! of the labellings of the taxa. " : "")
                            + "The reference is the birth-death prior given " + given + " and the number of taxa times the "
                            + "probability of that number given " + sample + ": logDensity + " + count + where + "."
                            + more);
                }
                for (boolean joint : new boolean[]{false, true}) {
                    String equal = bdEpochs(joint, root, bdsky, EQUAL);
                    EXPECTED.put(equal, NO_VALUE);
                    NOTES.put(equal, bdsky ? "With deathRate = birthRate and no sampling through time in an epoch, the youngest "
                            + "here, BDSKY gives NaN." : "With deathRate = birthRate and no sampling through time in an epoch "
                            + "the analytical solution of BDMM-Prime refuses: \"Analytical BDSKY tree prior calculation "
                            + "cannot handle birthRate-deathRate-samplingRate = 0 and samplingRate = 0\". Its numerical "
                            + "solution has a value.");
                }
            }
            String numerical = bdEpochs(true, root, false, "") + NUMERICAL;
            EXPECTED.put(numerical, REFERENCE);
            TOLERANCES.put(numerical, 1e-6);
            NOTES.put(numerical, "The numerical solution of BDMM-Prime, compared to 1e-6, on every case, those with "
                    + "deathRate = birthRate in an epoch among them: the largest difference is 2.7e-7.");
        }
        // the multispecies coalescent of beast-base (*BEAST)
        EXPECTED.put(MSC, REFERENCE);
        NOTES.put(MSC, "A pair of lineages in a branch coalesces at the rate 1/(ploidy × size), the size being "
                + "the entry of bottomPopSize at the number of the node below the branch: with ploidy=1 that is the "
                + "1/size of the reference. The default is ploidy=2, half that rate at the same size.");
        EXPECTED.put(MSC_DATED, NO_VALUE);
        NOTES.put(MSC_DATED, "GeneTreeForSpeciesTreeDistribution refuses a gene tree with a tip at an age above 0: "
                + "\"Cannot deal with taxon …, which has non-zero height\".");
        // sampled-ancestors (CompEvol/sampled-ancestors)
        for (String f : List.of("origin vs SABirthDeathModel(conditionOnSampling)",
                "rootAge vs SABirthDeathModel(conditionOnRoot, conditionOnSampling)")) {
            if (LABELLED) {
                EXPECTED.put(FOSSIL_JOINT + f, REFERENCE);
                continue;
            }
            EXPECTED.put(FOSSIL_JOINT + f, CONSTANT);
            CONSTANTS.put(FOSSIL_JOINT + f, FACTORIAL);
            NOTES.put(FOSSIL_JOINT + f, "BEAST = reference + log n!. The reference is the density of the tree and the "
                    + "taxa jointly, the taxa labelled uniformly at random: the tree prior given the taxa and their ages "
                    + "times the law of the number of taxa and their ages given a sample"
                    + (f.contains("Root") ? " on each side of the root" : "") + ". n! is the number of labellings.");
        }
        for (String f : List.of("origin vs SABirthDeathModel(conditionOnSampling)",
                "origin vs SABirthDeathModel(conditionOnRhoSampling)",
                "rootAge vs SABirthDeathModel(conditionOnRoot, conditionOnSampling)",
                "rootAge vs SABirthDeathModel(conditionOnRoot, conditionOnRhoSampling)")) {
            String family = "FossilizedBirthDeath given the taxa and ages, " + f;
            EXPECTED.put(family, DIFFERS);
            NOTES.put(family, "SABirthDeathModel is the density of the tree and the sampling ages jointly, given "
                    + (f.contains("Rho") ? "a sample at the present" : "a sample")
                    + (f.contains("Root") ? " on each side of the root" : "")
                    + ", where the reference is the density of the tree given the ages: another law, whose "
                    + "density differs from the reference by an amount that depends on the rates and the ages.");
        }
    }


    /** The families of {@link #EXPECTED} that may have no case compared, each with the reason: those
     * of an option that the sampled-ancestors on the class path does not have. Any other family with
     * no case compared fails the check under --strict. */
    static Map<String, String> absent() {
        Map<String, String> m = new LinkedHashMap<>();
        for (String family : EXPECTED.keySet()) {
            if (!HAS_FOSSIL_AGES && family.contains(FOSSIL_AGES_VS))
                m.put(family, "this sampled-ancestors has no conditionOnFossilAges (CompEvol/sampled-ancestors#38)");
            if (!HAS_TAXA_MODEL && (family.equals(FOSSIL_COUNT) || family.contains(TAXA_VS)))
                m.put(family, "this sampled-ancestors has no SABirthDeathTaxaModel (CompEvol/sampled-ancestors#38)");
        }
        return m;
    }

    /** SABirthDeathModel conditioned on the taxa and their ages: given the root age, given the
     * origin, or with the origin integrated out. */
    static double fossilAges(Tree tree, double lam, double mu, double psi, double rho, boolean root, Double origin) {
        return conditioned(new SABirthDeathModel(), tree, lam, mu, psi, rho, root, origin);
    }

    /** SABirthDeathTaxaModel, the law of the taxa: given the root age, given the origin, or the
     * fossil ages given the numbers of taxa, the origin integrated out. */
    static double taxaLaw(Tree tree, double lam, double mu, double psi, double rho, boolean root, Double origin) {
        return conditioned(taxaModel(), tree, lam, mu, psi, rho, root, origin);
    }

    /** log (B'(t)/B(t)) at a sampling rate of 0, B' what FossilAgesNormaliser.logB has for B: where
     * y = |b - d| t / 2 is below 1e-8 it takes 1 for (1 - e^(-2y)) / (2y). */
    static double saB(double b, double d, double rho, double t) {
        double y = Math.abs(b - d) * t / 2, a = b * (2 * rho - 1) + d, h = -Math.expm1(-2 * y) / (2 * y);
        return y < 1e-8 ? Math.log1p(a * t * (1 - h) / (1 + Math.exp(-2 * y) + a * t * h)) : 0;
    }

    /** The model with conditionOnFossilAges set, without removal. */
    static double conditioned(SABirthDeathModel m, Tree tree, double lam, double mu, double psi, double rho,
                              boolean root, Double origin) {
        List<Object> in = new ArrayList<>(List.of("tree", tree, "birthRate", pos(lam),
                "deathRate", new RealScalarParam<>(mu, NonNegativeReal.INSTANCE),
                "samplingRate", new RealScalarParam<>(psi, NonNegativeReal.INSTANCE),
                "removalProbability", new RealScalarParam<>(0.0, UnitInterval.INSTANCE),
                "rho", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                "conditionOnSampling", false, "conditionOnRhoSampling", false,
                "conditionOnFossilAges", true, "conditionOnRoot", root));
        if (origin != null) in.addAll(List.of("origin", pos(origin)));
        m.initByName(in.toArray());
        return m.calculateLogP();
    }

    record Row(String family, String tree, int n, double unoriented, double oriented, double beast) {}

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: BeastCheck reference-densities.json [--strict] [--json report.json] [--fossil-laws]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(1, args.length);
        boolean strict = options.contains("--strict");
        // --fossil-laws: the run is of a sampled-ancestors that has the laws given the taxa, and
        // fails when it has not, where without the option their families may be absent
        if (options.contains("--fossil-laws") && !(HAS_FOSSIL_AGES && HAS_TAXA_MODEL)) {
            System.err.println("--fossil-laws: this sampled-ancestors has no conditionOnFossilAges or no "
                    + "SABirthDeathTaxaModel");
            System.exit(1);
        }
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        Object json = new Json(Files.readString(Path.of(args[0]))).value();
        // the difference from the reference of a row of a family of KNOWN: the logNormaliser of its case
        @SuppressWarnings("unchecked") Map<String, Object>[] current = new Map[1];
        Map<Row, Double> known = new java.util.IdentityHashMap<>();
        // the bound on the difference of a row of a family of LOSES_DIGITS or SOLVER_ERRORS
        Map<Row, Double> bounds = new java.util.IdentityHashMap<>();
        List<Row> rows = new ArrayList<>() {
            @Override public boolean add(Row r) {
                Object z = current[0] == null ? null : current[0].get("logNormaliser");
                if (KNOWN.containsKey(r.family) && z != null) known.put(r, (Double) z);
                LosesDigits lost = LOSES_DIGITS.get(r.family);
                if (lost != null) {
                    @SuppressWarnings("unchecked") Map<String, Object> q = (Map<String, Object>) current[0].get("arguments");
                    bounds.put(r, lost.bound(r.n, num(q, "birthRate"), num(q, "deathRate")));
                }
                SolverError solver = SOLVER_ERRORS.get(r.family);
                if (solver != null) bounds.put(r, solver.bound(r.n));
                return super.add(r);
            }
        };
        Map<String, Integer> skipped = new LinkedHashMap<>();
        List<String> errors = new ArrayList<>();
        // the coalescent prior at a constant size, by tree and size: the tree part of BESP's density
        Map<String, Double> coalescentOf = new java.util.HashMap<>();
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            @SuppressWarnings("unchecked") Map<String, Object> q = (Map<String, Object>) c.get("arguments");
            if (((String) c.get("distribution")).endsWith(".Coalescent") && q.get("populationSize") instanceof Double th)
                coalescentOf.put(c.get("tree") + " " + th, (Double) c.get("logDensity"));
        }
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            current[0] = c;
            if (((String) c.get("distribution")).endsWith(".PreferentialPoissonTaxa")) {
                // a law of the number of taxa and their ages: BESP's density of the tree and the ages, as
                // it returns it, against the coalescent prior plus the law of the taxa, on the cases whose
                // window ends at the oldest taxon
                @SuppressWarnings("unchecked") Map<String, Object> q = (Map<String, Object>) c.get("arguments");
                String name = (String) c.get("tree");
                double[] theta = doubles(q.get("populationSizes"));
                Double coal = coalescentOf.get(name + " " + theta[0]);
                Tree dated = new TreeParser((String) c.get("newick"), false);
                double oldest = 0;
                for (int i = 0; i < dated.getLeafNodeCount(); i++) oldest = Math.max(oldest, dated.getNode(i).getHeight());
                if (Math.abs(num(q, "window") - oldest) > 1e-12) {
                    skipped.merge("the Poisson taxa law on a window that ends after the oldest taxon (BESP takes no "
                            + "window)", 1, Integer::sum);
                    continue;
                }
                if (theta.length > 1 || num(q, "beta1") != 1 || coal == null) {
                    skipped.merge("the Poisson taxa law on a skyline, with beta1 other than 1, or on a tree with no "
                            + "Coalescent case of that size (BESP's intensity is beta N, and its sizes change at "
                            + "events of the tree)", 1, Integer::sum);
                    continue;
                }
                try {
                    Tree tree = new TreeParser((String) c.get("newick"), false);
                    int n = tree.getLeafNodeCount();
                    double beta = Math.exp(num(q, "beta0")), ref = coal + (Double) c.get("logDensity");
                    bsp.distributions.BESP besp = new bsp.distributions.BESP();
                    besp.initByName("popSizes", Double.toString(theta[0]), "popSizeGroupSizes",
                            Integer.toString(2 * n - 1), "samplingIntensity", Double.toString(beta),
                            "samplingIntensityGroupSizes", Integer.toString(n),
                            "treeIntervals", new beast.base.evolution.tree.TreeIntervals(tree));
                    rows.add(new Row(POISSON, name, n, ref, ref, besp.calculateLogP()));
                } catch (Throwable e) {
                    System.out.printf("ERROR %s on %s: %s%n", POISSON, name, e);
                    errors.add(POISSON + " on " + name + ": " + e);
                }
                continue;
            }
            if (!c.containsKey("logDensityOriented")) continue;   // not a tree prior
            @SuppressWarnings("unchecked") Map<String, Object> a = (Map<String, Object>) c.get("arguments");
            String dist = ((String) c.get("distribution")).replaceAll(".*\\.", "");
            String newick = (String) c.get("newick");
            Tree tree = new TreeParser(newick, false);
            String family = null;
            Double v = null;
            try {
                if (dist.equals("Yule")) {
                    family = "Yule(birthRate, taxa) vs YuleModel";
                    YuleModel m = new YuleModel();
                    m.initByName("tree", tree, "birthDiffRate", pos(num(a, "birthRate")));
                    v = m.calculateLogP();
                } else if (dist.equals("Coalescent") && a.get("populationSize") instanceof Double theta) {
                    family = (a.containsKey("taxa") ? "Coalescent(populationSize, dated taxa)"
                            : "Coalescent(populationSize, taxa)") + " vs Coalescent(ConstantPopulation)";
                    ConstantPopulation p = new ConstantPopulation();
                    p.initByName("popSize", pos(theta));
                    v = coalescent(tree, p);
                } else if (dist.equals("Coalescent")) {
                    String f = (String) a.get("populationSize");
                    Map<String, Double> q = named(f);
                    if (f.startsWith("exponentialPopulationFunction") && !q.containsKey("ancestralPopulationSize")) {
                        double g = q.get("growthRate");
                        family = "Coalescent(exponentialPopulationFunction, growthRate "
                                + (g < 0 ? "< 0" : "≥ 0") + ") vs Coalescent(ExponentialGrowth)";
                        ExponentialGrowth p = new ExponentialGrowth();
                        p.initByName("popSize", pos(q.get("populationSize")),
                                "growthRate", new RealScalarParam<>(g, Real.INSTANCE));
                        v = coalescent(tree, p);
                        // PopFunc's ExponentialGrowth, the same function
                        popfunc.beast.evolution.populationmodel.ExponentialGrowth pf =
                                new popfunc.beast.evolution.populationmodel.ExponentialGrowth();
                        pf.initByName("N0", pos(q.get("populationSize")),
                                "GrowthRate", new RealScalarParam<>(g, Real.INSTANCE));
                        rows.add(new Row("Coalescent(exponentialPopulationFunction, growthRate "
                                + (g < 0 ? "< 0" : "≥ 0") + ") vs Coalescent(PopFunc ExponentialGrowth)",
                                (String) c.get("tree"), tree.getLeafNodeCount(),
                                (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"),
                                coalescent(tree, pf)));
                    } else if (f.startsWith("exponentialPopulationFunction")) {
                        family = "Expansion: Coalescent(exponentialPopulationFunction, ancestralPopulationSize) "
                                + "vs Coalescent(PopFunc ExponentialGrowth, NA)";
                        popfunc.beast.evolution.populationmodel.ExponentialGrowth pf =
                                new popfunc.beast.evolution.populationmodel.ExponentialGrowth();
                        pf.initByName("N0", pos(q.get("populationSize")),
                                "GrowthRate", new RealScalarParam<>(q.get("growthRate"), Real.INSTANCE),
                                "NA", pos(q.get("ancestralPopulationSize")),
                                "I_na", new IntScalarParam<>(1, NonNegativeInt.INSTANCE));
                        v = coalescent(tree, pf);
                    } else if (f.startsWith("logisticPopulationFunction") && q.get("growthRate") < 0) {
                        skipped.merge("Coalescent(logisticPopulationFunction, growthRate < 0) (PopFunc's "
                                + "LogisticGrowth has b ≥ 0)", 1, Integer::sum);
                    } else if (f.startsWith("logisticPopulationFunction")) {
                        family = "Coalescent(logisticPopulationFunction) vs Coalescent(PopFunc LogisticGrowth)";
                        LogisticGrowth pf = new LogisticGrowth();
                        pf.initByName("t50", new RealScalarParam<>(q.get("inflectionAge"), NonNegativeReal.INSTANCE),
                                "nCarryingCapacity", pos(q.get("carryingCapacity")),
                                "b", new RealScalarParam<>(q.get("growthRate"), NonNegativeReal.INSTANCE));
                        v = coalescent(tree, pf);
                    } else if (f.startsWith("expansionPopulationFunction")) {
                        boolean na = q.containsKey("ancestralPopulationSize");
                        family = "exponential plateau: Coalescent(expansionPopulationFunction"
                                + (na ? ", ancestralPopulationSize" : "") + ") vs Coalescent(PopFunc ExpansionGrowth)";
                        ExpansionGrowth pf = new ExpansionGrowth();
                        // NA is a required input, used only when I_na = 1
                        pf.initByName("NC", pos(q.get("populationSize")), "r", pos(q.get("growthRate")),
                                "x", new RealScalarParam<>(q.get("transitionAge"), Real.INSTANCE),
                                "NA", pos(na ? q.get("ancestralPopulationSize") : 1.0),
                                "I_na", new IntScalarParam<>(na ? 1 : 0, NonNegativeInt.INSTANCE));
                        v = coalescent(tree, pf);
                    } else {
                        skipped.merge("Coalescent(" + f.replaceAll("\\(.*", "")
                                + (q.containsKey("ancestralPopulationSize") ? ", ancestralPopulationSize" : "")
                                + ")", 1, Integer::sum);
                    }
                } else if (dist.equals("SkylineCoalescent") && a.containsKey("groupSizes")) {
                    family = "SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkyline";
                    double[] theta = doubles(a.get("populationSizes"));
                    int[] g = ints(a.get("groupSizes"));
                    BayesianSkyline m = new BayesianSkyline();
                    m.initByName("popSizes", new RealVectorParam<>(theta, PositiveReal.INSTANCE),
                            "groupSizes", new IntSimplexParam<>(g, PositiveInt.INSTANCE, tree.getInternalNodeCount()),
                            "treeIntervals", new TreeIntervals(tree));
                    v = m.calculateLogP();
                } else if (dist.equals("BirthDeath")) {
                    double b = num(a, "birthRate"), d = num(a, "deathRate"), rho = num(a, "samplingProbability");
                    boolean root = a.containsKey("rootAge");
                    String close = near(b, d) ? NEAR : "";
                    if (HAS_FOSSIL_AGES && (b != d || CRITICAL))
                    {
                        Row r = new Row(of(root ? BD_RATES_ROOT : BD_RATES_TAXA, close), (String) c.get("tree"),
                                tree.getLeafNodeCount(), (Double) c.get("logDensity"),
                                (Double) c.get("logDensityOriented"), fossilAges(tree, b, d, 0.0, rho, root, null));
                        rows.add(r);
                        if (KNOWN.containsKey(r.family)) known.put(r, (r.n + 2) * saB(b, d, rho, num(a, "rootAge")));
                    }
                    if (root) {
                        checkCount(c, b, d, rho, num(a, "rootAge"), true, tree.getLeafNodeCount(), errors);
                        double bdmmValue = bdmm(tree, b, d, rho, b != d);
                        rows.add(new Row(b == d ? BDMM_EQ : of(BDMM, close), (String) c.get("tree"), tree.getLeafNodeCount(),
                                (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"), bdmmValue));
                        // the same value, and SABirthDeathModel's, against the density of the tree and
                        // its number of tips jointly, given the root age and a sampled tip on each side
                        double taxa = (Double) c.get("logTaxaDensity");
                        double un = (Double) c.get("logDensity") + taxa, or = (Double) c.get("logDensityOriented") + taxa;
                        rows.add(new Row(b == d ? BD_ROOT_JOINT_BDMM_EQ : of(BD_ROOT_JOINT_BDMM, close), (String) c.get("tree"),
                                tree.getLeafNodeCount(), un, or, bdmmValue));
                        SABirthDeathModel sa = new SABirthDeathModel();
                        sa.initByName("tree", tree, "birthRate", pos(b),
                                "deathRate", new RealScalarParam<>(d, NonNegativeReal.INSTANCE),
                                "samplingRate", new RealScalarParam<>(0.0, NonNegativeReal.INSTANCE),
                                "removalProbability", new RealScalarParam<>(0.0, UnitInterval.INSTANCE),
                                "rho", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                                "conditionOnSampling", true, "conditionOnRhoSampling", false,
                                "conditionOnRoot", true);
                        rows.add(new Row(b == d ? BD_ROOT_JOINT_SA_EQ : of(BD_ROOT_JOINT_SA, nearSA(b, d)), (String) c.get("tree"),
                                tree.getLeafNodeCount(), un, or, sa.calculateLogP()));
                        if (HAS_TAXA_MODEL) {
                            Row r = new Row(of(BD_TAXA_ROOT, close), (String) c.get("tree"), tree.getLeafNodeCount(), taxa,
                                    taxa, taxaLaw(tree, b, d, 0.0, rho, true, null));
                            rows.add(r);
                            if (KNOWN.containsKey(r.family)) known.put(r, -(r.n + 2) * saB(b, d, rho, num(a, "rootAge")));
                        }
                    }
                    if (b == d) {
                        if (!root && !(HAS_FOSSIL_AGES && CRITICAL))
                            skipped.merge("BirthDeath(…, taxa) with deathRate = birthRate (BirthDeathGernhard08Model "
                                    + "has birthDiffRate > 0" + (HAS_FOSSIL_AGES ? ", SABirthDeathModel with "
                                    + "conditionOnFossilAges gives an infinite value" : "")
                                    + ", and BDMM-Prime is given a root age or an origin)", 1, Integer::sum);
                    } else if (b < d) {
                        if (!HAS_FOSSIL_AGES && !root)
                            skipped.merge("BirthDeath(…, taxa) with deathRate > birthRate (BirthDeathGernhard08Model "
                                    + "has birthDiffRate > 0, and BDMM-Prime is given a root age or an origin)", 1, Integer::sum);
                    } else {
                        family = (root ? "BirthDeath(…, rootAge)" : "BirthDeath(…, taxa)") + close
                                + " vs BirthDeathGernhard08Model" + (root ? "(conditionalOnRoot)" : "");
                        BirthDeathGernhard08Model m = new BirthDeathGernhard08Model();
                        m.initByName("tree", tree, "birthDiffRate", pos(b - d),
                                "relativeDeathRate", new RealScalarParam<>(d / b, NonNegativeReal.INSTANCE),
                                "sampleProbability", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                                "conditionalOnRoot", root);
                        v = m.calculateLogP();
                        // the same with type="labeled", BEAST's constant for labelled trees
                        BirthDeathGernhard08Model l = new BirthDeathGernhard08Model();
                        l.initByName("tree", tree, "birthDiffRate", pos(b - d),
                                "relativeDeathRate", new RealScalarParam<>(d / b, NonNegativeReal.INSTANCE),
                                "sampleProbability", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                                "conditionalOnRoot", root, "type", "labeled");
                        rows.add(new Row(family + ", type=labeled", (String) c.get("tree"),
                                tree.getLeafNodeCount(), (Double) c.get("logDensity"),
                                (Double) c.get("logDensityOriented"), l.calculateLogP()));
                    }
                } else if (dist.equals("BirthDeathGivenOrigin")) {
                    // the birth-death density of the tree and its number of tips jointly, given the
                    // origin and survival: the reference is the prior given the origin and the
                    // number of taxa plus the law of that number
                    double b = num(a, "birthRate"), d = num(a, "deathRate");
                    double rho = num(a, "samplingProbability"), t0 = num(a, "origin");
                    int n = tree.getLeafNodeCount();
                    checkCount(c, b, d, rho, t0, false, n, errors);
                    double taxa = (Double) c.get("logTaxaDensity");
                    double un = (Double) c.get("logDensity") + taxa, or = (Double) c.get("logDensityOriented") + taxa;
                    rows.add(new Row(b == d ? BD_JOINT_BDMM_EQ : of(BD_JOINT_BDMM, near(b, d) ? NEAR : ""), (String) c.get("tree"), n, un, or,
                            bdmm(tree, b, d, rho, b != d, t0)));
                    SABirthDeathModel m = new SABirthDeathModel();
                    m.initByName("tree", tree, "birthRate", pos(b),
                            "deathRate", new RealScalarParam<>(d, NonNegativeReal.INSTANCE),
                            "samplingRate", new RealScalarParam<>(0.0, NonNegativeReal.INSTANCE),
                            "removalProbability", new RealScalarParam<>(0.0, UnitInterval.INSTANCE),
                            "rho", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                            "conditionOnSampling", true, "conditionOnRhoSampling", false,
                            "conditionOnRoot", false, "origin", pos(t0));
                    rows.add(new Row(b == d ? BD_JOINT_SA_EQ : of(BD_JOINT_SA, nearSA(b, d)), (String) c.get("tree"), n, un, or, m.calculateLogP()));
                    if (HAS_TAXA_MODEL) {
                        Row r = new Row(of(BD_TAXA_ORIGIN, near(b, d) ? NEAR : ""), (String) c.get("tree"), n, taxa, taxa,
                                taxaLaw(tree, b, d, 0.0, rho, false, t0));
                        rows.add(r);
                        if (KNOWN.containsKey(r.family)) known.put(r, -(n + 1) * saB(b, d, rho, t0));
                    }
                } else if ((dist.equals("FossilizedBirthDeath") || dist.equals("FossilizedBirthDeathGivenOrigin"))
                        && (a.containsKey("origin") || a.containsKey("rootAge"))) {
                    // SABirthDeathModel is a density of the tree and the sampling ages jointly, given
                    // survival; the reference is the law of the tree given the ages. BEAST's value
                    // is compared as it is
                    boolean root = a.containsKey("rootAge");
                    double lam = num(a, "speciationRate"), mu = num(a, "extinctionRate");
                    double psi = num(a, "serialSamplingRate"), rho = num(a, "samplingProbability");
                    double t0 = root ? num(a, "rootAge") : num(a, "origin");
                    int n = tree.getLeafNodeCount();
                    double two = constantTaxa(c, lam, mu, psi, rho, t0, root, n);
                    if (!(Math.abs(two - (Double) c.get("logTaxaDensity")) < TOL))
                        errors.add("the law of the taxa by epoch on " + c.get("tree") + ": " + two
                                + " with the same rates in two epochs, " + c.get("logTaxaDensity") + " in the reference");
                    for (boolean atPresent : new boolean[]{false, true}) {
                        SABirthDeathModel m = new SABirthDeathModel();
                        List<Object> in = new ArrayList<>(List.of("tree", tree, "birthRate", pos(lam),
                                "deathRate", new RealScalarParam<>(mu, NonNegativeReal.INSTANCE),
                                "samplingRate", new RealScalarParam<>(psi, NonNegativeReal.INSTANCE),
                                "removalProbability", new RealScalarParam<>(0.0, UnitInterval.INSTANCE),
                                "rho", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                                "conditionOnSampling", !atPresent, "conditionOnRhoSampling", atPresent,
                                "conditionOnRoot", root));
                        if (!root) in.addAll(List.of("origin", pos(t0)));
                        m.initByName(in.toArray());
                        String vs = (root ? "rootAge" : "origin") + " vs SABirthDeathModel("
                                + (root ? "conditionOnRoot, " : "")
                                + (atPresent ? "conditionOnRhoSampling" : "conditionOnSampling") + ")";
                        double value = m.calculateLogP();
                        rows.add(new Row("FossilizedBirthDeath given the taxa and ages, " + vs,
                                (String) c.get("tree"), n, (Double) c.get("logDensity"),
                                (Double) c.get("logDensityOriented"), value));
                        // the same value against the density of the tree and the taxa jointly, given a
                        // sample: the event SABirthDeathModel conditions on with conditionOnSampling
                        if (!atPresent) {
                            double taxa = (Double) c.get("logTaxaDensity");
                            rows.add(new Row(FOSSIL_JOINT + vs, (String) c.get("tree"), n,
                                    (Double) c.get("logDensity") + taxa,
                                    (Double) c.get("logDensityOriented") + taxa, value));
                        }
                    }
                    if (HAS_FOSSIL_AGES)
                        rows.add(new Row(FOSSIL_AGES + (root ? "rootAge" : "origin") + FOSSIL_AGES_VS
                                + (root ? ", conditionOnRoot)" : ", origin)"), (String) c.get("tree"), n,
                                (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"),
                                fossilAges(tree, lam, mu, psi, rho, root, root ? null : t0)));
                    if (HAS_TAXA_MODEL) {
                        double taxa = (Double) c.get("logTaxaDensity");
                        rows.add(new Row(FOSSIL_TAXA + (root ? "rootAge" : "origin") + TAXA_VS
                                + (root ? "conditionOnRoot)" : "origin)"), (String) c.get("tree"), n, taxa, taxa,
                                taxaLaw(tree, lam, mu, psi, rho, root, root ? null : t0)));
                    }
                } else if (dist.equals("FossilizedBirthDeathEpochsGivenOrigin")
                        || dist.equals("FossilizedBirthDeathEpochsGivenRootAge")) {
                    boolean root = a.containsKey("rootAge");
                    double[] lam = doubles(a.get("speciationRates")), mu = doubles(a.get("extinctionRates"));
                    double[] psi = doubles(a.get("serialSamplingRates")), ct = doubles(a.get("changeTimes"));
                    double rho = num(a, "samplingProbability"), age = num(a, root ? "rootAge" : "origin");
                    String name = (String) c.get("tree");
                    int n = tree.getLeafNodeCount();
                    double un = (Double) c.get("logDensity"), or = (Double) c.get("logDensityOriented");
                    // the log of the density of the taxa jointly with no condition on a sample (given
                    // the origin), and given a sample, on each side of the root given the root age
                    double free = (Double) c.get("logNormaliser") + (n - 1) * Math.log(2) - logFactorial(n);
                    double taxa = free + sampled(lam, mu, psi, ct, rho, age, root);
                    Double origin = root ? null : age;
                    boolean above = ct[ct.length - 1] > age;
                    // what each engine is off by at a sampled ancestor at a change time
                    boolean ancestor = false;
                    double bdmmAncestor = 0, bdskyAncestor = 0;
                    for (Node leaf : tree.getExternalNodes())
                        for (int j = 0; j < ct.length; j++)
                            if (leaf.isDirectAncestor() && Math.abs(leaf.getHeight() - ct[j]) < 1e-10) {
                                ancestor = true;
                                bdmmAncestor -= Math.log(lineage(lam, mu, psi, ct, rho, ct[j])[1]
                                        / lineage(lam, mu, psi, ct, rho, j == 0 ? 0 : ct[j - 1])[1]);
                                bdskyAncestor -= Math.log(lineage(lam, mu, psi, ct, rho, ct[j])[0]);
                            }
                    // and BDSKY at a change time above the origin: from the start of the epoch of the
                    // origin to the last change time
                    double start = 0;
                    for (double t : ct) if (t <= age) start = t;
                    double bdskyAbove = !above ? 0 : Math.log(lineage(lam, mu, psi, ct, rho, ct[ct.length - 1])[1]
                            / lineage(lam, mu, psi, ct, rho, start)[1]);
                    if (ancestor && above)
                        throw new IllegalStateException("no family for a case with a sampled ancestor at a change time "
                                + "and a change time above the origin");
                    for (boolean bdsky : new boolean[]{false, true})
                        for (boolean sample : root ? new boolean[]{true} : new boolean[]{true, false}) {
                            double value = bdsky ? bdsky(tree, lam, mu, psi, ct, rho, origin, sample)
                                    : bdmm(tree, lam, mu, psi, ct, rho, origin, sample, true);
                            if (sample) rows.add(new Row(epochs(FOSSIL_AGES, root, bdsky, true, ""), name, n, un, or, value));
                            double joint = sample ? taxa : free;
                            Row row = new Row(epochs(FOSSIL_JOINT, root, bdsky, sample, ancestor ? ANCESTOR
                                    : above && bdsky ? above(root) : ""), name, n, un + joint, or + joint, value);
                            rows.add(row);
                            if (KNOWN.containsKey(row.family))
                                known.put(row, bdsky ? logFactorial(n) + bdskyAncestor + bdskyAbove : bdmmAncestor);
                        }
                    for (boolean tight : new boolean[]{false, true})
                        rows.add(new Row(epochs(FOSSIL_JOINT, root, false, true, n > 10 ? LARGE : "")
                                + (tight ? NUMERICAL_TIGHT : NUMERICAL), name, n, un + taxa, or + taxa,
                                bdmm(tree, lam, mu, psi, ct, rho, origin, true, false, tight ? TIGHT : null)));
                } else if (dist.equals("BirthDeathEpochsGivenOrigin") || dist.equals("BirthDeathEpochsGivenRootAge")) {
                    boolean root = a.containsKey("rootAge"), equal = false;
                    double[] lam = doubles(a.get("speciationRates")), mu = doubles(a.get("extinctionRates"));
                    double[] psi = new double[lam.length], ct = doubles(a.get("changeTimes"));
                    double rho = num(a, "samplingProbability"), age = num(a, root ? "rootAge" : "origin");
                    for (int j = 0; j < lam.length; j++) equal |= lam[j] == mu[j];
                    String name = (String) c.get("tree");
                    int n = tree.getLeafNodeCount();
                    double un = (Double) c.get("logDensity"), or = (Double) c.get("logDensityOriented");
                    double count = count(lam, mu, ct, rho, age, root, n);
                    Double origin = root ? null : age;
                    boolean above = ct[ct.length - 1] > age;
                    double start = 0;
                    for (double t : ct) if (t <= age) start = t;
                    double bdskyAbove = !above ? 0 : Math.log(lineage(lam, mu, psi, ct, rho, ct[ct.length - 1])[1]
                            / lineage(lam, mu, psi, ct, rho, start)[1]);
                    // what BDSKY is off by at a branching at a change time, in its own arithmetic: times from
                    // the start of the process, and the lineages counted at the height of that time
                    boolean branching = false;
                    double bdskyBranching = 0;
                    for (Node node : tree.getInternalNodes())
                        for (int j = 0; j < ct.length; j++)
                            if (!node.isRoot() && Math.abs(node.getHeight() - ct[j]) < 1e-10
                                    && age - node.getHeight() <= age - ct[j] && !(node.getHeight() > age - (age - ct[j]))) {
                                branching = true;
                                bdskyBranching -= Math.log(lineage(lam, mu, psi, ct, rho, ct[j])[1]
                                        / lineage(lam, mu, psi, ct, rho, j == 0 ? 0 : ct[j - 1])[1]);
                            }
                    if (branching && above)
                        throw new IllegalStateException("no family for a case with a branching at a change time and a "
                                + "change time above the origin");
                    for (boolean bdsky : new boolean[]{false, true}) {
                        String cases = equal ? EQUAL : !bdsky ? "" : above ? above(root) : branching ? BRANCHING : "";
                        family = bdEpochs(false, root, bdsky, cases);
                        double value;
                        try {
                            value = bdsky ? bdskyContemporaneous(tree, lam, mu, ct, rho, origin)
                                    : bdmm(tree, lam, mu, psi, ct, rho, origin, true, true);
                        } catch (IllegalStateException e) {
                            // the refusal recorded for these cases is no value; any other exception is an error
                            if (bdsky || !equal || !BDMM_REFUSAL.matcher(String.valueOf(e.getMessage())).matches()) throw e;
                            System.out.printf("REFUSED %s on %s: %s%n", family, name, e.getMessage().replaceAll("\\s+", " "));
                            value = Double.NaN;
                        }
                        double off = bdsky ? ORIENTED_LABELS.of.applyAsDouble(n) + bdskyAbove + bdskyBranching : 0;
                        Row law = new Row(family, name, n, un, or, value);
                        rows.add(law);
                        known.put(law, count + off);
                        Row joint = new Row(bdEpochs(true, root, bdsky, cases), name, n, un + count, or + count, value);
                        rows.add(joint);
                        known.put(joint, off);
                    }
                    family = bdEpochs(true, root, false, "") + NUMERICAL;
                    rows.add(new Row(family, name, n, un + count, or + count,
                            bdmm(tree, lam, mu, psi, ct, rho, origin, true, false)));
                    family = null;
                } else if (dist.equals("BirthDeathEpochs")) {
                    skipped.merge("the birth-death prior with rates by epoch, the origin integrated out (BDMM-Prime and "
                            + "BDSKY are given a root age or an origin, and BirthDeathGernhard08Model has one birth rate "
                            + "and one death rate)", 1, Integer::sum);
                } else if (HAS_FOSSIL_AGES && dist.equals("FossilizedBirthDeath")
                        && a.containsKey("speciationRate")) {
                    // the origin integrated out
                    rows.add(new Row(FOSSIL_AGES + "taxa" + FOSSIL_AGES_VS + ")", (String) c.get("tree"),
                            tree.getLeafNodeCount(), (Double) c.get("logDensity"),
                            (Double) c.get("logDensityOriented"),
                            fossilAges(tree, num(a, "speciationRate"), num(a, "extinctionRate"),
                                    num(a, "serialSamplingRate"), num(a, "samplingProbability"), false, null)));
                } else if (HAS_TAXA_MODEL && dist.equals("FossilizedBirthDeathGivenTaxa")) {
                    double lam = num(a, "speciationRate"), mu = num(a, "extinctionRate");
                    double psi = num(a, "serialSamplingRate"), rho = num(a, "samplingProbability");
                    rows.add(new Row(FOSSIL_COUNT, (String) c.get("tree"), tree.getLeafNodeCount(),
                            (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"),
                            fossilAges(tree, lam, mu, psi, rho, false, null)
                                    + taxaLaw(tree, lam, mu, psi, rho, false, null)));
                } else if (dist.equals("MultispeciesCoalescent")) {
                    boolean dated = tree.getExternalNodes().stream().anyMatch(x -> x.getHeight() > 1e-9);
                    family = dated ? MSC_DATED : MSC;
                    try {
                        // with every taxon at the present the tips are put at age 0 exactly, where the
                        // sums of branch lengths leave them within rounding of it: the class refuses any
                        // other age
                        v = multispecies(dated ? tree : new TreeParser(newick, true), (String) a.get("speciesTree"),
                                doubles(a.get("populationSizes")), (String) a.get("taxa"));
                    } catch (RuntimeException e) {
                        // the refusal recorded for dated taxa is no value; any other exception is an error
                        if (!dated || e.getMessage() == null || !MSC_REFUSAL.matcher(e.getMessage()).matches()) throw e;
                        System.out.printf("REFUSED %s on %s: %s%n", family, c.get("tree"), e);
                        v = Double.NaN;
                    }
                } else {
                    skipped.merge(unnamed(dist, a.keySet()), 1, Integer::sum);
                }
            } catch (Throwable e) {
                System.out.printf("ERROR %s on %s: %s%n", family, c.get("tree"), e);
                errors.add((family != null ? family : c.get("distribution")) + " on " + c.get("tree") + ": " + e);
                continue;
            }
            if (v != null) {
                rows.add(new Row(family, (String) c.get("tree"), tree.getLeafNodeCount(),
                        (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"), v));
            }
        }

        Map<String, List<Row>> families = new LinkedHashMap<>();
        for (Row r : rows) families.computeIfAbsent(r.family, k -> new ArrayList<>()).add(r);
        boolean moved = false;
        List<String> report = new ArrayList<>();
        for (var e : families.entrySet()) {
            System.out.println("\n" + e.getKey());
            System.out.printf("  %-9s %3s %22s %22s %22s %14s %14s%n", "tree", "n", "BEAST", "reference",
                    "oriented", "BEAST-ref.", "BEAST-orient.");
            double worstO = 0, worstU = 0, tol = TOLERANCES.getOrDefault(e.getKey(), TOL);
            Map<Integer, double[]> byN = new LinkedHashMap<>();   // n -> min, max of BEAST - reference
            for (Row r : e.getValue()) {
                double dO = r.beast - r.oriented, dU = r.beast - r.unoriented;
                worstO = Math.max(worstO, Math.abs(dO));
                worstU = Math.max(worstU, Math.abs(dU));
                double[] mm = byN.computeIfAbsent(r.n, k -> new double[]{dU, dU});
                mm[0] = Math.min(mm[0], dU);
                mm[1] = Math.max(mm[1], dU);
                System.out.printf("  %-9s %3d %22.15f %22.15f %22.15f %14.3e %14.3e%n", r.tree, r.n, r.beast,
                        r.unoriented, r.oriented, dU, dO);
            }
            // where the difference is recorded as an amount of each case, it is not a constant, however
            // few the cases of the family
            boolean constant = !KNOWN.containsKey(e.getKey()) && !LOSES_DIGITS.containsKey(e.getKey())
                    && !SOLVER_ERRORS.containsKey(e.getKey())
                    && byN.values().stream().allMatch(mm -> mm[1] - mm[0] < tol);
            // a value that is not finite is no value; a family with a value on some cases only is in
            // no recorded state
            long none = e.getValue().stream().filter(r -> !Double.isFinite(r.beast)).count();
            String state = none == e.getValue().size() ? NO_VALUE
                    : worstU < tol ? REFERENCE : worstO < tol ? ORIENTED : constant ? CONSTANT : DIFFERS;
            if (none > 0 && none < e.getValue().size()) {
                moved = true;
                System.out.println("  !! no value for " + none + " of " + e.getValue().size() + " cases");
            }
            System.out.println("  => " + state);
            report.add("{\"family\": " + quote(e.getKey()) + ", \"qualifier\": " + quote(qualifier(e.getKey()))
                    + ", \"tolerance\": " + tol + ", \"state\": "
                    + quote(state.equals(REFERENCE) ? "reference" : state.equals(ORIENTED) ? "oriented"
                            : state.equals(CONSTANT) ? "constant" : state.equals(NO_VALUE) ? "novalue" : "differs")
                    + ", \"constant\": " + quote(state.equals(CONSTANT) && CONSTANTS.containsKey(e.getKey()) ? CONSTANTS.get(e.getKey()).formula : "")
                    + ", \"detail\": \"\""
                    + ", \"cases\": " + e.getValue().size()
                    + ", \"note\": " + quote(NOTES.getOrDefault(e.getKey(), "")) + "}");
            if (!state.equals(DIFFERS) && !state.equals(NO_VALUE)) {
                // the reference integrates to 1 over unoriented trees, so this is BEAST's total mass there
                StringBuilder sb = new StringBuilder("     log of the total mass of BEAST's density over unoriented trees:");
                byN.forEach((n, mm) -> sb.append(String.format("  n=%d: %.9f", n, mm[0])));
                System.out.println(sb);
            }
            if (NOTES.containsKey(e.getKey())) System.out.println("     " + NOTES.get(e.getKey()));
            // a family that differs by a known amount: the difference is that amount, case by case
            if (KNOWN.containsKey(e.getKey())) {
                double worst = 0;
                boolean all = true;
                for (Row r : e.getValue()) {
                    Double z = known.get(r);
                    if (z == null) all = false;
                    else worst = Math.max(worst, Math.abs(r.beast - r.unoriented - z));
                }
                if (all && worst < tol)
                    System.out.printf("     BEAST - reference = %s, to %.1e%n", KNOWN.get(e.getKey()), worst);
                else {
                    moved = true;
                    System.out.println("  !! the difference is not " + KNOWN.get(e.getKey())
                            + (all ? String.format(": off by up to %.3e", worst) : ": a case has no logNormaliser"));
                }
            }
            Constant constantOf = CONSTANTS.get(e.getKey());
            if (constantOf != null) {
                StringBuilder sb = new StringBuilder("     " + constantOf.formula + ":");
                byN.keySet().forEach(n -> sb.append(String.format("  n=%d: %.9f", n, constantOf.of.applyAsDouble(n))));
                System.out.println(sb);
                if (!byN.entrySet().stream().allMatch(b -> Math.abs(b.getValue()[0] - constantOf.of.applyAsDouble(b.getKey())) < TOL)) {
                    moved = true;
                    System.out.println("  !! the constant is not " + constantOf.formula);
                }
            }
            // a family on which digits are lost: each difference is below its bound, and not all are
            // within the tolerance
            LosesDigits lost = LOSES_DIGITS.get(e.getKey());
            if (lost != null && none == 0) {
                double worst = 0, share = 0;
                for (Row r : e.getValue()) {
                    double off = Math.abs(r.beast - r.unoriented - lost.constant.of.applyAsDouble(r.n));
                    worst = Math.max(worst, off);
                    share = Math.max(share, off / bounds.get(r));
                }
                System.out.printf("     BEAST differs from the reference%s by up to %.1e, and by up to %.3f of the bound "
                        + "of the case%n", lost.constant == NONE ? "" : " + " + lost.constant.formula, worst, share);
                if (share >= 1) {
                    moved = true;
                    System.out.println("  !! a difference is above its bound");
                }
                if (worst < TOL) {
                    moved = true;
                    System.out.println("  !! every difference is within the tolerance: no digits are lost");
                }
            }
            // a family on which a numerical solution is less accurate than the tolerance: the same
            if (SOLVER_ERRORS.containsKey(e.getKey()) && none == 0) {
                double share = 0;
                for (Row r : e.getValue()) share = Math.max(share, Math.abs(r.beast - r.unoriented) / bounds.get(r));
                System.out.printf("     BEAST differs from the reference by up to %.1e, and by up to %.3f of the bound "
                        + "of the case%n", worstU, share);
                if (share >= 1) {
                    moved = true;
                    System.out.println("  !! a difference is above its bound");
                }
                if (worstU < tol) {
                    moved = true;
                    System.out.println("  !! every difference is within the tolerance");
                }
            }
            String want = EXPECTED.get(e.getKey());
            if (want == null || !want.equals(state)) {
                moved = true;
                System.out.println("  !! expected: " + (want == null ? "nothing recorded for this family" : want));
            }
        }
        System.out.println("\nReference cases with no BEAST 3 class in beast-base, PopFunc or sampled-ancestors, not compared:");
        skipped.forEach((k, n) -> System.out.println("  " + k + ": " + n + " cases"));
        if (jsonPath != null) {
            List<String> skips = new ArrayList<>();
            skipped.forEach((k, n) -> skips.add("{\"what\": " + quote(k) + ", \"cases\": " + n + "}"));
            // --fossil-laws: the configuration with sampled-ancestors built from its pull request, at
            // the commit pinned in pom.xml; without it, the configuration of the released packages
            boolean pr = options.contains("--fossil-laws");
            Files.writeString(Path.of(jsonPath), "{\"engine\": " + quote("BEAST 3")
                    + ", \"configuration\": " + quote(pr ? "sampled-ancestors#38" : "")
                    + ", \"released\": " + !pr
                    + ", \"link\": " + quote(pr ? "https://github.com/CompEvol/sampled-ancestors/pull/38" : "")
                    + ", \"tolerance\": " + TOL
                    + ", \"version\": " + quote(System.getProperty("beast.version", "") + ", PopFunc "
                            + System.getProperty("popfunc.commit", "") + ", BESP "
                            + System.getProperty("besp.commit", "") + ", BDSKY "
                            + System.getProperty("bdsky.commit", "") + ", BDMM-Prime "
                            + System.getProperty("bdmm-prime.version", "") + ", sampled-ancestors "
                            + (pr ? System.getProperty("sampled-ancestors.pr.commit", "")
                                    + " (CompEvol/sampled-ancestors#38)"
                                  : System.getProperty("sampled-ancestors.version", "")))
                    + ", \"date\": " + quote(java.time.LocalDate.now().toString())
                    + ",\n \"families\": [\n  " + String.join(",\n  ", report)
                    + "],\n \"skipped\": [\n  " + String.join(",\n  ", skips) + "]}\n");
        }
        // a comparison that is lost is a failure too: a family recorded in EXPECTED with no case
        // compared, unless it is absent for a reason given in absent(), and a case that threw
        Map<String, String> absent = absent();
        List<String> lost = new ArrayList<>();
        for (String family : EXPECTED.keySet())
            if (!families.containsKey(family)) {
                if (absent.containsKey(family))
                    System.out.println("\nNot compared, " + absent.get(family) + ": " + family);
                else lost.add(family);
            }
        if (!lost.isEmpty()) {
            System.out.println("\nRecorded in EXPECTED, with no case compared:");
            lost.forEach(f -> System.out.println("  !! " + f));
        }
        if (!errors.isEmpty()) {
            System.out.println("\nCases that threw an exception, not compared:");
            errors.forEach(x -> System.out.println("  !! " + x));
        }
        if (moved) System.out.println("\nA family is not in its recorded state.");
        if (strict && (moved || !lost.isEmpty() || !errors.isEmpty())) System.exit(1);
    }

    /** BDMM-Prime's density of a tree of one type with every tip at the present, given its root age
     * and that both lineages at the root have sampled descendants. */
    static double bdmm(Tree tree, double b, double d, double rho, boolean analytical) {
        return bdmm(tree, b, d, rho, analytical, null);
    }

    /** The same given the origin, when one is given: BDMM-Prime then conditions on survival, its
     * default. */
    static double bdmm(Tree tree, double b, double d, double rho, boolean analytical, Double origin) {
        double age = origin != null ? origin : tree.getRoot().getHeight();
        CanonicalParameterization p = new CanonicalParameterization();
        p.initByName("processLength", new RealScalarParam<>(age, NonNegativeReal.INSTANCE),
                "birthRate", new SkylineVectorParameter(null, rates(b, NonNegativeReal.INSTANCE)),
                "deathRate", new SkylineVectorParameter(null, rates(d, NonNegativeReal.INSTANCE)),
                "samplingRate", new SkylineVectorParameter(null, rates(0.0, NonNegativeReal.INSTANCE)),
                "removalProb", new SkylineVectorParameter(null, rates(1.0, UnitInterval.INSTANCE)),
                "rhoSampling", new TimedParameter(rates(age, NonNegativeReal.INSTANCE), rates(rho, UnitInterval.INSTANCE)));
        BirthDeathMigrationDistribution m = new BirthDeathMigrationDistribution();
        m.initByName("parameterization", p, "conditionOnRoot", origin == null, "tree", tree, "typeLabel", "type",
                "useAnalyticalSingleTypeSolution", analytical);
        return m.calculateLogP();
    }

    /** A family of the cases with rates by epoch: the reference side, {@link #FOSSIL_AGES} or
     * {@link #FOSSIL_JOINT}, the cases it is restricted to, and the engine, given a sample or with no
     * such condition. */
    static String epochs(String reference, boolean root, boolean bdsky, boolean sample, String cases) {
        return reference + (root ? "rootAge" : "origin") + (sample ? "" : ", not given a sample") + ", rates by epoch"
                + cases + " vs "
                + (bdsky ? "BDSKY BirthDeathSkylineModel(" : "BDMM-Prime BirthDeathMigrationDistribution(")
                + (root ? "conditionOnRoot" : "origin") + (sample ? "" : ", conditionOnSurvival=false") + ")";
    }

    /** A family of the birth-death cases with rates by epoch, the taxa all at the present: the prior, or
     * the prior times the law of the number of taxa, the cases it is restricted to, and the engine. */
    static String bdEpochs(boolean joint, boolean root, boolean bdsky, String cases) {
        return (root ? "BirthDeath(…, rootAge)" : "BirthDeath given the origin")
                + (joint ? " times the law of the number of taxa" : "") + ", rates by epoch" + cases + " vs "
                + (bdsky ? "BDSKY BirthDeathSkylineModel(" : "BDMM-Prime BirthDeathMigrationDistribution(")
                + (root ? "conditionOnRoot" : "origin") + "), samplingRate = 0";
    }

    static String above(boolean root) {
        return ", a change time above the " + (root ? "root age" : "origin");
    }

    /** BDMM-Prime's density of a sampled-ancestor tree, sampling without removal, with rates constant
     * within epochs: the rates from the present backwards and the change times as ages, increasing, as
     * in the reference (timesAreAges). Given the origin, or given the root age when it is null. */
    static double bdmm(Tree tree, double[] lam, double[] mu, double[] psi, double[] changeTimes, double rho,
                       Double origin, boolean sample, boolean analytical) {
        return bdmm(tree, lam, mu, psi, changeTimes, rho, origin, sample, analytical, null);
    }

    /** The same with the input relTolerance, or its default when it is null. */
    static double bdmm(Tree tree, double[] lam, double[] mu, double[] psi, double[] changeTimes, double rho,
                       Double origin, boolean sample, boolean analytical, Double relTolerance) {
        RealScalarParam<NonNegativeReal> age =
                new RealScalarParam<>(origin != null ? origin : tree.getRoot().getHeight(), NonNegativeReal.INSTANCE);
        CanonicalParameterization p = new CanonicalParameterization();
        p.initByName("processLength", age, "birthRate", skyline(lam, changeTimes, age),
                "deathRate", skyline(mu, changeTimes, age), "samplingRate", skyline(psi, changeTimes, age),
                "removalProb", new SkylineVectorParameter(null, rates(0.0, UnitInterval.INSTANCE)),
                "rhoSampling", new TimedParameter(rates(0.0, NonNegativeReal.INSTANCE),
                        rates(rho, UnitInterval.INSTANCE), age));
        BirthDeathMigrationDistribution m = new BirthDeathMigrationDistribution();
        if (relTolerance != null) m.setInputValue("relTolerance", relTolerance);
        m.initByName("parameterization", p, "conditionOnRoot", origin == null, "conditionOnSurvival", sample,
                "tree", tree, "typeLabel", "type", "useAnalyticalSingleTypeSolution", analytical);
        return m.calculateLogP();
    }

    static SkylineVectorParameter skyline(double[] x, double[] changeTimes, RealScalarParam<NonNegativeReal> age) {
        return new SkylineVectorParameter(new RealVectorParam<>(changeTimes, NonNegativeReal.INSTANCE),
                new RealVectorParam<>(x, NonNegativeReal.INSTANCE), 1, age);
    }

    /** BDSKY's density of the same. Its rates are in the order of time, the oldest epoch first; its
     * change times are given as ages with reverseTimeArrays, the present, 0, among them. */
    static double bdsky(Tree tree, double[] lam, double[] mu, double[] psi, double[] changeTimes, double rho,
                        Double origin, boolean sample) {
        StringBuilder ages = new StringBuilder("0.0");
        for (double t : changeTimes) ages.append(" ").append(t);
        bdsky.evolution.speciation.BirthDeathSkylineModel m = new bdsky.evolution.speciation.BirthDeathSkylineModel();
        List<Object> in = new ArrayList<>(List.of("tree", tree, "birthRate", oldestFirst(lam),
                "deathRate", oldestFirst(mu), "samplingRate", oldestFirst(psi), "removalProbability", "0.0",
                "rho", Double.toString(rho), "birthRateChangeTimes", ages.toString(),
                "deathRateChangeTimes", ages.toString(), "samplingRateChangeTimes", ages.toString(),
                "reverseTimeArrays", "true true true false false", "conditionOnRoot", origin == null,
                "conditionOnSurvival", sample));
        if (origin != null) in.addAll(List.of("origin", Double.toString(origin)));
        m.initByName(in.toArray());
        return m.calculateLogP();
    }

    /** BDSKY's density of a tree with every tip at the present and no sampling through time: a single
     * sampling rate, 0, and no removalProbability, with which it has no sampled ancestors. */
    static double bdskyContemporaneous(Tree tree, double[] lam, double[] mu, double[] changeTimes, double rho,
                                       Double origin) {
        StringBuilder ages = new StringBuilder("0.0");
        for (double t : changeTimes) ages.append(" ").append(t);
        bdsky.evolution.speciation.BirthDeathSkylineModel m = new bdsky.evolution.speciation.BirthDeathSkylineModel();
        List<Object> in = new ArrayList<>(List.of("tree", tree, "birthRate", oldestFirst(lam),
                "deathRate", oldestFirst(mu), "samplingRate", "0.0", "rho", Double.toString(rho),
                "birthRateChangeTimes", ages.toString(), "deathRateChangeTimes", ages.toString(),
                "reverseTimeArrays", "true true false false false", "conditionOnRoot", origin == null,
                "conditionOnSurvival", true));
        if (origin != null) in.addAll(List.of("origin", Double.toString(origin)));
        m.initByName(in.toArray());
        return m.calculateLogP();
    }

    static String oldestFirst(double[] x) {
        StringBuilder b = new StringBuilder();
        for (int i = x.length - 1; i >= 0; i--) b.append(x[i]).append(i > 0 ? " " : "");
        return b.toString();
    }

    /** What the condition on a sample adds to the log-density of a tree with rates by epoch:
     * {@code -log (1 - p₀(T))} given the origin {@code T}, and given the root age {@code R}, a sample on
     * each side, {@code 2 log (g(R) / (1 - p₀(R)))}, the {@code g(R)} of the two lineages at the root, which
     * the reference given the root age has in neither its factors nor its normaliser. */
    static double sampled(double[] lam, double[] mu, double[] psi, double[] changeTimes, double rho, double age,
                          boolean root) {
        double[] v = lineage(lam, mu, psi, changeTimes, rho, age);
        return root ? 2 * Math.log(v[1] / (1 - v[0])) : -Math.log(1 - v[0]);
    }

    /** {@code p₀}, {@code g} and {@code u}, the integral of {@code lambda g} from the present, at an age,
     * with rates by epoch, as in {@code PhyloLean/Exec/EpochBD.lean}, which divides by nothing that
     * vanishes at a sampling rate of 0 or at equal birth and death rates: in each epoch the closed
     * forms of constant rates, started from the values {@code 1 - p₀}, {@code 4 g} and {@code u} at the
     * start of the epoch, {@code g(0) = 1/4}. The reference file has none of them at the cases with rates
     * by epoch; at those with constant rates it has the law of the taxa, which {@link #constantTaxa} and
     * {@link #checkCount} are held to. */
    static double[] lineage(double[] lam, double[] mu, double[] psi, double[] changeTimes, double rho, double age) {
        double start = 0, some = rho, w = 1, u = 0;
        for (int j = 0; ; j++) {
            boolean last = j == changeTimes.length || age < changeTimes[j];
            double s = (last ? age : changeTimes[j]) - start, l = lam[j], x = l - mu[j] - psi[j];
            double c1 = Math.sqrt(x * x + 4 * l * psi[j]), e = Math.exp(-c1 * s);
            double area = c1 > 0 ? -Math.expm1(-c1 * s) / (2 * c1) : s / 2;
            double beta = e + (c1 - x + 2 * l * some) * area;
            u += w * l * area / (2 * beta);
            w *= e / (beta * beta);
            some = (some * e + (2 * psi[j] + some * (c1 + x)) * area) / beta;
            if (last) return new double[]{1 - some, w / 4, u};
            start = changeTimes[j];
        }
    }

    /** The log of the probability of {@code n} sampled tips at the present, with rates by epoch and no
     * sampling through time: given the origin and a sample, or given the root age and a sample on each
     * side of the root. */
    static double count(double[] lam, double[] mu, double[] changeTimes, double rho, double age, boolean root, int n) {
        double[] v = lineage(lam, mu, new double[lam.length], changeTimes, rho, age);
        double tips = n * Math.log(4 * rho);
        return root ? Math.log(n - 1) + tips + 2 * Math.log(v[1] / (1 - v[0])) + (n - 2) * Math.log(v[2])
                : tips + Math.log(v[1] / (1 - v[0])) + (n - 1) * Math.log(v[2]);
    }

    /** Holds {@link #count}, with the same rates in two epochs, to the logTaxaDensity of a birth-death
     * case with constant rates. */
    static void checkCount(Map<String, Object> c, double b, double d, double rho, double age, boolean root, int n,
                           List<String> errors) {
        double two = count(new double[]{b, b}, new double[]{d, d}, new double[]{age / 3}, rho, age, root, n);
        if (!(Math.abs(two - (Double) c.get("logTaxaDensity")) < TOL))
            errors.add("the law of the number of taxa by epoch on " + c.get("tree") + ": " + two
                    + " with the same rates in two epochs, " + c.get("logTaxaDensity") + " in the reference");
    }

    /** The log of the law of the taxa of a case with constant rates, computed as it is for rates by
     * epoch, with the same rates in two epochs: {@link #sampled} is right there when this is the
     * logTaxaDensity of the case. */
    static double constantTaxa(Map<String, Object> c, double lam, double mu, double psi, double rho, double age,
                               boolean root, int n) {
        return (Double) c.get("logNormaliser") + (n - 1) * Math.log(2) - logFactorial(n)
                + sampled(new double[]{lam, lam}, new double[]{mu, mu}, new double[]{psi, psi},
                        new double[]{age / 3}, rho, age, root);
    }

    static <D extends Real> RealVectorParam<D> rates(double x, D domain) {
        return new RealVectorParam<>(new double[] {x}, domain);
    }

    /** The density of a gene tree in a species tree by GeneTreeForSpeciesTreeDistribution, with a
     * constant population size on each branch. The sizes are in the order of the clades of the species
     * tree, by size and then by the sum of 2^rank over their species, the species ranked by name;
     * BEAST reads them by the number of the node. {@code taxa} is the species of each gene tip, as
     * {@code tip=species,…}; a species with no gene tip has no taxon set, which cannot be empty. */
    static double multispecies(Tree geneTree, String speciesNewick, double[] sizes, String taxa) {
        Tree species = new TreeParser(speciesNewick, false);
        List<String> names = species.getExternalNodes().stream().map(Node::getID).sorted().toList();
        Map<Node, java.math.BigInteger> clade = new LinkedHashMap<>();
        for (Node node : species.getNodesAsArray()) {
            java.math.BigInteger set = java.math.BigInteger.ZERO;
            for (Node leaf : node.getAllLeafNodes()) set = set.setBit(names.indexOf(leaf.getID()));
            if (node.isLeaf()) set = set.setBit(names.indexOf(node.getID()));
            clade.put(node, set);
        }
        List<Node> order = new ArrayList<>(clade.keySet());
        order.sort(java.util.Comparator.<Node>comparingInt(x -> clade.get(x).bitCount()).thenComparing(clade::get));
        if (order.size() != sizes.length)
            throw new IllegalStateException(sizes.length + " sizes for " + order.size() + " branches");
        double[] byNumber = new double[sizes.length];
        for (int i = 0; i < sizes.length; i++) byNumber[order.get(i).getNr()] = sizes[i];
        Map<String, List<Taxon>> tipsOf = new LinkedHashMap<>();
        for (String x : taxa.split(",")) {
            String[] tip = x.split("=");
            tipsOf.computeIfAbsent(tip[1], k -> new ArrayList<>()).add(new Taxon(tip[0]));
        }
        List<Taxon> sets = new ArrayList<>();
        tipsOf.forEach((name, tips) -> sets.add(new TaxonSet(name, tips)));
        SpeciesTreePopFunction p = new SpeciesTreePopFunction();
        p.initByName("tree", species, "popFunction", "constant", "taxonset", new TaxonSet(sets),
                "bottomPopSize", new RealVectorParam<>(byNumber, PositiveReal.INSTANCE));
        GeneTreeForSpeciesTreeDistribution m = new GeneTreeForSpeciesTreeDistribution();
        m.initByName("tree", geneTree, "speciesTree", species, "speciesTreePrior", p, "ploidy", 1.0);
        return m.calculateLogP();
    }

    static double coalescent(Tree tree, beast.base.evolution.tree.coalescent.PopulationFunction p) {
        TreeIntervals intervals = new TreeIntervals();
        intervals.initByName("tree", tree);
        Coalescent c = new Coalescent();
        c.initByName("treeIntervals", intervals, "populationModel", p);
        return c.calculateLogP();
    }

    static RealScalarParam<PositiveReal> pos(double x) {
        return new RealScalarParam<>(x, PositiveReal.INSTANCE);
    }

    /** A JSON string literal. */
    static String quote(String s) {
        return "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n") + "\"";
    }

    static double num(Map<String, Object> a, String k) {
        return (Double) a.get(k);
    }

    static double[] doubles(Object o) {
        return ((List<?>) o).stream().mapToDouble(x -> (Double) x).toArray();
    }

    static int[] ints(Object o) {
        return ((List<?>) o).stream().mapToInt(x -> (int) Math.round((Double) x)).toArray();
    }

    /** The named arguments of a population function written as name(a=1, b=2). */
    static Map<String, Double> named(String f) {
        Map<String, Double> q = new LinkedHashMap<>();
        Matcher m = Pattern.compile("(\\w+)=([^,)]+)").matcher(f);
        while (m.find()) q.put(m.group(1), Double.parseDouble(m.group(2)));
        return q;
    }

    /** A JSON reader for the reference file: objects, arrays, strings and numbers. */
    static final class Json {
        final String s;
        int i = 0;

        Json(String s) {
            this.s = s;
        }

        void ws() {
            while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++;
        }

        Object value() {
            ws();
            char c = s.charAt(i);
            if (c == '{') {
                Map<String, Object> m = new LinkedHashMap<>();
                i++;
                ws();
                while (s.charAt(i) != '}') {
                    String k = (String) value();
                    ws();
                    i++;   // :
                    m.put(k, value());
                    ws();
                    if (s.charAt(i) == ',') i++;
                    ws();
                }
                i++;
                return m;
            }
            if (c == '[') {
                List<Object> l = new ArrayList<>();
                i++;
                ws();
                while (s.charAt(i) != ']') {
                    l.add(value());
                    ws();
                    if (s.charAt(i) == ',') i++;
                    ws();
                }
                i++;
                return l;
            }
            if (c == '"') {
                StringBuilder b = new StringBuilder();
                i++;
                while (s.charAt(i) != '"') {
                    if (s.charAt(i) == '\\') i++;
                    b.append(s.charAt(i++));
                }
                i++;
                return b.toString();
            }
            int j = i;
            while (i < s.length() && "+-.eE0123456789".indexOf(s.charAt(i)) >= 0) i++;
            if (j == i) throw new IllegalStateException("cannot read JSON at " + j);
            return Double.parseDouble(s.substring(j, i));
        }
    }
}
