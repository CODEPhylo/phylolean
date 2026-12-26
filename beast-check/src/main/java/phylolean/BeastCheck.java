package phylolean;

import bdmmprime.distribution.BirthDeathMigrationDistribution;
import bdmmprime.parameterization.CanonicalParameterization;
import bdmmprime.parameterization.SkylineVectorParameter;
import bdmmprime.parameterization.TimedParameter;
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
 * amount recorded, every family recorded there
 * was compared (those of {@link #absent} apart) and no case threw an exception.
 */
public final class BeastCheck {

    static final double TOL = 1e-9;

    /** The tolerance of a family whose engine integrates numerically, where it is not {@link #TOL}. */
    static final Map<String, Double> TOLERANCES = new LinkedHashMap<>();

    static final String FOSSIL_AGES = "FossilizedBirthDeath given the taxa and ages, ";
    static final String FOSSIL_AGES_VS = " vs SABirthDeathModel(conditionOnFossilAges";
    static final String FOSSIL_COUNT = "FossilizedBirthDeath given the numbers of extant and fossil taxa, the ages "
            + "random vs SABirthDeathModel(conditionOnExtantAndFossilCounts)";
    /** The families that differ from the reference by a known amount, which is not a constant: the
     * {@code logNormaliser} of each case, here the log of the probability Z that the coalescent
     * completes. The check fails under --strict when the difference of a case is another. */
    /** BirthDeath by SABirthDeathModel, which takes the birth and death rates themselves, where
     * BirthDeathGernhard08Model takes their difference, positive, and their ratio: conditioned on
     * the taxa (conditionOnFossilAges) with no sampling through time, it is the birth-death prior at
     * a death rate above the birth rate too. */
    static final String BD_RATES_TAXA = "BirthDeath(…, taxa)" + FOSSIL_AGES_VS + "), samplingRate = 0";
    static final String BD_RATES_ROOT = "BirthDeath(…, rootAge)" + FOSSIL_AGES_VS + ", conditionOnRoot), samplingRate = 0";
    /** BirthDeath with a root age by BDMM-Prime, which takes the birth and death rates themselves
     * and conditions on sampled descendants on both sides of the root, not on the number of taxa:
     * the probability of that number is taken off its value before the comparison. With its
     * analytical solution, and at deathRate = birthRate, where that solution refuses, with its
     * numerical one, which is held to the tolerance of an integration. */
    static final String BDMM = "BirthDeath(…, rootAge) vs BDMM-Prime BirthDeathMigrationDistribution(conditionOnRoot)";
    static final String BDMM_EQ = "BirthDeath(…, rootAge), deathRate = birthRate vs BDMM-Prime "
            + "BirthDeathMigrationDistribution(conditionOnRoot), numerical solution";
    static final Map<String, String> KNOWN = new LinkedHashMap<>();

    /** What each family is expected to do; the check fails under --strict when a family moves. */
    static final Map<String, String> EXPECTED = new LinkedHashMap<>();

    /** What is known about a family that does not agree with a reference. */
    static final Map<String, String> NOTES = new LinkedHashMap<>();

    /** For a family compared after a known factor is taken off the engine's value: the factor. */
    static final Map<String, String> DETAILS = new LinkedHashMap<>();

    /** For a family that differs by a constant: the constant, BEAST less the reference, as a
     * function of the number of taxa. The check fails under --strict when it is another. */
    record Constant(String formula, IntToDoubleFunction of) {}

    static final Map<String, Constant> CONSTANTS = new LinkedHashMap<>();

    static double logFactorial(int n) {
        double v = 0;
        for (int k = 2; k <= n; k++) v += Math.log(k);
        return v;
    }

    static final Constant GERNHARD = new Constant("log (n-1)! - (n-1) log 2", n -> logFactorial(n - 1) - (n - 1) * Math.log(2));
    static final Constant GERNHARD_ROOT =
            new Constant("log (n! (n-1)) - (n-1) log 2",
                    n -> logFactorial(n) + Math.log(n - 1) - (n - 1) * Math.log(2));
    static final Constant LABELLINGS = new Constant("log n!", n -> logFactorial(n));

    static final String REFERENCE = "is the reference";
    static final String ORIENTED = "is the reference over 2^(n-1): the density on oriented trees";
    static final String CONSTANT = "is the reference times a constant that depends only on the number of taxa";
    static final String DIFFERS = "DIFFERS, and not by a constant";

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
        // sampled-ancestors with conditionOnFossilAges (CompEvol/sampled-ancestors#31): the law itself,
        // normalised over labelled unoriented trees
        for (String f : List.of("taxa" + FOSSIL_AGES_VS + ")", "rootAge" + FOSSIL_AGES_VS + ", conditionOnRoot)",
                "origin" + FOSSIL_AGES_VS + ", origin)"))
            EXPECTED.put(FOSSIL_AGES + f, REFERENCE);
        EXPECTED.put(FOSSIL_COUNT, REFERENCE);
        // the same option at a sampling rate of zero is the birth-death prior, with the birth and
        // death rates given as they are: every rate but deathRate = birthRate
        for (String family : List.of(BDMM, BDMM_EQ)) {
            EXPECTED.put(family, REFERENCE);
            DETAILS.put(family, "times the probability of the number of taxa given sampled descendants on "
                    + "both sides of the root");
        }
        TOLERANCES.put(BDMM_EQ, 1e-5);
        NOTES.put(BDMM_EQ, "At deathRate = birthRate BDMM-Prime's analytical solution refuses and its numerical "
                + "solution, an integration of the differential equations, is compared: within 4e-7 of the reference.");
        EXPECTED.put(BD_RATES_TAXA, REFERENCE);
        EXPECTED.put(BD_RATES_ROOT, REFERENCE);
        // sampled-ancestors (CompEvol/sampled-ancestors)
        for (String f : List.of("origin vs SABirthDeathModel(conditionOnSampling)",
                "origin vs SABirthDeathModel(conditionOnRhoSampling)",
                "rootAge vs SABirthDeathModel(conditionOnRoot, conditionOnSampling)",
                "rootAge vs SABirthDeathModel(conditionOnRoot, conditionOnRhoSampling)")) {
            String family = "FossilizedBirthDeath given the taxa and ages, " + f;
            EXPECTED.put(family, CONSTANT);
            CONSTANTS.put(family, LABELLINGS);
            DETAILS.put(family, "times the density of the sampling ages given a sample"
                    + (f.contains("Rho") ? " at the present" : ""));
            NOTES.put(family, "BEAST = reference + log n! + the log-density of the sampling ages given "
                    + (f.contains("Rho") ? "a sample at the present" : "a sample")
                    + (f.contains("Root") ? " on each side of the root" : "")
                    + ": SABirthDeathModel is the density of the tree and the ages jointly, with 2 for each "
                    + "branching and without the n! labellings. With the taxa and their ages fixed it is "
                    + "not normalised over the trees: its mass depends on the rates.");
        }
    }


    /** Whether the sampled-ancestors on the class path has conditionOnFossilAges
     * (CompEvol/sampled-ancestors#31); without it those families are not compared. */
    static final boolean HAS_FOSSIL_AGES = new SABirthDeathModel().getInputs().containsKey("conditionOnFossilAges");

    /** Whether it has conditionOnExtantAndFossilCounts; without it that family is not compared. */
    static final boolean HAS_FOSSIL_COUNT =
            new SABirthDeathModel().getInputs().containsKey("conditionOnExtantAndFossilCounts");

    /** The families of {@link #EXPECTED} that may have no case compared, each with the reason: those
     * of an option that the sampled-ancestors on the class path does not have. Any other family with
     * no case compared fails the check under --strict. */
    static Map<String, String> absent() {
        Map<String, String> m = new LinkedHashMap<>();
        for (String family : EXPECTED.keySet()) {
            if (!HAS_FOSSIL_AGES && family.contains(FOSSIL_AGES_VS))
                m.put(family, "this sampled-ancestors has no conditionOnFossilAges (CompEvol/sampled-ancestors#31)");
            if (!HAS_FOSSIL_COUNT && family.equals(FOSSIL_COUNT))
                m.put(family, "this sampled-ancestors has no conditionOnExtantAndFossilCounts "
                        + "(CompEvol/sampled-ancestors#31)");
        }
        return m;
    }

    /** SABirthDeathModel conditioned on the taxa and their ages: given the root age, given the
     * origin, or with the origin integrated out. */
    static double fossilAges(Tree tree, double lam, double mu, double psi, double rho, boolean root, Double origin) {
        return conditioned("conditionOnFossilAges", tree, lam, mu, psi, rho, root, origin);
    }

    /** SABirthDeathModel with the input {@code condition} set, without removal. */
    static double conditioned(String condition, Tree tree, double lam, double mu, double psi, double rho,
                              boolean root, Double origin) {
        SABirthDeathModel m = new SABirthDeathModel();
        List<Object> in = new ArrayList<>(List.of("tree", tree, "birthRate", pos(lam),
                "deathRate", new RealScalarParam<>(mu, NonNegativeReal.INSTANCE),
                "samplingRate", new RealScalarParam<>(psi, NonNegativeReal.INSTANCE),
                "removalProbability", new RealScalarParam<>(0.0, UnitInterval.INSTANCE),
                "rho", new RealScalarParam<>(rho, UnitInterval.INSTANCE),
                "conditionOnSampling", false, "conditionOnRhoSampling", false,
                condition, true, "conditionOnRoot", root));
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
        if (options.contains("--fossil-laws") && !(HAS_FOSSIL_AGES && HAS_FOSSIL_COUNT)) {
            System.err.println("--fossil-laws: this sampled-ancestors has no conditionOnFossilAges or no "
                    + "conditionOnExtantAndFossilCounts");
            System.exit(1);
        }
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        Object json = new Json(Files.readString(Path.of(args[0]))).value();
        // the difference from the reference of a row of a family of KNOWN: the logNormaliser of its case
        @SuppressWarnings("unchecked") Map<String, Object>[] current = new Map[1];
        Map<Row, Double> known = new java.util.IdentityHashMap<>();
        List<Row> rows = new ArrayList<>() {
            @Override public boolean add(Row r) {
                Object z = current[0] == null ? null : current[0].get("logNormaliser");
                if (KNOWN.containsKey(r.family) && z != null) known.put(r, (Double) z);
                return super.add(r);
            }
        };
        Map<String, Integer> skipped = new LinkedHashMap<>();
        List<String> errors = new ArrayList<>();
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            current[0] = c;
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
                    if (HAS_FOSSIL_AGES && b != d)
                        rows.add(new Row(root ? BD_RATES_ROOT : BD_RATES_TAXA, (String) c.get("tree"),
                                tree.getLeafNodeCount(), (Double) c.get("logDensity"),
                                (Double) c.get("logDensityOriented"), fossilAges(tree, b, d, 0.0, rho, root, null)));
                    if (root)
                        rows.add(new Row(b == d ? BDMM_EQ : BDMM, (String) c.get("tree"), tree.getLeafNodeCount(),
                                (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"),
                                bdmm(tree, b, d, rho, b != d) - logProbTaxa(b, d, rho, tree.getRoot().getHeight(),
                                        tree.getLeafNodeCount())));
                    if (b == d) {
                        if (!root)
                            skipped.merge("BirthDeath(…, taxa) with deathRate = birthRate (BirthDeathGernhard08Model "
                                    + "has birthDiffRate > 0" + (HAS_FOSSIL_AGES ? ", SABirthDeathModel with "
                                    + "conditionOnFossilAges gives an infinite value" : "")
                                    + ", and BDMM-Prime is given a root age or an origin)", 1, Integer::sum);
                    } else if (b < d) {
                        if (!HAS_FOSSIL_AGES && !root)
                            skipped.merge("BirthDeath(…, taxa) with deathRate > birthRate (BirthDeathGernhard08Model "
                                    + "has birthDiffRate > 0, and BDMM-Prime is given a root age or an origin)", 1, Integer::sum);
                    } else {
                        family = (root ? "BirthDeath(…, rootAge)" : "BirthDeath(…, taxa)")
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
                } else if ((dist.equals("FossilizedBirthDeath") || dist.equals("FossilizedBirthDeathGivenOrigin"))
                        && (a.containsKey("origin") || a.containsKey("rootAge"))) {
                    // SABirthDeathModel is a density of the tree and the sampling ages jointly, given
                    // survival; the reference is the law of the tree given the ages. The density of
                    // the ages, the reference's normaliser with the factors of the conditioning, is
                    // taken off BEAST's value before the comparison.
                    boolean root = a.containsKey("rootAge");
                    double lam = num(a, "speciationRate"), mu = num(a, "extinctionRate");
                    double psi = num(a, "serialSamplingRate"), rho = num(a, "samplingProbability");
                    double t0 = root ? num(a, "rootAge") : num(a, "origin");
                    int n = tree.getLeafNodeCount();
                    double logFactN = 0;
                    for (int k = 2; k <= n; k++) logFactN += Math.log(k);
                    double c1 = Math.sqrt((lam - mu - psi) * (lam - mu - psi) + 4 * lam * psi);
                    double c2 = -(lam - mu - 2 * lam * rho - psi) / c1;
                    double e = Math.exp(-c1 * t0);
                    double p0 = (lam + mu + psi - c1 * ((1 + c2) - e * (1 - c2)) / ((1 + c2) + e * (1 - c2)))
                            / (2 * lam);
                    double bT = Math.exp(-c1 * t0 / 2) * (1 - c2) + Math.exp(c1 * t0 / 2) * (1 + c2);
                    double logG = -2 * Math.log(bT);
                    // the probability of a sample at the present, without removal
                    double extant = rho * (lam - mu) / (lam * rho + (lam * (1 - rho) - mu) * Math.exp((mu - lam) * t0));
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
                        double survive = Math.log(atPresent ? extant : 1 - p0);
                        double logAges = (n - 1) * Math.log(2) - logFactN + (Double) c.get("logNormaliser")
                                + (root ? 2 * logG - 2 * survive : -survive);
                        rows.add(new Row("FossilizedBirthDeath given the taxa and ages, "
                                + (root ? "rootAge" : "origin") + " vs SABirthDeathModel("
                                + (root ? "conditionOnRoot, " : "")
                                + (atPresent ? "conditionOnRhoSampling" : "conditionOnSampling") + ")",
                                (String) c.get("tree"), n, (Double) c.get("logDensity"),
                                (Double) c.get("logDensityOriented"), m.calculateLogP() - logAges));
                    }
                    if (HAS_FOSSIL_AGES)
                        rows.add(new Row(FOSSIL_AGES + (root ? "rootAge" : "origin") + FOSSIL_AGES_VS
                                + (root ? ", conditionOnRoot)" : ", origin)"), (String) c.get("tree"), n,
                                (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"),
                                fossilAges(tree, lam, mu, psi, rho, root, root ? null : t0)));
                } else if (HAS_FOSSIL_AGES && dist.equals("FossilizedBirthDeath")
                        && a.containsKey("speciationRate")) {
                    // the origin integrated out
                    rows.add(new Row(FOSSIL_AGES + "taxa" + FOSSIL_AGES_VS + ")", (String) c.get("tree"),
                            tree.getLeafNodeCount(), (Double) c.get("logDensity"),
                            (Double) c.get("logDensityOriented"),
                            fossilAges(tree, num(a, "speciationRate"), num(a, "extinctionRate"),
                                    num(a, "serialSamplingRate"), num(a, "samplingProbability"), false, null)));
                } else if (HAS_FOSSIL_COUNT && dist.equals("FossilizedBirthDeathGivenTaxa")) {
                    rows.add(new Row(FOSSIL_COUNT, (String) c.get("tree"), tree.getLeafNodeCount(),
                            (Double) c.get("logDensity"), (Double) c.get("logDensityOriented"),
                            conditioned("conditionOnExtantAndFossilCounts", tree, num(a, "speciationRate"),
                                    num(a, "extinctionRate"), num(a, "serialSamplingRate"),
                                    num(a, "samplingProbability"), false, null)));
                } else {
                    skipped.merge(dist + "(" + String.join(", ", a.keySet()) + ")", 1, Integer::sum);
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
            boolean constant = byN.values().stream().allMatch(mm -> mm[1] - mm[0] < tol);
            String state = worstU < tol ? REFERENCE : worstO < tol ? ORIENTED : constant ? CONSTANT : DIFFERS;
            System.out.println("  => " + state);
            report.add("{\"family\": " + quote(e.getKey()) + ", \"state\": "
                    + quote(state.equals(REFERENCE) ? "reference" : state.equals(ORIENTED) ? "oriented"
                            : state.equals(CONSTANT) ? "constant" : "differs")
                    + ", \"constant\": " + quote(state.equals(CONSTANT) && CONSTANTS.containsKey(e.getKey()) ? CONSTANTS.get(e.getKey()).formula : "")
                    + ", \"detail\": " + quote(DETAILS.getOrDefault(e.getKey(), ""))
                    + ", \"cases\": " + e.getValue().size()
                    + ", \"note\": " + quote(NOTES.getOrDefault(e.getKey(), "")) + "}");
            if (!state.equals(DIFFERS)) {
                // the reference integrates to 1 over unoriented trees, so this is BEAST's total mass there
                StringBuilder sb = new StringBuilder("     log of the total mass of BEAST's density over unoriented trees:");
                byN.forEach((n, mm) -> sb.append(String.format("  n=%d: %.9f", n, mm[0])));
                System.out.println(sb);
            }
            if (DETAILS.containsKey(e.getKey()))
                System.out.println("     (the reference " + DETAILS.get(e.getKey()) + ")");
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
            Files.writeString(Path.of(jsonPath), "{\"engine\": " + quote("BEAST 3")
                    + ", \"version\": " + quote(System.getProperty("beast.version", "") + ", PopFunc "
                            + System.getProperty("popfunc.commit", "") + ", BDMM-Prime "
                            + System.getProperty("bdmm-prime.version", "") + ", sampled-ancestors "
                            + System.getProperty("sampled-ancestors.version", ""))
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
        double age = tree.getRoot().getHeight();
        CanonicalParameterization p = new CanonicalParameterization();
        p.initByName("processLength", new RealScalarParam<>(age, NonNegativeReal.INSTANCE),
                "birthRate", new SkylineVectorParameter(null, rates(b, NonNegativeReal.INSTANCE)),
                "deathRate", new SkylineVectorParameter(null, rates(d, NonNegativeReal.INSTANCE)),
                "samplingRate", new SkylineVectorParameter(null, rates(0.0, NonNegativeReal.INSTANCE)),
                "removalProb", new SkylineVectorParameter(null, rates(1.0, UnitInterval.INSTANCE)),
                "rhoSampling", new TimedParameter(rates(age, NonNegativeReal.INSTANCE), rates(rho, UnitInterval.INSTANCE)));
        BirthDeathMigrationDistribution m = new BirthDeathMigrationDistribution();
        m.initByName("parameterization", p, "conditionOnRoot", true, "tree", tree, "typeLabel", "type",
                "useAnalyticalSingleTypeSolution", analytical);
        return m.calculateLogP();
    }

    static <D extends Real> RealVectorParam<D> rates(double x, D domain) {
        return new RealVectorParam<>(new double[] {x}, domain);
    }

    /** log P(n sampled taxa at the present | two lineages at the root age t, each with sampled
     * descendants): the number on each side is geometric. */
    static double logProbTaxa(double b, double d, double rho, double t, int n) {
        double u;
        if (b == d) u = rho * b * t / (1 + rho * b * t);
        else {
            double e = Math.exp(-(b - d) * t);
            u = rho * b * (1 - e) / (rho * b + (b * (1 - rho) - d) * e);
        }
        return Math.log(n - 1) + 2 * Math.log1p(-u) + (n - 2) * Math.log(u);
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
