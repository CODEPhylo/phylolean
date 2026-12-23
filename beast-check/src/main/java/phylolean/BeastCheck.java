package phylolean;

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
import popfunc.beast.evolution.populationmodel.LogisticGrowth;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Evaluates BEAST 3's tree priors on the trees of phylolean's reference suite
 * ({@code lake exe phylospec-ref}) and compares them with the reference log-densities, which are
 * proved in Lean to be the logs of the densities of the PhyloSpec bindings, on labelled oriented
 * trees ({@code logDensityOriented}) and on labelled unoriented trees ({@code logDensity}).
 *
 * <p>For each case BEAST's log-density is reported with its difference from both references. A
 * family of cases agrees with a reference when every difference is below the tolerance; it differs
 * by a constant when the difference depends only on the number of taxa.
 *
 * <p>The oriented reference integrates to 1 over labelled oriented trees, so {@code exp(BEAST -
 * oriented)} is the total mass of BEAST's density there. Averaging over tree priors, or comparing
 * them by marginal likelihood, needs the same total mass for every prior: a prior with the mass
 * {@code c} has its marginal likelihood multiplied by {@code c}. Over unoriented trees every mass
 * is divided by {@code 2^(n-1)}, and the ratios between priors are the same.
 *
 * <p>Usage: {@code BeastCheck reference-densities.json [--strict] [--json report.json]}. With {@code --strict} the exit
 * code is 1 unless every family is in the expected state recorded in {@link #EXPECTED}.
 */
public final class BeastCheck {

    static final double TOL = 1e-9;

    /** What each family is expected to do; the check fails under --strict when a family moves. */
    static final Map<String, String> EXPECTED = new LinkedHashMap<>();

    /** What is known about a family that does not agree with a reference. */
    static final Map<String, String> NOTES = new LinkedHashMap<>();

    static final String ORIENTED = "agrees with the oriented reference";
    static final String UNORIENTED = "agrees with the unoriented reference";
    static final String CONSTANT = "differs by a constant that depends only on the number of taxa";
    static final String DIFFERS = "DIFFERS, and not by a constant";

    static {
        EXPECTED.put("Yule(birthRate, taxa) vs YuleModel", CONSTANT);
        NOTES.put("Yule(birthRate, taxa) vs YuleModel",
                "BEAST = oriented + log (n-1)!: BEAST's density integrates to (n-1)! over oriented trees.");
        EXPECTED.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model", CONSTANT);
        NOTES.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model",
                "BEAST = oriented + log (n-1)!, as for Yule.");
        EXPECTED.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot)", CONSTANT);
        NOTES.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot)",
                "BEAST = oriented + log (n! (n-1)). The reference is the density of the heights below a "
                + "given root age.");
        EXPECTED.put("BirthDeath(…, taxa) vs BirthDeathGernhard08Model, type=labeled", UNORIENTED);
        EXPECTED.put("BirthDeath(…, rootAge) vs BirthDeathGernhard08Model(conditionalOnRoot), type=labeled",
                UNORIENTED);
        EXPECTED.put("Coalescent(populationSize, taxa) vs Coalescent(ConstantPopulation)", UNORIENTED);
        EXPECTED.put("Coalescent(populationSize, dated taxa) vs Coalescent(ConstantPopulation)", UNORIENTED);
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate ≥ 0) vs Coalescent(ExponentialGrowth)",
                UNORIENTED);
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(ExponentialGrowth)",
                DIFFERS);
        NOTES.put("Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(ExponentialGrowth)",
                "BEAST = unoriented + log Z, Z the probability that the coalescent completes: BEAST does not "
                + "divide by Z, which depends on the parameters and the sampling ages, so its density "
                + "integrates to Z < 1.");
        EXPECTED.put("SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkyline", UNORIENTED);
        // PopFunc (LinguaPhylo/PopFunc), built from source at the commit in install-popfunc.sh
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate ≥ 0) vs Coalescent(PopFunc ExponentialGrowth)",
                UNORIENTED);
        String negPopFunc =
                "Coalescent(exponentialPopulationFunction, growthRate < 0) vs Coalescent(PopFunc ExponentialGrowth)";
        EXPECTED.put(negPopFunc, DIFFERS);
        NOTES.put(negPopFunc, "As with ExponentialGrowth of beast-base: BEAST = unoriented + log Z.");
        EXPECTED.put("Expansion: Coalescent(exponentialPopulationFunction, ancestralPopulationSize) "
                + "vs Coalescent(PopFunc ExponentialGrowth, NA)", UNORIENTED);
        EXPECTED.put("Coalescent(logisticPopulationFunction) vs Coalescent(PopFunc LogisticGrowth)", UNORIENTED);
        EXPECTED.put("exponential plateau: Coalescent(expansionPopulationFunction) "
                + "vs Coalescent(PopFunc ExpansionGrowth)", UNORIENTED);
        EXPECTED.put("exponential plateau: Coalescent(expansionPopulationFunction, ancestralPopulationSize) "
                + "vs Coalescent(PopFunc ExpansionGrowth)", UNORIENTED);
    }

    record Row(String family, String tree, int n, double unoriented, double oriented, double beast) {}

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: BeastCheck reference-densities.json [--strict] [--json report.json]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(1, args.length);
        boolean strict = options.contains("--strict");
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        Object json = new Json(Files.readString(Path.of(args[0]))).value();
        List<Row> rows = new ArrayList<>();
        Map<String, Integer> skipped = new LinkedHashMap<>();
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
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
                    if (b <= d) {
                        skipped.merge("BirthDeath with deathRate ≥ birthRate (BirthDeathGernhard08Model has "
                                + "birthDiffRate > 0)", 1, Integer::sum);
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
                } else {
                    skipped.merge(dist + "(" + String.join(", ", a.keySet()) + ")", 1, Integer::sum);
                }
            } catch (Throwable e) {
                System.out.printf("ERROR %s on %s: %s%n", family, c.get("tree"), e);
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
            System.out.printf("  %-7s %2s %22s %22s %22s %14s %14s%n", "tree", "n", "BEAST", "oriented",
                    "unoriented", "BEAST-orient.", "BEAST-unorient.");
            double worstO = 0, worstU = 0;
            Map<Integer, double[]> byN = new LinkedHashMap<>();   // n -> min, max of BEAST - oriented
            for (Row r : e.getValue()) {
                double dO = r.beast - r.oriented, dU = r.beast - r.unoriented;
                worstO = Math.max(worstO, Math.abs(dO));
                worstU = Math.max(worstU, Math.abs(dU));
                double[] mm = byN.computeIfAbsent(r.n, k -> new double[]{dO, dO});
                mm[0] = Math.min(mm[0], dO);
                mm[1] = Math.max(mm[1], dO);
                System.out.printf("  %-7s %2d %22.15f %22.15f %22.15f %14.3e %14.3e%n", r.tree, r.n, r.beast,
                        r.oriented, r.unoriented, dO, dU);
            }
            boolean constant = byN.values().stream().allMatch(mm -> mm[1] - mm[0] < TOL);
            String state = worstO < TOL ? ORIENTED : worstU < TOL ? UNORIENTED : constant ? CONSTANT : DIFFERS;
            System.out.println("  => " + state);
            report.add("{\"family\": " + quote(e.getKey()) + ", \"state\": "
                    + quote(state.equals(ORIENTED) ? "oriented" : state.equals(UNORIENTED) ? "unoriented"
                            : state.equals(CONSTANT) ? "constant" : "differs")
                    + ", \"cases\": " + e.getValue().size()
                    + ", \"note\": " + quote(NOTES.getOrDefault(e.getKey(), "")) + "}");
            if (!state.equals(DIFFERS)) {
                // the reference integrates to 1 over oriented trees, so this is BEAST's total mass there
                StringBuilder sb = new StringBuilder("     total mass of BEAST's density over oriented trees:");
                byN.forEach((n, mm) -> sb.append(String.format("  n=%d: %.6f", n, Math.exp(mm[0]))));
                System.out.println(sb);
            }
            if (NOTES.containsKey(e.getKey())) System.out.println("     " + NOTES.get(e.getKey()));
            String want = EXPECTED.get(e.getKey());
            if (want == null || !want.equals(state)) {
                moved = true;
                System.out.println("  !! expected: " + (want == null ? "nothing recorded for this family" : want));
            }
        }
        System.out.println("\nReference cases with no BEAST 3 class in beast-base or PopFunc, not compared:");
        skipped.forEach((k, n) -> System.out.println("  " + k + ": " + n + " cases"));
        if (jsonPath != null) {
            List<String> skips = new ArrayList<>();
            skipped.forEach((k, n) -> skips.add("{\"what\": " + quote(k) + ", \"cases\": " + n + "}"));
            Files.writeString(Path.of(jsonPath), "{\"engine\": " + quote("BEAST 3")
                    + ", \"version\": " + quote(System.getProperty("beast.version", "") + ", PopFunc " + System.getProperty("popfunc.commit", ""))
                    + ", \"date\": " + quote(java.time.LocalDate.now().toString())
                    + ",\n \"families\": [\n  " + String.join(",\n  ", report)
                    + "],\n \"skipped\": [\n  " + String.join(",\n  ", skips) + "]}\n");
        }
        if (moved) System.out.println("\nA family is not in its recorded state.");
        if (strict && moved) System.exit(1);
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
