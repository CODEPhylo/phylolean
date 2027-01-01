package phylolean;

import beast.base.evolution.tree.Tree;
import beast.base.evolution.tree.TreeParser;
import beast.base.inference.CompoundDistribution;
import beast.base.inference.Distribution;
import beast.base.inference.State;
import beast.base.inference.StateNode;
import beast.base.util.Randomizer;
import beastconfig.BEASTState;
import com.fasterxml.jackson.databind.ObjectMapper;
import org.phylospec.ast.transformers.EvaluateLiterals;
import org.phylospec.ast.transformers.EvaluateScalarFunctions;
import org.phylospec.ast.transformers.RemoveGroupings;
import org.phylospec.lexer.Lexer;
import org.phylospec.parser.Parser;
import org.phylospec.tiling.EvaluateTiles;
import org.phylospec.tiling.TileCatalog;
import org.phylospec.typeresolver.StochasticityResolver;
import org.phylospec.typeresolver.TypeResolver;
import org.phylospec.typeresolver.VariableResolver;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Gives BEAST 3 each tree prior of phylolean's reference suite ({@code lake exe phylospec-ref}) as
 * a PhyloSpec script, through PhyloSpec's BEAST 3 integration and its integration of PopFunc, and
 * compares the density of the model that is built with the reference log-densities.
 *
 * <p>For each case the script states the taxa and the prior of a sampled tree, as a user would
 * write it:
 *
 * <pre>
 * Tree source = fromNewick("((A:1.0,B:1.0):0.5,C:1.5);")
 * Taxa taxa = taxa(tree=source)
 * Tree tree ~ Yule(birthRate=2.0, taxa=taxa)
 * </pre>
 *
 * The script is tiled by PhyloSpec into BEAST objects, the tree of the state is set to the tree of
 * the case, and the log-density that is reported is the term of the posterior that PhyloSpec built
 * for the tree, as BEAST returns it: nothing is taken off it and nothing is put on the reference.
 * The classes and their inputs are PhyloSpec's choice, where {@code BeastCheck} constructs them by
 * hand.
 *
 * <p>A family of cases is one prior of PhyloSpec, with a restriction of its arguments where the
 * tiles are known to treat them apart (its qualifier). It is the reference when every difference
 * is below the tolerance, the reference times a constant when the difference depends only on the
 * number of taxa, differs otherwise, and has no value when PhyloSpec or BEAST refuses the script,
 * or the value is not finite, on every case. A family with a value on some of its cases only is in
 * no recorded state.
 *
 * <p>The model is built as PhyloSpec's own tests build it, not by the code of its {@code run}
 * command (CODEPhylo/phylospec#226).
 *
 * <p>Usage: {@code PhyloSpecCheck reference-densities.json [--strict] [--json report.json]}. With
 * {@code --strict} the exit code is 1 unless every family is in the state recorded in
 * {@link #EXPECTED}, a family of {@link #KNOWN} differs by the amount recorded, and every family
 * recorded was compared. BEAST 3 is the version PhyloSpec builds with, or with
 * {@code -Dbeast.version=…} another.
 */
public final class PhyloSpecCheck {
    static final double TOLERANCE = 1e-9;

    static final String REFERENCE = "reference", CONSTANT = "constant", DIFFERS = "differs", NO_VALUE = "novalue";

    /** The constants in the number of taxa that a family can be at, by the formula of their log. */
    static final Map<String, java.util.function.IntToDoubleFunction> CONSTANTS = new LinkedHashMap<>();
    static {
        CONSTANTS.put("log (n-1)! - (n-1) log 2", n -> logFactorial(n - 1) - (n - 1) * Math.log(2));
        CONSTANTS.put("log (n! (n-1)) - (n-1) log 2", n -> logFactorial(n) + Math.log(n - 1) - (n - 1) * Math.log(2));
        CONSTANTS.put("log n! - (n-1) log 2", n -> logFactorial(n) - (n - 1) * Math.log(2));
        CONSTANTS.put("log n!", PhyloSpecCheck::logFactorial);
    }

    static double logFactorial(int n) {
        double s = 0;
        for (int i = 2; i <= n; i++) s += Math.log(i);
        return s;
    }

    static final String YULE = "Yule(birthRate, taxa)";
    static final String BD = "BirthDeath(…, taxa)", BD_ROOT = "BirthDeath(…, rootAge)";
    static final String COALESCENT = "Coalescent(populationSize, taxa)";
    static final String EXPONENTIAL = "Coalescent(exponentialPopulationFunction, growthRate ≥ 0)";
    static final String EXPONENTIAL_NEG = "Coalescent(exponentialPopulationFunction, growthRate < 0)";
    static final String EXPANSION = "Expansion: Coalescent(exponentialPopulationFunction, ancestralPopulationSize)";
    static final String LOGISTIC = "Coalescent(logisticPopulationFunction)";
    static final String PLATEAU = "exponential plateau: Coalescent(expansionPopulationFunction)";
    static final String PLATEAU_ANCESTRAL = "exponential plateau: Coalescent(expansionPopulationFunction, ancestralPopulationSize)";
    static final String SKYLINE_GROUPS = "SkylineCoalescent(populationSizes, groupSizes)";
    static final String SKYLINE_TIMES = "SkylineCoalescent(populationSizes, changeTimes)";
    static final String FOSSIL = "FossilizedBirthDeath given the taxa and ages, taxa";
    static final String FOSSIL_ROOT = "FossilizedBirthDeath given the taxa and ages, rootAge";
    static final String DATED = "dated taxa";

    /** What each family is expected to do, by its prior and qualifier: the state, and for a
     * constant the formula of its log. The check fails under --strict when a family moves. */
    static final Map<String, String[]> EXPECTED = new LinkedHashMap<>();
    /** The families that differ by a known amount, the {@code logNormaliser} of each case. */
    static final Map<String, String> KNOWN = new LinkedHashMap<>();
    /** What is known of a family, beside what PhyloSpec built and what it refused. */
    static final Map<String, String> NOTES = new LinkedHashMap<>();

    static String key(String prior, String qualifier) {
        return qualifier.isEmpty() ? prior : prior + ", " + qualifier;
    }

    static void expect(String prior, String qualifier, String state, String constant, String note) {
        EXPECTED.put(key(prior, qualifier), new String[] {state, constant});
        if (note != null) NOTES.put(key(prior, qualifier), note);
    }

    static {
        String unlabelled = "The tile leaves the tree type of the BEAST class at its default, which is not the "
                + "density on labelled trees (CODEPhylo/phylospec#227); CompEvol/beast3#409 makes labelled the default.";
        String rates = "The tile requires birthRate > deathRate > 0, where the law is a probability law at every rate "
                + "(CODEPhylo/phylospec#233).";
        expect(YULE, "", CONSTANT, "log (n-1)! - (n-1) log 2", unlabelled);
        expect(BD, "", CONSTANT, "log (n-1)! - (n-1) log 2", unlabelled);
        expect(BD_ROOT, "", CONSTANT, "log (n! (n-1)) - (n-1) log 2", unlabelled);
        for (String prior : List.of(BD, BD_ROOT))
            for (String q : List.of("deathRate = 0", "deathRate = birthRate", "deathRate > birthRate"))
                expect(prior, q, NO_VALUE, "", rates);
        String z = "The reference plus log Z, Z the probability that the coalescent completes: the density is not "
                + "divided by Z, as in the class constructed by hand.";
        for (String q : List.of("", DATED)) {
            expect(COALESCENT, q, REFERENCE, "", null);
            expect(EXPONENTIAL, q, REFERENCE, "", null);
            expect(EXPONENTIAL_NEG, q, DIFFERS, "", z);
            KNOWN.put(key(EXPONENTIAL_NEG, q), "log Z, Z the probability that the coalescent completes");
            expect(EXPANSION, q, REFERENCE, "", null);
            expect(PLATEAU, q, REFERENCE, "", null);
            expect(PLATEAU_ANCESTRAL, q, REFERENCE, "", null);
            expect(LOGISTIC, q, NO_VALUE, "", "PhyloSpec's integration of PopFunc has a tile for PopFunc's own "
                    + "logisticPopulationFunction and none for the one of PhyloSpec's core library "
                    + "(CODEPhylo/phylospec#233).");
            expect(SKYLINE_GROUPS, q, REFERENCE, "", null);
            expect(SKYLINE_TIMES, q, REFERENCE, "", null);
            expect(SKYLINE_TIMES, key("one size and no change time", q), NO_VALUE, "",
                    "An empty vector of change times is refused by the type check (CODEPhylo/phylospec#234).");
        }
        String noTile = "PhyloSpec's BEAST 3 integration has no tile for FossilizedBirthDeath (CODEPhylo/phylospec#233).";
        expect(FOSSIL, "", NO_VALUE, "", noTile);
        expect(FOSSIL_ROOT, "", NO_VALUE, "", noTile);
    }

    /** The prior side of the family of a case and its qualifier, in the names of the engine checks. */
    static String[] family(String distribution, Map<String, Object> a) {
        String name = distribution.replaceAll(".*\\.", "");
        String dated = a.containsKey("taxa") ? DATED : "";
        switch (name) {
            case "Yule":
                return new String[] {YULE, ""};
            case "BirthDeath": {
                double b = ((Number) a.get("birthRate")).doubleValue(), d = ((Number) a.get("deathRate")).doubleValue();
                return new String[] {a.containsKey("rootAge") ? BD_ROOT : BD,
                        d == 0 ? "deathRate = 0" : d == b ? "deathRate = birthRate" : d > b ? "deathRate > birthRate" : ""};
            }
            case "Coalescent": {
                if (!(a.get("populationSize") instanceof String s)) return new String[] {COALESCENT, dated};
                String f = s.replaceAll("\\(.*", "");
                boolean ancestral = s.contains("ancestralPopulationSize");
                Matcher g = Pattern.compile("growthRate=(-?[0-9.eE+-]+)").matcher(s);
                boolean negative = g.find() && Double.parseDouble(g.group(1)) < 0;
                String prior = f.startsWith("exponential") ? ancestral ? EXPANSION : negative ? EXPONENTIAL_NEG : EXPONENTIAL
                        : f.startsWith("logistic") ? LOGISTIC
                        : f.startsWith("expansion") ? ancestral ? PLATEAU_ANCESTRAL : PLATEAU
                        : "Coalescent(" + f + ")";
                return new String[] {prior, dated};
            }
            case "SkylineCoalescent": {
                if (a.containsKey("groupSizes")) return new String[] {SKYLINE_GROUPS, dated};
                boolean none = a.get("changeTimes") instanceof List<?> l && l.isEmpty();
                return new String[] {SKYLINE_TIMES, none ? key("one size and no change time", dated) : dated};
            }
            case "FossilizedBirthDeath":
                return new String[] {a.containsKey("rootAge") ? FOSSIL_ROOT : FOSSIL, ""};
            default:
                return new String[] {name + "(" + String.join(", ", a.keySet()) + ")", ""};
        }
    }

    /** A case evaluated: the number of taxa, the value through PhyloSpec, and the reference. */
    record Row(String tree, int n, double value, double reference, Double logNormaliser, String term) {}

    /** The cases of a family: those with a value, and the refusals by their message. */
    static final class Cases {
        final String prior, qualifier;
        final List<Row> rows = new ArrayList<>();
        final Map<String, Integer> refused = new LinkedHashMap<>();
        String example;
        Cases(String prior, String qualifier) { this.prior = prior; this.qualifier = qualifier; }
        int size() { return rows.size() + refused.values().stream().mapToInt(Integer::intValue).sum(); }
    }

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: PhyloSpecCheck reference-densities.json [--strict] [--json report.json]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(1, args.length);
        boolean strict = options.contains("--strict");
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        List<?> cases = new ObjectMapper().readValue(Files.readString(Path.of(args[0])), List.class);
        Map<String, Cases> families = new LinkedHashMap<>();
        Map<String, Integer> notGiven = new LinkedHashMap<>();
        for (Object o : cases) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            if (!c.containsKey("logDensityOriented")) continue;   // not a tree prior
            @SuppressWarnings("unchecked") Map<String, Object> a = (Map<String, Object>) c.get("arguments");
            String distribution = (String) c.get("distribution");
            String newick = (String) c.get("newick");
            String prior = prior(distribution, a);
            if (prior == null) {
                // a law of the library with no name in PhyloSpec: no script states it
                notGiven.merge(distribution.replaceAll(".*\\.", "") + "(" + String.join(", ", a.keySet()) + ")", 1, Integer::sum);
                continue;
            }
            String[] f = family(distribution, a);
            Cases fam = families.computeIfAbsent(key(f[0], f[1]), k -> new Cases(f[0], f[1]));
            String source = taxa(newick) + "Tree tree ~ " + prior + "\n";
            if (fam.example == null) fam.example = source;
            // BEAST and the tiles write to standard output as the model is built
            java.io.PrintStream out = System.out;
            System.setOut(new java.io.PrintStream(java.io.OutputStream.nullOutputStream()));
            try {
                Evaluation e = evaluate(source, newick);
                fam.rows.add(new Row((String) c.get("tree"), e.n, e.value, ((Number) c.get("logDensity")).doubleValue(),
                        c.get("logNormaliser") instanceof Number z ? z.doubleValue() : null, e.term));
            } catch (Throwable t) {
                // the values of the arguments are left out of the message, so that one refusal is one message
                String message = String.valueOf(t.getMessage()).strip().lines().findFirst().orElse("")
                        .replaceAll("; birthRate=[^.]*\\.[0-9]*, deathRate=[-0-9.eE]*\\.", ".");
                fam.refused.merge(t.getClass().getSimpleName() + ": " + message, 1, Integer::sum);
            } finally {
                System.setOut(out);
            }
        }

        String beast = beast.base.core.BEASTInterface.class.getProtectionDomain().getCodeSource().getLocation()
                .getPath().replaceAll(".*/beast-base-", "").replaceAll("\\.jar$", "");
        String version = "PhyloSpec " + System.getProperty("phylospec.commit", "(commit not given)")
                + ", its BEAST 3 and PopFunc integrations, BEAST 3 " + beast;
        System.out.println(version);
        boolean moved = false;
        List<String> report = new ArrayList<>();
        ObjectMapper json = new ObjectMapper();
        for (var entry : families.entrySet()) {
            Cases fam = entry.getValue();
            System.out.println();
            System.out.println(entry.getKey());
            System.out.println("  " + fam.example.strip().replace("\n", "\n  "));
            java.util.Set<String> terms = new java.util.LinkedHashSet<>();
            if (!fam.rows.isEmpty()) {
                System.out.printf("  %-10s %3s %22s %22s %14s%n", "tree", "n", "PhyloSpec/BEAST 3", "reference", "difference");
                for (Row r : fam.rows) {
                    terms.add(r.term);
                    System.out.printf("  %-10s %3d %22.15f %22.15f %14.3e%n", r.tree, r.n, r.value, r.reference, r.value - r.reference);
                }
                terms.forEach(t -> System.out.println("  term: " + t));
            }
            fam.refused.forEach((message, count) -> System.out.println("  refused on " + count + " cases: " + message));

            // a value that is not finite is no value; a family with a value on some cases only is in
            // no recorded state
            long finite = fam.rows.stream().filter(r -> Double.isFinite(r.value)).count();
            String state, constant = "";
            if (finite == 0) {
                state = NO_VALUE;
            } else {
                if (finite < fam.size()) {
                    moved = true;
                    System.out.println("  !! a value for " + finite + " of " + fam.size() + " cases");
                }
                double worst = 0;
                Map<Integer, double[]> byN = new TreeMap<>();   // n -> min, max of the difference
                for (Row r : fam.rows) {
                    double d = r.value - r.reference;
                    worst = Math.max(worst, Math.abs(d));
                    double[] mm = byN.computeIfAbsent(r.n, k -> new double[] {d, d});
                    mm[0] = Math.min(mm[0], d);
                    mm[1] = Math.max(mm[1], d);
                }
                if (worst < TOLERANCE) {
                    state = REFERENCE;
                } else if (byN.values().stream().allMatch(mm -> mm[1] - mm[0] < TOLERANCE)) {
                    state = CONSTANT;
                    for (var c : CONSTANTS.entrySet())
                        if (byN.entrySet().stream().allMatch(b -> Math.abs(b.getValue()[0] - c.getValue().applyAsDouble(b.getKey())) < TOLERANCE))
                            constant = c.getKey();
                    if (constant.isEmpty()) {
                        moved = true;
                        System.out.println("  !! a constant in the number of taxa that is none of those recorded");
                    }
                } else {
                    state = DIFFERS;
                }
            }
            System.out.println("  => " + state + (constant.isEmpty() ? "" : ": " + constant));
            // a family that differs by a known amount: the difference is that amount, case by case
            if (KNOWN.containsKey(entry.getKey())) {
                boolean all = fam.rows.stream().allMatch(r -> r.logNormaliser != null
                        && Math.abs(r.value - r.reference - r.logNormaliser) < TOLERANCE);
                if (all) System.out.println("     PhyloSpec/BEAST 3 - reference = " + KNOWN.get(entry.getKey()));
                else {
                    moved = true;
                    System.out.println("  !! the difference is not " + KNOWN.get(entry.getKey()));
                }
            }
            String[] want = EXPECTED.get(entry.getKey());
            if (want == null || !want[0].equals(state) || !want[1].equals(constant)) {
                moved = true;
                System.out.println("  !! expected: " + (want == null ? "nothing recorded for this family"
                        : want[0] + (want[1].isEmpty() ? "" : ": " + want[1])));
            }

            // the engine's side of the family: the class PhyloSpec built, or that it built none
            java.util.Set<String> classes = new java.util.TreeSet<>();
            terms.forEach(t -> classes.add(t.replaceAll(" \\[.*", "").replaceAll(".*\\.", "")));
            String built = classes.isEmpty() ? "no model built" : String.join(", ", classes);
            List<String> notes = new ArrayList<>();
            if (NOTES.containsKey(entry.getKey())) notes.add(NOTES.get(entry.getKey()));
            if (!terms.isEmpty()) notes.add("PhyloSpec builds " + String.join("; ", terms) + ".");
            fam.refused.forEach((message, count) -> notes.add("Refused on " + count + " cases: " + message));
            Map<String, Object> row = new LinkedHashMap<>();
            row.put("family", entry.getKey() + " vs " + built);
            row.put("qualifier", fam.qualifier);
            row.put("tolerance", TOLERANCE);
            row.put("state", state);
            row.put("constant", constant);
            row.put("detail", "");
            row.put("cases", fam.size());
            row.put("note", String.join(" ", notes));
            row.put("script", fam.example);
            report.add(json.writeValueAsString(row));
        }
        if (!notGiven.isEmpty()) {
            System.out.println();
            System.out.println("Laws of the library with no name in PhyloSpec, which no script states:");
            notGiven.forEach((family, count) -> System.out.println("  " + count + " cases of " + family));
        }
        if (jsonPath != null) {
            List<String> skips = new ArrayList<>();
            for (var e : notGiven.entrySet()) {
                Map<String, Object> skip = new LinkedHashMap<>();
                skip.put("what", e.getKey() + ": a law of the library with no name in PhyloSpec, which no script states");
                skip.put("cases", e.getValue());
                skips.add(json.writeValueAsString(skip));
            }
            Map<String, Object> head = new LinkedHashMap<>();
            head.put("engine", "BEAST 3 through PhyloSpec");
            head.put("configuration", "");
            head.put("released", true);
            head.put("link", "");
            head.put("tolerance", TOLERANCE);
            head.put("version", version);
            head.put("about", "Each case of the reference suite is written as a PhyloSpec script: the taxa, read from "
                    + "the tree of the case, and the prior of a sampled tree. PhyloSpec tiles the script into BEAST "
                    + "objects, the tree is set to the tree of the case, and the term of the tree in the posterior is "
                    + "compared with the reference as BEAST returns it. The second column is the class PhyloSpec "
                    + "built, where the checks of BEAST 3 construct a class by hand; a family has no value where "
                    + "PhyloSpec refuses the script, and the note has the message.");
            head.put("date", java.time.LocalDate.now().toString());
            String h = json.writeValueAsString(head);
            Files.writeString(Path.of(jsonPath), h.substring(0, h.length() - 1)
                    + ",\n \"families\": [\n  " + String.join(",\n  ", report)
                    + "],\n \"skipped\": [\n  " + String.join(",\n  ", skips) + "]}\n");
        }
        // a comparison that is lost is a failure too: a family recorded in EXPECTED with no case given
        List<String> lost = new ArrayList<>();
        for (String family : EXPECTED.keySet()) if (!families.containsKey(family)) lost.add(family);
        if (!lost.isEmpty()) {
            System.out.println("\nRecorded in EXPECTED, with no case given:");
            lost.forEach(f -> System.out.println("  !! " + f));
        }
        if (moved) System.out.println("\nA family is not in its recorded state.");
        if (strict && (moved || !lost.isEmpty())) System.exit(1);
    }

    /** The prior of the tree as PhyloSpec text, or null when this prototype has no text for it. */
    static String prior(String distribution, Map<String, Object> a) {
        String name = distribution.replaceAll(".*\\.", "");
        if (!distribution.startsWith("phylospec.") || !List.of("Yule", "Coalescent", "BirthDeath", "SkylineCoalescent", "FossilizedBirthDeath").contains(name)) return null;
        List<String> arguments = new ArrayList<>();
        for (Map.Entry<String, Object> e : a.entrySet()) {
            if (e.getKey().equals("taxa")) continue;
            if (e.getValue() instanceof Number x) arguments.add(e.getKey() + "=" + x.doubleValue());
            else if (e.getValue() instanceof String s) arguments.add(e.getKey() + "=" + s);
            else if (e.getValue() instanceof List<?> l) arguments.add(e.getKey() + "=" + l);
            else return null;
        }
        arguments.add("taxa=taxa");
        return name + "(" + String.join(", ", arguments) + ")";
    }

    /**
     * The taxa of a tree as PhyloSpec text: the taxa of the tree of the case, read from its Newick
     * string, which gives each its age. A list of {@code taxon(name=…, age=…)} states the same taxa,
     * and its tiling takes time exponential in the number of taxa.
     */
    static String taxa(String newick) {
        return "Tree source = fromNewick(\"" + newick + "\")\nTaxa taxa = taxa(tree=source)\n";
    }

    /** The term of the tree in the posterior PhyloSpec builds, at a tree. */
    record Evaluation(int n, double value, String term) {}

    /**
     * Builds the BEAST objects of a script, as PhyloSpec's tests do, sets the sampled tree to the
     * tree given, and returns the log-density of the prior PhyloSpec attached to the tree.
     */
    static Evaluation evaluate(String source, String newick) throws Exception {
        Randomizer.setSeed(12345);
        var catalog = TileCatalog.select(BEASTState.class, List.of("popfunc", "beast2"));
        var lexer = new Lexer(source);
        lexer.registerEventListener(error -> { throw new IllegalArgumentException(error.toStdOutString(source)); });
        var parser = new Parser(lexer.scanTokens());
        parser.registerEventListener(error -> { throw new IllegalArgumentException(error.toStdOutString(source)); });
        var statements = new EvaluateScalarFunctions()
                .transform(new EvaluateLiterals().transform(new RemoveGroupings().transform(parser.parse())));
        new TypeResolver(catalog.getComponentResolver()).visitStatements(statements);
        var stochasticity = new StochasticityResolver();
        stochasticity.visitStatements(statements);
        var evaluator = new EvaluateTiles<>(catalog.getTiles(), new VariableResolver(statements), stochasticity);
        evaluator.getBestTiling(statements);
        BEASTState graph = evaluator.applyBestTiling(new BEASTState("phylolean", Path.of("")));
        catalog.configureState(graph);
        graph.initializeBEASTObjects();

        List<Distribution> distributions = new ArrayList<>(graph.priorDistributions.values());
        distributions.addAll(graph.likelihoodDistributions);
        CompoundDistribution posterior = new CompoundDistribution();
        posterior.initByName("distribution", distributions);
        State state = new State();
        state.initByName("stateNode", new ArrayList<>(graph.stateNodes.keySet()));
        state.initialise();
        state.setPosterior(posterior);

        Tree tree = null;
        for (StateNode node : graph.stateNodes.keySet()) {
            if (node instanceof Tree t) {
                if (tree != null) throw new IllegalStateException("more than one tree in the state");
                tree = t;
            }
        }
        if (tree == null) throw new IllegalStateException("no tree in the state");
        TreeParser given = new TreeParser();
        given.initByName("newick", newick, "taxonset", tree.getTaxonset(), "IsLabelledNewick", true,
                "adjustTipHeights", false);
        tree.assignFromWithoutID(given);

        state.robustlyCalcPosterior(posterior);
        Distribution prior = graph.priorDistributions.get(tree);
        if (prior == null) throw new IllegalStateException("no prior on the tree in the model");
        return new Evaluation(tree.getLeafNodeCount(), prior.getCurrentLogP(), describe(prior));
    }

    /** The class of a BEAST distribution with the inputs that are set on it. */
    static String describe(Distribution d) {
        List<String> inputs = new ArrayList<>();
        for (var input : d.listInputs()) {
            Object v = input.get();
            if (v == null || v instanceof List<?> l && l.isEmpty()) continue;
            if (v.equals(input.defaultValue)) continue;
            inputs.add(input.getName() + (v instanceof beast.base.core.BEASTInterface b
                    ? ": " + b.getClass().getSimpleName() : "=" + v));
        }
        return d.getClass().getName() + " [" + String.join(", ", inputs) + "]";
    }
}
