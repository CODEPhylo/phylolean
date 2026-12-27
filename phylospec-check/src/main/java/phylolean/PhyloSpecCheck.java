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
 * a PhyloSpec script, through PhyloSpec's BEAST 3 integration, and compares the density of the model
 * that is built with the reference log-densities.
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
 * <p>A family of cases is the reference when every difference is below the tolerance, the reference
 * times a constant when the difference depends only on the number of taxa, and differs otherwise. A
 * case that PhyloSpec or BEAST refuses is reported with the message.
 *
 * <p>This is a prototype (CODEPhylo/phylospec#226): the model is built as PhyloSpec's own tests
 * build it, not by the code of the {@code run} command, and the families are those whose arguments
 * are written in a script as they stand.
 *
 * <p>Usage: {@code PhyloSpecCheck reference-densities.json}. BEAST 3 is the version PhyloSpec
 * builds with, or with {@code -Dbeast.version=…} another.
 */
public final class PhyloSpecCheck {
    static final double TOLERANCE = 1e-9;

    /** A case evaluated: the number of taxa, the value through PhyloSpec, and the reference. */
    record Row(String tree, int n, double value, double reference, Double logNormaliser, String term) {}

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: PhyloSpecCheck reference-densities.json");
            System.exit(2);
        }
        List<?> cases = new ObjectMapper().readValue(Files.readString(Path.of(args[0])), List.class);
        Map<String, List<Row>> rows = new LinkedHashMap<>();
        Map<String, Map<String, Integer>> refused = new LinkedHashMap<>();
        Map<String, String> example = new LinkedHashMap<>();
        Map<String, Integer> notGiven = new TreeMap<>();
        for (Object o : cases) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            if (!c.containsKey("logDensityOriented")) continue;   // not a tree prior
            @SuppressWarnings("unchecked") Map<String, Object> a = (Map<String, Object>) c.get("arguments");
            String distribution = (String) c.get("distribution");
            String newick = (String) c.get("newick");
            String prior = prior(distribution, a);
            if (prior == null) {
                notGiven.merge(distribution.replaceAll(".*\\.", "") + a.keySet(), 1, Integer::sum);
                continue;
            }
            String family = family(distribution, a);
            String source = taxa(newick) + "Tree tree ~ " + prior + "\n";
            example.putIfAbsent(family, source);
            // BEAST and the tiles write to standard output as the model is built
            java.io.PrintStream out = System.out;
            System.setOut(new java.io.PrintStream(java.io.OutputStream.nullOutputStream()));
            try {
                Evaluation e = evaluate(source, newick);
                rows.computeIfAbsent(family, k -> new ArrayList<>())
                        .add(new Row((String) c.get("tree"), e.n, e.value, ((Number) c.get("logDensity")).doubleValue(),
                                c.get("logNormaliser") instanceof Number z ? z.doubleValue() : null, e.term));
            } catch (Throwable t) {
                String message = String.valueOf(t.getMessage()).strip().lines().findFirst().orElse("");
                refused.computeIfAbsent(family, k -> new LinkedHashMap<>())
                        .merge(t.getClass().getSimpleName() + ": " + message, 1, Integer::sum);
            } finally {
                System.setOut(out);
            }
        }

        System.out.println("PhyloSpec " + System.getProperty("phylospec.commit", "(commit not given)")
                + ", BEAST 3 integration, beast-base "
                + beast.base.core.BEASTInterface.class.getProtectionDomain().getCodeSource().getLocation().getPath().replaceAll(".*/", ""));
        TreeSet<String> families = new TreeSet<>(example.keySet());
        Map<String, String> states = new LinkedHashMap<>();
        for (String family : families) {
            System.out.println();
            System.out.println(family);
            System.out.println("  " + example.get(family).strip().replace("\n", "\n  "));
            List<Row> rs = rows.getOrDefault(family, List.of());
            if (!rs.isEmpty()) {
                System.out.println("  term: " + rs.getFirst().term);
                System.out.printf("  %-10s %3s %22s %22s %14s%n", "tree", "n", "PhyloSpec/BEAST 3", "reference", "difference");
                for (Row r : rs) {
                    System.out.printf("  %-10s %3d %22.15f %22.15f %14.3e%n", r.tree, r.n, r.value, r.reference, r.value - r.reference);
                }
            }
            Map<String, Integer> rf = refused.getOrDefault(family, Map.of());
            rf.forEach((message, count) -> System.out.println("  refused on " + count + " cases: " + message));
            String state = state(rs, rf);
            states.put(family, state);
            System.out.println("  => " + state);
        }
        System.out.println();
        System.out.println("Summary");
        states.forEach((family, state) -> System.out.println("  " + family + ": " + state));
        if (!notGiven.isEmpty()) {
            System.out.println();
            System.out.println("Not given to PhyloSpec by this prototype:");
            notGiven.forEach((family, count) -> System.out.println("  " + count + " cases of " + family));
        }
    }

    /** The state of a family: the reference, the reference times a constant in n, or that it differs. */
    static String state(List<Row> rows, Map<String, Integer> refused) {
        int refusedCases = refused.values().stream().mapToInt(Integer::intValue).sum();
        String tail = refusedCases == 0 ? "" : ", " + refusedCases + " cases refused";
        if (rows.isEmpty()) return "no value" + tail;
        double worst = 0;
        Map<Integer, double[]> byTaxa = new TreeMap<>();
        boolean constant = true;
        for (Row r : rows) {
            double d = r.value - r.reference;
            if (Double.isNaN(d) || Double.isInfinite(d)) return "differs (a value that is not finite)" + tail;
            worst = Math.max(worst, Math.abs(d));
            double[] first = byTaxa.computeIfAbsent(r.n, k -> new double[] {d});
            if (Math.abs(first[0] - d) > TOLERANCE) constant = false;
        }
        if (worst <= TOLERANCE) return "the reference on " + rows.size() + " cases (largest difference " + String.format("%.1e", worst) + ")" + tail;
        if (constant) {
            StringBuilder s = new StringBuilder("the reference times a constant in the number of taxa on " + rows.size() + " cases: log constant");
            byTaxa.forEach((n, d) -> s.append(String.format(" %.6f at n = %d,", d[0], n)));
            return s.substring(0, s.length() - 1) + tail;
        }
        // the engines are known to leave out Z, the probability that the coalescent completes
        if (rows.stream().allMatch(r -> r.logNormaliser != null
                && Math.abs(r.value - r.reference - r.logNormaliser) <= TOLERANCE)) {
            return "differs on " + rows.size() + " cases: the reference plus log Z, the logNormaliser of each case (largest difference "
                    + String.format("%.3e", worst) + ")" + tail;
        }
        return "differs on " + rows.size() + " cases (largest difference " + String.format("%.3e", worst) + ")" + tail;
    }

    /** The name of the family of a case: the distribution and the names of its arguments. */
    static String family(String distribution, Map<String, Object> a) {
        String name = distribution.replaceAll(".*\\.", "");
        List<String> arguments = new ArrayList<>();
        a.forEach((k, v) -> {
            if (k.equals("taxa")) return;
            if (v instanceof String s) {
                // a population function: its name, whether it has an ancestral size, and the sign of
                // a growth rate, on which the engines are known to differ
                String f = s.replaceAll("\\(.*", "");
                Matcher g = Pattern.compile("growthRate=(-?[0-9.eE+-]+)").matcher(s);
                String growth = !f.startsWith("exponential") && !f.startsWith("expansion") || !g.find() ? ""
                        : Double.parseDouble(g.group(1)) < 0 ? ", growthRate < 0" : ", growthRate ≥ 0";
                arguments.add(k + "=" + f + "(…" + (s.contains("ancestralPopulationSize") ? ", ancestralPopulationSize" : "") + growth + ")");
            } else {
                arguments.add(k);
            }
        });
        arguments.add(a.containsKey("taxa") ? "dated taxa" : "taxa");
        return name + "(" + String.join(", ", arguments) + ")";
    }

    /** The prior of the tree as PhyloSpec text, or null when this prototype has no text for it. */
    static String prior(String distribution, Map<String, Object> a) {
        String name = distribution.replaceAll(".*\\.", "");
        if (!distribution.startsWith("phylospec.") || !List.of("Yule", "Coalescent", "BirthDeath").contains(name)) return null;
        List<String> arguments = new ArrayList<>();
        for (Map.Entry<String, Object> e : a.entrySet()) {
            if (e.getKey().equals("taxa")) continue;
            if (e.getValue() instanceof Number x) arguments.add(e.getKey() + "=" + x.doubleValue());
            else if (e.getValue() instanceof String s) arguments.add(e.getKey() + "=" + s);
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
        var catalog = TileCatalog.select(BEASTState.class, List.of("beast2"));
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
