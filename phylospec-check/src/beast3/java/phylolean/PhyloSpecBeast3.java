package phylolean;

import beast.base.evolution.tree.Tree;
import beast.base.evolution.tree.TreeParser;
import beast.base.inference.CompoundDistribution;
import beast.base.inference.Distribution;
import beast.base.inference.State;
import beast.base.inference.StateNode;
import beast.base.util.Randomizer;
import beastconfig.BEASTState;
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

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import static phylolean.PhyloSpecCheck.*;

/**
 * BEAST 3 behind PhyloSpec, for {@link PhyloSpecCheck}: PhyloSpec's BEAST 3 integration and its
 * integration of PopFunc. The model is built as PhyloSpec's own tests build it, not by the code of
 * its {@code run} command (CODEPhylo/phylospec#226). BEAST 3 is the version PhyloSpec builds with,
 * or with {@code -Dbeast.version=…} another.
 */
public final class PhyloSpecBeast3 implements PhyloSpecCheck.Engine {
    public static void main(String[] args) throws Exception {
        PhyloSpecCheck.run(new PhyloSpecBeast3(), args);
    }

    @Override
    public String name() {
        return "BEAST 3";
    }

    @Override
    public String version() {
        String beast = beast.base.core.BEASTInterface.class.getProtectionDomain().getCodeSource().getLocation()
                .getPath().replaceAll(".*/beast-base-", "").replaceAll("\\.jar$", "");
        return "its BEAST 3 and PopFunc integrations, BEAST 3 " + beast;
    }

    @Override
    public String about() {
        return "Each case of the reference suite is written as a PhyloSpec script: the taxa, read from "
                + "the tree of the case, and the prior of a sampled tree. PhyloSpec tiles the script into BEAST "
                + "objects, the tree is set to the tree of the case, and the term of the tree in the posterior is "
                + "compared with the reference as BEAST returns it. The second column is the class PhyloSpec "
                + "built, where the checks of BEAST 3 construct a class by hand; a family has no value where "
                + "PhyloSpec refuses the script, and the note has the message.";
    }

    @Override
    public void expectations() {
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
        for (String prior : List.of(BD, BD_ROOT)) expect(prior, NEAR, DIFFERS, "", NEAR_NOTE + unlabelled);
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

    /**
     * Builds the BEAST objects of a script, as PhyloSpec's tests do, sets the sampled tree to the
     * tree given, and returns the log-density of the prior PhyloSpec attached to the tree.
     */
    @Override
    public PhyloSpecCheck.Evaluation evaluate(String source, String newick) throws Exception {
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
        return new PhyloSpecCheck.Evaluation(tree.getLeafNodeCount(), prior.getCurrentLogP(), describe(prior));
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
