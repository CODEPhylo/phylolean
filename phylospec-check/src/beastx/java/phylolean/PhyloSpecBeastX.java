package phylolean;

import dr.evolution.io.NewickImporter;
import dr.evolution.tree.NodeRef;
import dr.evolution.tree.Tree;
import dr.evomodel.tree.TreeModel;
import dr.inference.model.Likelihood;
import dr.inference.model.Model;
import dr.math.MathUtils;
import tiling.BeastXState;

import java.lang.reflect.InvocationTargetException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import static phylolean.PhyloSpecCheck.*;

/**
 * BEAST X behind PhyloSpec, for {@link PhyloSpecCheck}: PhyloSpec's BEAST X integration. The model
 * is built by {@code PhyloSpecRunner.buildState}, the first step of PhyloSpec's {@code run} for
 * BEAST X, which tiles a script into the objects of BEAST X in memory. BEAST X is the version
 * PhyloSpec builds with, or with {@code -Dbeastx.version=…} another.
 */
public final class PhyloSpecBeastX implements PhyloSpecCheck.Engine {
    public static void main(String[] args) throws Exception {
        PhyloSpecCheck.run(new PhyloSpecBeastX(), args);
    }

    @Override
    public String name() {
        return "BEAST X";
    }

    @Override
    public String version() {
        String jar = TreeModel.class.getProtectionDomain().getCodeSource().getLocation().getPath()
                .replaceAll(".*/beast-mcmc-", "").replaceAll("\\.jar$", "");
        return "its BEAST X integration, BEAST X " + jar;
    }

    @Override
    public String about() {
        return "Each case of the reference suite is written as a PhyloSpec script: the taxa, read from "
                + "the tree of the case, or listed with their ages where they are dated (taxa(tree=…) puts them at "
                + "age 0 in the BEAST X integration, CODEPhylo/phylospec#235), and the prior of a sampled tree. PhyloSpec tiles the script into the "
                + "objects of BEAST X, the tree model is set to the tree of the case, and the likelihood PhyloSpec "
                + "attached to the tree is compared with the reference as BEAST X returns it. The second column is "
                + "the class PhyloSpec built, where the checks of BEAST X construct a class by hand; a family has "
                + "no value where PhyloSpec refuses the script, and the note has the message.";
    }

    static final String SAMPLED = "samplingProbability < 1";
    static final String RARE = "the coalescent completes with probability below 0.001";
    static final String TWO = "two taxa at the present";
    static final String AT_CHANGE = "a coalescence at a change time";

    @Override
    public void expectations() {
        expect(YULE, "", CONSTANT, "log (n-1)! - (n-1) log 2", "The tile builds BirthDeathGernhard08Model as "
                + "UNSCALED, which is not the density on labelled trees, where its tiles of BirthDeath build it "
                + "as LABELED (CODEPhylo/phylospec#227).");
        String rates = "The tiles require birthRate > deathRate > 0, where the law is a probability law at every rate "
                + "(CODEPhylo/phylospec#236).";
        String sampled = "The tile refuses a root age with a samplingProbability other than 1.";
        expect(BD, "", REFERENCE, "", null);
        expect(BD_ROOT, "", REFERENCE, "", null);
        expect(BD_ROOT, SAMPLED, NO_VALUE, "", sampled);
        for (String q : List.of("deathRate = 0", "deathRate = birthRate", "deathRate > birthRate")) {
            expect(BD, q, NO_VALUE, "", rates);
            expect(BD_ROOT, q, NO_VALUE, "", rates);
        }
        // every case of BirthDeath with a root age at deathRate > birthRate has a samplingProbability below 1,
        // and those at deathRate = 0 and at deathRate = birthRate are of both kinds
        for (String q : List.of("deathRate = 0", "deathRate = birthRate", "deathRate > birthRate"))
            expect(BD_ROOT, SAMPLED + ", " + q, NO_VALUE, "", rates);
        // every case with a death rate near the birth rate has a samplingProbability below 1
        expect(BD, NEAR, DIFFERS, "", NEAR_NOTE);
        expect(BD_ROOT, SAMPLED + ", " + NEAR, NO_VALUE, "", sampled);
        EXPECTED.remove(key(BD_ROOT, "deathRate > birthRate"));
        NOTES.remove(key(BD_ROOT, "deathRate > birthRate"));
        String z = "The reference plus log Z, Z the probability that the coalescent completes: the density is not "
                + "divided by Z, as in the class constructed by hand.";
        String rare = "PhyloSpec draws the starting tree from the coalescent, and the simulator of BEAST X gives up "
                + "after 1000 tries where the coalescent seldom completes: no model is built. The cases are told apart "
                + "by the probability that the coalescent completes, and which of them fail is a matter of the seed "
                + "(CODEPhylo/phylospec#236).";
        String unsupported = "PhyloSpec's BEAST X integration has no tile for it.";
        for (String q : List.of("", DATED)) {
            expect(COALESCENT, q, REFERENCE, "", null);
            expect(EXPONENTIAL, q, REFERENCE, "", null);
            expect(EXPONENTIAL_NEG, q, DIFFERS, "", z);
            KNOWN.put(key(EXPONENTIAL_NEG, q), "log Z, Z the probability that the coalescent completes");
            expect(EXPONENTIAL_NEG, key(RARE, q), NO_VALUE, "", rare);
            expect(EXPANSION, q, NO_VALUE, "", "The tile of exponentialPopulationFunction refuses an "
                    + "ancestralPopulationSize, where ExpansionModel of BEAST X, constructed by hand, is the reference "
                    + "(CODEPhylo/phylospec#236).");
            expect(PLATEAU, q, NO_VALUE, "", unsupported);
            expect(PLATEAU_ANCESTRAL, q, NO_VALUE, "", unsupported);
            expect(LOGISTIC, q, REFERENCE, "", "The tile builds a population model of PhyloSpec's own, "
                    + "BeastXLogisticPopulationModel, and not LogisticGrowthModel of BEAST X.");
            expect(SKYLINE_GROUPS, q, REFERENCE, "", null);
            expect(SKYLINE_TIMES, q, REFERENCE, "", null);
            expect(SKYLINE_TIMES, key(AT_CHANGE, q), DIFFERS, "", "One tree, with a coalescence exactly at a change "
                    + "time: BEAST X takes the size on the younger side there and the reference the size on the "
                    + "older side, as in the class constructed by hand.");
            expect(SKYLINE_TIMES, key("one size and no change time", q), NO_VALUE, "",
                    "An empty vector of change times is refused by the type check (CODEPhylo/phylospec#234).");
        }
        expect(SKYLINE_GROUPS, TWO, NO_VALUE, "", "On a tree of two taxa at the present BayesianSkylineLikelihood "
                + "throws an ArrayIndexOutOfBoundsException as it is constructed, as it does constructed by hand.");
        String fossil = "The tile refuses FossilizedBirthDeath: the fossilized birth-death model of BEAST X is "
                + "conditioned on an origin.";
        expect(FOSSIL, "", NO_VALUE, "", fossil);
        expect(FOSSIL_ROOT, "", NO_VALUE, "", fossil);
    }

    /**
     * Dated taxa are listed with their ages: {@code taxa(tree=…)} gives the taxa of a tree at age 0
     * in the BEAST X integration, whatever the ages of its tips (CODEPhylo/phylospec#235).
     */
    @Override
    public String taxa(String newick, String dated) {
        if (dated == null) return PhyloSpecCheck.taxa(newick);
        List<String> taxa = new ArrayList<>();
        for (String taxon : dated.split(", ")) {
            String[] nameAge = taxon.split("=");
            taxa.add("taxon(name=\"" + nameAge[0] + "\", age=" + Double.parseDouble(nameAge[1]) + ")");
        }
        return "Taxa taxa = [" + String.join(", ", taxa) + "]\n";
    }

    @Override
    public String restriction(Map<String, Object> c, Map<String, Object> a) throws Exception {
        String distribution = ((String) c.get("distribution")).replaceAll(".*\\.", "");
        String newick = (String) c.get("newick");
        if (distribution.equals("BirthDeath") && a.containsKey("rootAge")
                && a.get("samplingProbability") instanceof Number p && p.doubleValue() != 1)
            return SAMPLED;
        if (distribution.equals("Coalescent") && a.get("populationSize") instanceof String f
                && f.startsWith("exponentialPopulationFunction") && !f.contains("ancestralPopulationSize")
                && c.get("logNormaliser") instanceof Number z && z.doubleValue() < Math.log(0.001))
            return RARE;
        if (distribution.equals("SkylineCoalescent") && a.containsKey("groupSizes")
                && !a.containsKey("taxa") && newick.split(",").length == 2)
            return TWO;
        if (distribution.equals("SkylineCoalescent") && a.get("changeTimes") instanceof List<?> times) {
            Tree tree = new NewickImporter(newick).importNextTree();
            for (int i = 0; i < tree.getInternalNodeCount(); i++)
                for (Object t : times)
                    if (Math.abs(tree.getNodeHeight(tree.getInternalNode(i)) - ((Number) t).doubleValue()) < 1e-9)
                        return AT_CHANGE;
        }
        return "";
    }

    /**
     * Builds the objects of a script as PhyloSpec's runner does, sets the sampled tree to the tree
     * given, and returns the log-likelihood of the prior PhyloSpec attached to the tree.
     */
    @Override
    public PhyloSpecCheck.Evaluation evaluate(String source, String newick) throws Exception {
        MathUtils.setSeed(12345);
        BeastXState state;
        try {
            // PhyloSpecRunner is in the unnamed package, which a named package cannot import
            Class<?> runner = Class.forName("PhyloSpecRunner");
            state = (BeastXState) runner.getMethod("buildState", String.class)
                    .invoke(runner.getConstructor(String.class).newInstance(source), "phylolean");
        } catch (InvocationTargetException e) {
            if (e.getCause() instanceof Exception cause) throw cause;
            throw e;
        }
        if (state.treeModelsByPhyloSpecName.size() != 1) throw new IllegalStateException("not one tree in the state");
        TreeModel tree = state.treeModelsByPhyloSpecName.get("tree");
        Likelihood prior = state.treePriorDistributions.get(tree);
        if (prior == null) throw new IllegalStateException("no prior on the tree in the model");
        set(tree, newick);
        prior.makeDirty();
        return new PhyloSpecCheck.Evaluation(tree.getExternalNodeCount(), prior.getLogLikelihood(), describe(prior));
    }

    /**
     * Sets a tree model to the tree of a Newick string: the tips stay, each at the age of its taxon,
     * and the internal nodes are joined and dated as in the tree given. A tip of the tree given is
     * at the age of its taxon, within the rounding of a sum of branch lengths.
     */
    static void set(TreeModel model, String newick) throws Exception {
        Tree given = new NewickImporter(newick).importNextTree();
        Map<String, NodeRef> tips = new HashMap<>();
        for (int i = 0; i < model.getExternalNodeCount(); i++)
            tips.put(model.getNodeTaxon(model.getExternalNode(i)).getId(), model.getExternalNode(i));
        if (given.getExternalNodeCount() != tips.size()) throw new IllegalStateException("not the taxa of the tree");
        List<NodeRef> internal = new ArrayList<>();
        for (int i = 0; i < model.getInternalNodeCount(); i++) internal.add(model.getInternalNode(i));
        model.beginTreeEdit();
        for (NodeRef node : internal) {
            // both children are read before either is removed: the tree model keeps a left and a right
            NodeRef left = model.getChild(node, 0), right = model.getChild(node, 1);
            model.removeChild(node, left);
            model.removeChild(node, right);
        }
        Map<NodeRef, NodeRef> image = new HashMap<>();   // a node of the tree given -> its node in the model
        for (int i = 0; i < given.getExternalNodeCount(); i++) {
            NodeRef tip = given.getExternalNode(i);
            NodeRef mine = tips.get(given.getNodeTaxon(tip).getId());
            if (mine == null) throw new IllegalStateException("no taxon " + given.getNodeTaxon(tip).getId());
            if (Math.abs(model.getNodeHeight(mine) - given.getNodeHeight(tip)) > 1e-9)
                throw new IllegalStateException("taxon " + given.getNodeTaxon(tip).getId() + " at age "
                        + model.getNodeHeight(mine) + ", in the tree at " + given.getNodeHeight(tip));
            image.put(tip, mine);
        }
        for (int i = 0; i < given.getInternalNodeCount(); i++) image.put(given.getInternalNode(i), internal.get(i));
        for (int i = 0; i < given.getInternalNodeCount(); i++) {
            NodeRef node = given.getInternalNode(i);
            for (int c = 0; c < given.getChildCount(node); c++)
                model.addChild(image.get(node), image.get(given.getChild(node, c)));
        }
        model.setRoot(image.get(given.getRoot()));
        for (int i = 0; i < given.getInternalNodeCount(); i++) {
            NodeRef node = given.getInternalNode(i);
            model.setNodeHeight(image.get(node), given.getNodeHeight(node));
        }
        model.endTreeEdit();
    }

    /** The class of a likelihood of BEAST X with the classes of the models under it, the tree aside. */
    static String describe(Likelihood likelihood) {
        List<String> models = new ArrayList<>();
        Model model = likelihood.getModel();
        if (model != null) collect(model, models);
        return likelihood.getClass().getName() + (models.isEmpty() ? "" : " [" + String.join(", ", models) + "]");
    }

    private static void collect(Model model, List<String> names) {
        for (int i = 0; i < model.getModelCount(); i++) {
            Model m = model.getModel(i);
            if (m instanceof TreeModel) continue;
            String name = m.getClass().getSimpleName();
            if (!names.contains(name)) names.add(name);
            collect(m, names);
        }
    }
}
