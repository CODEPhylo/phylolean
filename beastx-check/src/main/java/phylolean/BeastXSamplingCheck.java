package phylolean;

import dr.evolution.tree.NodeRef;
import dr.evomodel.operators.ExchangeOperator;
import dr.evomodel.operators.SubtreeSlideOperator;
import dr.evomodel.operators.WilsonBalding;
import dr.evomodel.speciation.Gernhard08BirthDeathModel;
import dr.evomodel.speciation.SpeciationLikelihood;
import dr.evomodel.tree.DefaultTreeModel;
import dr.evomodel.tree.TreeModel;
import dr.inference.loggers.Logger;
import dr.inference.mcmc.MCMC;
import dr.inference.operators.AdaptationMode;
import dr.inference.operators.MCMCOperator;
import dr.inference.operators.ScaleOperator;
import dr.inference.operators.UniformOperator;
import dr.math.MathUtils;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.TreeMap;

/**
 * Which trees BEAST X's tree moves sample: as {@code SamplingCheck} of beast-check does for BEAST 3.
 *
 * <p>BEAST X stores a first and a second child at each node. This check runs BEAST X's MCMC on the
 * Yule prior alone on 3, 4 and 5 taxa, with the tree operators and weights that BEAUti writes
 * (subtreeSlide 30, narrowExchange 30, wideExchange 3, wilsonBalding 3, a scale of the root height 3,
 * a uniform move of the internal node heights 30), and counts the stored trees it visits, a stored
 * tree being a topology with its children in their stored order. The topologies have their exact
 * frequencies, {@code 2^(n-1) / (n! prod_v m(v))} with {@code m(v)} the number of nodes at and below
 * the node {@code v}; whether the {@code 2^(n-1)} stored orientations of a topology are equally
 * frequent is what is measured. The seeds are fixed, so a run gives the same numbers again.
 *
 * <p>Usage: {@code BeastXSamplingCheck [--strict] [--json report.json] [--steps N]}. With
 * {@code --strict} the exit code is 1 when a frequency leaves its exact value, when a stored
 * orientation is not visited, or when the stored orientations have become equally frequent.
 */
public final class BeastXSamplingCheck {

    static final int BATCHES = 50, EVERY = 10;

    static boolean moved = false;

    /** The numbers of taxa at which the stored orientations are recorded as unequally frequent: a
     * share of a stored tree in its topology more than 6 standard errors from equal. On 5 taxa the
     * shares are within 0.85 to 1.15 and 20 million steps do not tell them from equal. */
    static final java.util.Set<Integer> UNEQUAL = java.util.Set.of(3, 4);

    /** Counts of the trees visited, by batch of the chain: stored, and with the children sorted. */
    static final class Tally implements Logger {
        final TreeModel tree;
        final long chain;
        final Map<String, long[]> stored = new TreeMap<>(), topology = new TreeMap<>();

        Tally(TreeModel tree, long chain) { this.tree = tree; this.chain = chain; }

        @Override public void startLogging() { }
        @Override public void stopLogging() { }
        @Override public void log(long sample) {
            if (sample % EVERY != 0 || sample == 0) return;
            int b = (int) Math.min(BATCHES - 1, (sample - 1) * BATCHES / chain);
            stored.computeIfAbsent(key(tree, tree.getRoot(), true), k -> new long[BATCHES])[b]++;
            topology.computeIfAbsent(key(tree, tree.getRoot(), false), k -> new long[BATCHES])[b]++;
        }

        /** The frequency of a key and its standard error, from the batch means. */
        double[] frequency(long[] counts) {
            if (counts == null) return new double[]{0, 0};
            double perBatch = (double) chain / EVERY / BATCHES, m = 0, v = 0;
            for (long c : counts) m += c / perBatch;
            m /= BATCHES;
            for (long c : counts) v += Math.pow(c / perBatch - m, 2);
            return new double[]{m, Math.sqrt(v / (BATCHES - 1) / BATCHES)};
        }
    }

    /** A tree without its heights: as stored, first child first, or with the children sorted. */
    static String key(TreeModel tree, NodeRef n, boolean stored) {
        if (tree.isExternal(n)) return tree.getNodeTaxon(n).getId();
        String a = key(tree, tree.getChild(n, 0), stored), b = key(tree, tree.getChild(n, 1), stored);
        if (!stored && a.compareTo(b) > 0) { String t = a; a = b; b = t; }
        return "(" + a + "," + b + ")";
    }

    /** A stored key with the children sorted. */
    static String sorted(String s, int[] i) {
        if (s.charAt(i[0]) != '(') {
            int from = i[0];
            while (i[0] < s.length() && ",()".indexOf(s.charAt(i[0])) < 0) i[0]++;
            return s.substring(from, i[0]);
        }
        i[0]++;
        String a = sorted(s, i);
        i[0]++;
        String b = sorted(s, i);
        i[0]++;
        return a.compareTo(b) > 0 ? "(" + b + "," + a + ")" : "(" + a + "," + b + ")";
    }

    static final List<String> REPORT = new ArrayList<>();

    static void fail(String what) {
        moved = true;
        System.out.println("  !! " + what);
    }

    static boolean near(double[] sampled, double exact) {
        return Math.abs(sampled[0] - exact) <= Math.max(6 * sampled[1], 0.002);
    }

    /** The number of nodes at and below the node whose key starts at s[i[0]], multiplied into m[0]. */
    static int nodes(String s, int[] i, double[] m) {
        if (s.charAt(i[0]) != '(') {
            while (i[0] < s.length() && ",()".indexOf(s.charAt(i[0])) < 0) i[0]++;
            return 0;
        }
        i[0]++;
        int l = nodes(s, i, m);
        i[0]++;
        int r = nodes(s, i, m);
        i[0]++;
        m[0] *= l + r + 1;
        return l + r + 1;
    }

    /** The probability of a labelled unoriented topology on n taxa under Yule: its share of the
     * n! (n-1)! / 2^(n-1) ranked trees, each as likely as another. */
    static double yuleTopology(String topology, int n) {
        double[] m = {1};
        nodes(topology, new int[]{0}, m);
        double p = Math.pow(2, n - 1) / m[0];
        for (int k = 2; k <= n; k++) p /= k;
        return p;
    }

    static MCMCOperator weight(MCMCOperator o, double w) { o.setWeight(w); return o; }

    static void yule(int n, long chain, long seed) throws Exception {
        String newick = "A:1";
        for (int k = 1; k < n; k++) newick = "(" + newick + "," + (char) ('A' + k) + ":" + k + "):1";
        DefaultTreeModel tree = new DefaultTreeModel(BeastXCheck.tree(newick.substring(0, newick.length() - 2) + ";"));
        SpeciationLikelihood prior = new SpeciationLikelihood(tree, new Gernhard08BirthDeathModel(
                BeastXCheck.p(1.0), null, null, Gernhard08BirthDeathModel.TreeType.UNSCALED, BeastXCheck.U), "yule");
        MCMCOperator[] ops = {
                new SubtreeSlideOperator(tree, 30.0, 1.0, true, false, false, false, AdaptationMode.ADAPTATION_OFF, 0.234),
                new ExchangeOperator(ExchangeOperator.NARROW, tree, 30.0),
                new ExchangeOperator(ExchangeOperator.WIDE, tree, 3.0),
                new WilsonBalding(tree, 3.0),
                weight(new ScaleOperator(tree.getRootHeightParameter(), 0.75), 3.0),
                new UniformOperator(tree.createNodeHeightsParameter(false, true, false), 30.0)};
        MathUtils.setSeed(seed);
        Tally t = new Tally(tree, chain);
        MCMC mcmc = new MCMC("sampling");
        mcmc.setShowOperatorAnalysis(false);
        mcmc.init(chain, prior, ops, new Logger[]{t});
        mcmc.run();

        int fibre = 1 << (n - 1);
        double worst = 0, lo = Double.MAX_VALUE, hi = 0, total = 0, z = 0, cherryFirst = 0;
        System.out.println("\nYule on " + n + " taxa, the tree operators BEAUti writes, " + chain + " steps, seed " + seed);
        for (var e : t.topology.entrySet()) {
            double[] f = t.frequency(e.getValue());
            double exact = yuleTopology(e.getKey(), n);
            total += exact;
            worst = Math.max(worst, Math.abs(f[0] - exact));
            if (!near(f, exact))
                fail(String.format(Locale.ROOT, "topology %s: sampled %.5f (se %.5f), exact %.5f", e.getKey(), f[0], f[1], exact));
        }
        if (Math.abs(total - 1) > 1e-9) fail("topologies not visited: those visited have total probability " + total);
        // the share of a stored tree in its topology, times 2^(n-1): 1 when orientations are equally frequent
        Map<String, double[]> byTopology = new TreeMap<>();
        for (var e : t.stored.entrySet()) {
            String topology = sorted(e.getKey(), new int[]{0});
            double[] f = t.frequency(e.getValue());
            double scale = fibre / t.frequency(t.topology.get(topology))[0], share = f[0] * scale;
            // how far the share is from 1, in its standard errors
            if (f[1] > 0) z = Math.max(z, Math.abs(share - 1) / (f[1] * scale));
            lo = Math.min(lo, share);
            hi = Math.max(hi, share);
            if (n == 3) {
                byTopology.put(e.getKey(), f);
                if (e.getKey().startsWith("((")) cherryFirst += f[0];
            }
        }
        int storedAll = t.topology.size() * fibre;
        System.out.printf(Locale.ROOT, "  topologies: %d, largest difference of a frequency from its exact value %.5f%n",
                t.topology.size(), worst);
        System.out.printf(Locale.ROOT, "  stored trees visited: %d of %d%n", t.stored.size(), storedAll);
        System.out.printf(Locale.ROOT, "  frequency of a stored tree over that of its topology, times 2^(n-1): %.3f to %.3f "
                + "(1 if the orientations were equally frequent); the furthest from 1 is %.1f standard errors away%n",
                lo, hi, z);
        byTopology.forEach((k, f) -> System.out.printf(Locale.ROOT, "    %-12s %.5f (se %.5f)%n", k, f[0], f[1]));
        if (n == 3) System.out.printf(Locale.ROOT, "  the cherry is the first child of the root %.1f%% of the time%n", 100 * cherryFirst);
        if (t.stored.size() < storedAll) fail("a stored orientation is not visited");
        if (UNEQUAL.contains(n) && z < 6) fail("the stored orientations have become equally frequent: recorded as not");
        REPORT.add(String.format(Locale.ROOT, "{\"taxa\": %d, \"steps\": %d, \"topologies\": %d, \"topologyWorst\": %.5f, "
                + "\"stored\": %d, \"storedVisited\": %d, \"shareMin\": %.3f, \"shareMax\": %.3f, \"shareZ\": %.1f%s}",
                n, chain, t.topology.size(), worst, storedAll, t.stored.size(), lo, hi, z,
                n == 3 ? String.format(Locale.ROOT, ", \"cherryFirst\": %.4f", cherryFirst) : ""));
    }

    public static void main(String[] args) throws Exception {
        List<String> a = List.of(args);
        boolean strict = a.contains("--strict");
        long steps = a.contains("--steps") ? Long.parseLong(a.get(a.indexOf("--steps") + 1)) : 20_000_000L;
        java.util.logging.LogManager.getLogManager().reset();
        for (int n = 3; n <= 5; n++) yule(n, steps, 10 + n);
        if (a.contains("--json"))
            Files.writeString(Path.of(a.get(a.indexOf("--json") + 1)), "{\"engine\": \"BEAST X\", \"version\": "
                    + BeastXCheck.quote(System.getProperty("beastx.version", ""))
                    + ", \"date\": " + BeastXCheck.quote(java.time.LocalDate.now().toString())
                    + ",\n \"runs\": [\n  " + String.join(",\n  ", REPORT) + "]}\n");
        if (moved) System.out.println("\nThe sampler is not in its recorded state.");
        System.exit(strict && moved ? 1 : 0);
    }
}
