package phylolean;

import beast.base.evolution.operator.Exchange;
import beast.base.evolution.operator.WilsonBalding;
import beast.base.evolution.operator.kernel.BactrianNodeOperator;
import beast.base.evolution.operator.kernel.BactrianSubtreeScale;
import beast.base.evolution.tree.Node;
import beast.base.evolution.tree.Tree;
import beast.base.evolution.tree.TreeParser;
import beast.base.inference.Distribution;
import beast.base.inference.Logger;
import beast.base.inference.MCMC;
import beast.base.inference.Operator;
import beast.base.inference.State;
import beast.base.spec.domain.NonNegativeReal;
import beast.base.spec.domain.PositiveReal;
import beast.base.spec.domain.UnitInterval;
import beast.base.spec.evolution.operator.ScaleTreeOperator;
import beast.base.spec.evolution.operator.UpDownOperator;
import beast.base.spec.evolution.speciation.YuleModel;
import beast.base.spec.inference.parameter.RealScalarParam;
import beast.base.util.Randomizer;
import sa.evolution.operators.LeafToSampledAncestorJump;
import sa.evolution.operators.SAExchange;
import sa.evolution.operators.SAScaleOperator;
import sa.evolution.operators.SAUniform;
import sa.evolution.operators.SAWilsonBalding;
import sa.evolution.speciation.SABirthDeathModel;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.TreeMap;
import java.util.function.DoubleUnaryOperator;

/**
 * Which trees BEAST 3's tree moves sample: the reason the reference log-densities are on labelled
 * unoriented trees.
 *
 * <p>BEAST stores a left and a right child at each node. This check runs BEAST's MCMC on a tree prior
 * alone, with the tree operators and weights of the BEAUti templates, and counts the stored trees it
 * visits, a stored tree being a topology with its children in their stored order.
 *
 * <ul>
 * <li>Yule on 3, 4 and 5 taxa, the operators of the Standard template. The topologies have their
 * exact frequencies, {@code 2^(n-1) / (n! prod_v m(v))} with {@code m(v)} the number of nodes at and
 * below the node {@code v}. The {@code 2^(n-1)} stored orientations of a topology are not equally
 * frequent: {@code TreeOperator.replace} removes a child and appends the replacement, so a subtree
 * that is moved becomes the right child.</li>
 * <li>The fossilized birth-death prior given the origin on three taxa at the ages 0, 1 and 2, the
 * operators of the sampled-ancestors template, the rates fixed. The frequency of each topology, a
 * sampled ancestor being part of it, is the integral of {@code SABirthDeathModel}'s density over the
 * heights, the tree taken unoriented: not that integral times {@code 2^k} or {@code 2^-k}, {@code k}
 * the number of sampled ancestors.</li>
 * </ul>
 *
 * <p>So the moves are correct on unoriented trees and on those only, and a tree prior has to
 * integrate to one over them. The seeds are fixed, so a run gives the same numbers again.
 *
 * <p>Usage: {@code SamplingCheck [--strict] [--json report.json] [--steps N]}. With {@code --strict}
 * the exit code is 1 when a frequency leaves its exact value, when a stored orientation is not
 * visited, or when the stored orientations have become equally frequent.
 */
public final class SamplingCheck {

    static final int BATCHES = 50, EVERY = 10;

    /** Counts of the trees visited, by batch of the chain: stored, and with the children sorted. */
    static final class Tally extends Logger {
        Tree tree;
        long chain;
        final Map<String, long[]> stored = new TreeMap<>(), topology = new TreeMap<>();

        @Override public void initAndValidate() { }
        @Override public void init() { }
        @Override public void close() { }
        @Override public void log(long sample) {
            if (sample % EVERY != 0 || sample == 0) return;
            int b = (int) Math.min(BATCHES - 1, (sample - 1) * BATCHES / chain);
            Node root = tree.getRoot();
            stored.computeIfAbsent(key(root, true), k -> new long[BATCHES])[b]++;
            topology.computeIfAbsent(key(root, false), k -> new long[BATCHES])[b]++;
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

    static boolean isAncestor(Node leaf) {
        return leaf.isLeaf() && !leaf.isRoot() && leaf.getParent().getHeight() == leaf.getHeight();
    }

    /** A tree without its heights: as stored, left child first, or with the children sorted. A
     * sampled ancestor a above the subtree s is {@code a^s}; stored, it is the child marked *. */
    static String key(Node n, boolean stored) {
        if (n.isLeaf()) return n.getID();
        Node l = n.getLeft(), r = n.getRight();
        String a = key(l, stored), b = key(r, stored);
        if (isAncestor(l) || isAncestor(r)) {
            if (stored) return "(" + a + (isAncestor(l) ? "*" : "") + "," + b + (isAncestor(r) ? "*" : "") + ")";
            return isAncestor(l) ? a + "^" + b : b + "^" + a;
        }
        if (!stored && a.compareTo(b) > 0) { String t = a; a = b; b = t; }
        return "(" + a + "," + b + ")";
    }

    static Tally run(Tree tree, Distribution prior, List<Operator> operators, long chain, long seed) throws Exception {
        Randomizer.setSeed(seed);
        State state = new State();
        state.initByName("stateNode", tree);
        Tally tally = new Tally();
        tally.tree = tree;
        tally.chain = chain;
        List<Object> in = new ArrayList<>(List.of("chainLength", chain, "state", state, "distribution", prior,
                "logger", tally));
        for (Operator o : operators) { in.add("operator"); in.add(o); }
        MCMC mcmc = new MCMC();
        mcmc.initByName(in.toArray());
        // BEAST writes its state at the end of a run: to a temporary file
        Path stateFile = Files.createTempFile("sampling-check", ".state");
        mcmc.setStateFile(stateFile.toString(), false);
        mcmc.run();
        Files.deleteIfExists(stateFile);
        return tally;
    }

    static Operator op(Operator o, Object... in) { o.initByName(in); return o; }

    static RealScalarParam<PositiveReal> pos(double x) { return new RealScalarParam<>(x, PositiveReal.INSTANCE); }

    static boolean moved = false;
    static final List<String> REPORT = new ArrayList<>();

    static void fail(String what) {
        moved = true;
        System.out.println("  !! " + what);
    }

    static boolean near(double[] sampled, double exact) {
        return Math.abs(sampled[0] - exact) <= Math.max(6 * sampled[1], 0.002);
    }

    // ---- Yule, the tree operators of the Standard template of BEAUti ----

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

    static void yule(int n, long chain, long seed) throws Exception {
        String newick = "A:1";
        for (int k = 1; k < n; k++) newick = "(" + newick + "," + (char) ('A' + k) + ":" + k + "):1";
        Tree tree = new TreeParser(newick.substring(0, newick.length() - 2) + ";", false);
        YuleModel prior = new YuleModel();
        prior.initByName("tree", tree, "birthDiffRate", pos(1.0));
        List<Operator> ops = List.of(
                op(new ScaleTreeOperator(), "tree", tree, "rootOnly", true, "scaleFactor", 0.1, "weight", 3.0),
                op(new BactrianNodeOperator(), "tree", tree, "weight", 30.0),
                op(new BactrianSubtreeScale(), "tree", tree, "weight", 15.0),
                op(new Exchange(), "tree", tree, "weight", 15.0),
                op(new Exchange(), "tree", tree, "isNarrow", false, "weight", 3.0),
                op(new WilsonBalding(), "tree", tree, "weight", 3.0),
                op(new UpDownOperator(), "up", tree, "scaleFactor", 0.1, "weight", 4.0));
        Tally t = run(tree, prior, ops, chain, seed);

        int fibre = 1 << (n - 1);
        double worst = 0, lo = Double.MAX_VALUE, hi = 0, total = 0, z = 0, cherryFirst = 0;
        System.out.println("\nYule on " + n + " taxa, the tree operators of BEAUti's Standard template, "
                + chain + " steps, seed " + seed);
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
            String topology = key(new TreeParser(e.getKey() + ";", false).getRoot(), false);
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
                + "(1 if the orientations were equally frequent)%n", lo, hi);
        byTopology.forEach((k, f) -> System.out.printf(Locale.ROOT, "    %-12s %.5f (se %.5f)%n", k, f[0], f[1]));
        if (t.stored.size() < storedAll) fail("a stored orientation is not visited");
        if (hi / lo < 1.5) fail("the stored orientations have become equally frequent: recorded as not");
        REPORT.add(String.format(Locale.ROOT, "{\"taxa\": %d, \"steps\": %d, \"topologies\": %d, \"topologyWorst\": %.5f, "
                + "\"stored\": %d, \"storedVisited\": %d, \"shareMin\": %.3f, \"shareMax\": %.3f, \"shareZ\": %.1f%s}",
                n, chain, t.topology.size(), worst, storedAll, t.stored.size(), lo, hi, z,
                n == 3 ? String.format(Locale.ROOT, ", \"cherryFirst\": %.4f", cherryFirst) : ""));
    }

    // ---- the fossilized birth-death prior given the origin: A at 0, B at 1, C at 2 ----

    static final double LAMBDA = 1.0, MU = 0.5, PSI = 0.7, RHO = 0.6, ORIGIN = 4.0;

    static SABirthDeathModel fbd(Tree tree) {
        SABirthDeathModel m = new SABirthDeathModel();
        m.initByName("tree", tree, "birthRate", pos(LAMBDA),
                "deathRate", new RealScalarParam<>(MU, NonNegativeReal.INSTANCE),
                "samplingRate", new RealScalarParam<>(PSI, NonNegativeReal.INSTANCE),
                "removalProbability", new RealScalarParam<>(0.0, UnitInterval.INSTANCE),
                "rho", new RealScalarParam<>(RHO, UnitInterval.INSTANCE),
                "conditionOnSampling", true, "conditionOnRhoSampling", false, "conditionOnRoot", false,
                "origin", pos(ORIGIN));
        return m;
    }

    /** A subtree: its height and its Newick text. */
    record Sub(double h, String s) { }

    static final Sub A = new Sub(0, "A"), B = new Sub(1, "B"), C = new Sub(2, "C");

    static Sub join(double h, Sub l, Sub r) {
        return new Sub(h, "(" + l.s + ":" + (h - l.h) + "," + r.s + ":" + (h - r.h) + ")");
    }

    /** The sampled ancestor a on the branch above the subtree below: a leaf on a branch of length 0. */
    static Sub above(Sub a, Sub below) { return join(a.h, below, a); }

    static double density(Sub tree) {
        double logP = fbd(new TreeParser(tree.s, false)).calculateLogP();
        return Double.isFinite(logP) ? Math.exp(logP) : 0;
    }

    static final double[] NODE = new double[48], WEIGHT = new double[48];

    static {   // Gauss-Legendre on (0, 1)
        int m = NODE.length;
        for (int i = 0; i < m; i++) {
            double x = Math.cos(Math.PI * (i + 0.75) / (m + 0.5)), dp = 0;
            for (int it = 0; it < 100; it++) {
                double p0 = 1, p1 = x;
                for (int k = 2; k <= m; k++) { double p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; }
                dp = m * (x * p1 - p0) / (x * x - 1);
                double dx = p1 / dp;
                x -= dx;
                if (Math.abs(dx) < 1e-15) break;
            }
            NODE[i] = (x + 1) / 2;
            WEIGHT[i] = 1 / ((1 - x * x) * dp * dp);
        }
    }

    static double integral(double lo, double hi, DoubleUnaryOperator f) {
        double s = 0;
        for (int i = 0; i < NODE.length; i++) s += WEIGHT[i] * f.applyAsDouble(lo + (hi - lo) * NODE[i]);
        return s * (hi - lo);
    }

    static void fossilized(long chain, long seed) throws Exception {
        double T = ORIGIN;
        // the integral of SABirthDeathModel's density over the heights, for each unoriented topology
        Map<String, Double> mass = new TreeMap<>();
        mass.put("((A,B),C)", integral(1, 2, x -> integral(2, T, y -> density(join(y, join(x, A, B), C))))
                + integral(2, T, x -> integral(x, T, y -> density(join(y, join(x, A, B), C)))));
        mass.put("((A,C),B)", integral(2, T, x -> integral(x, T, y -> density(join(y, join(x, A, C), B)))));
        mass.put("((B,C),A)", integral(2, T, x -> integral(x, T, y -> density(join(y, join(x, B, C), A)))));
        mass.put("(B^A,C)", integral(2, T, x -> density(join(x, above(B, A), C))));
        mass.put("C^(A,B)", integral(1, 2, x -> density(above(C, join(x, A, B)))));
        mass.put("(B,C^A)", integral(2, T, x -> density(join(x, above(C, A), B))));
        mass.put("(A,C^B)", integral(2, T, x -> density(join(x, A, above(C, B)))));
        mass.put("C^B^A", density(above(C, above(B, A))));

        Tree tree = new TreeParser(join(3.5, join(3, A, B), C).s, false);
        List<Operator> ops = List.of(
                op(new LeafToSampledAncestorJump(), "tree", tree, "weight", 10.0),
                op(new SAWilsonBalding(), "tree", tree, "weight", 10.0),
                op(new SAExchange(), "tree", tree, "isNarrow", false, "weight", 10.0),
                op(new SAExchange(), "tree", tree, "weight", 10.0),
                op(new SAUniform(), "tree", tree, "weight", 20.0),
                op(new SAScaleOperator(), "tree", tree, "scaleFactor", 0.95, "weight", 1.0, "rootOnly", true),
                op(new SAScaleOperator(), "tree", tree, "scaleFactor", 0.95, "weight", 3.0));
        Tally t = run(tree, fbd(tree), ops, chain, seed);

        System.out.println("\nFossilized birth-death given the origin " + T + ", A at 0, B at 1, C at 2, the tree operators "
                + "of the sampled-ancestors template, " + chain + " steps, seed " + seed);
        for (String k : t.topology.keySet()) if (!mass.containsKey(k)) fail("a topology that is not expected: " + k);
        // the density on unoriented trees times 2^(c k), k the number of sampled ancestors: c = 0, -1, 1
        int[] powers = {0, -1, 1};
        double[][] byK = new double[4][3];
        double[] worst = new double[3];
        double[] z = new double[3];
        for (var e : mass.entrySet())
            for (int c = 0; c < 3; c++) z[c] += e.getValue() * Math.pow(2, powers[c] * ancestors(e.getKey()));
        System.out.printf("  %-10s %-18s %-10s %-12s %-12s%n", "topology", "sampled (se)", "density", "x 2^-k", "x 2^k");
        for (var e : mass.entrySet()) {
            int k = ancestors(e.getKey());
            double[] f = t.frequency(t.topology.get(e.getKey()));
            double[] target = new double[3];
            for (int c = 0; c < 3; c++) {
                target[c] = e.getValue() * Math.pow(2, powers[c] * k) / z[c];
                byK[c + 1][k] += target[c];
                worst[c] = Math.max(worst[c], Math.abs(f[0] - target[c]));
            }
            byK[0][k] += f[0];
            System.out.printf(Locale.ROOT, "  %-10s %.5f (%.5f)  %.5f    %.5f      %.5f%n", e.getKey(), f[0], f[1],
                    target[0], target[1], target[2]);
            if (!near(f, target[0]))
                fail(String.format(Locale.ROOT, "topology %s: sampled %.5f (se %.5f), from the density %.5f",
                        e.getKey(), f[0], f[1], target[0]));
        }
        List<String> rows = new ArrayList<>();
        for (int k = 0; k < 3; k++) {
            System.out.printf(Locale.ROOT, "  k = %d      %.5f            %.5f    %.5f      %.5f%n", k, byK[0][k], byK[1][k],
                    byK[2][k], byK[3][k]);
            rows.add(String.format(Locale.ROOT, "{\"k\": %d, \"sampled\": %.4f, \"density\": %.4f, \"half\": %.4f, "
                    + "\"double\": %.4f}", k, byK[0][k], byK[1][k], byK[2][k], byK[3][k]));
        }
        System.out.printf(Locale.ROOT, "  stored trees visited: %d of %d%n", t.stored.size(), 4 * mass.size());
        if (worst[1] < 0.05 || worst[2] < 0.05) fail("the frequencies no longer tell the density from its multiples by 2^k");
        REPORT.add(String.format(Locale.ROOT, "{\"fossilized\": true, \"steps\": %d, \"topologies\": %d, "
                + "\"topologyWorst\": %.5f, \"stored\": %d, \"storedVisited\": %d, \"byAncestors\": [%s]}",
                chain, mass.size(), worst[0], 4 * mass.size(), t.stored.size(), String.join(", ", rows)));
    }

    static int ancestors(String topology) {
        return (int) topology.chars().filter(c -> c == '^').count();
    }

    public static void main(String[] args) throws Exception {
        List<String> a = List.of(args);
        boolean strict = a.contains("--strict");
        long steps = a.contains("--steps") ? Long.parseLong(a.get(a.indexOf("--steps") + 1)) : 20_000_000L;
        beast.base.core.Log.setLevel(beast.base.core.Log.Level.error);
        for (int n = 3; n <= 5; n++) yule(n, steps, 10 + n);
        fossilized(steps, 7);
        if (a.contains("--json"))
            Files.writeString(Path.of(a.get(a.indexOf("--json") + 1)), "{\"engine\": \"BEAST 3\", \"version\": "
                    + BeastCheck.quote(System.getProperty("beast.version", "") + ", sampled-ancestors "
                            + System.getProperty("sampled-ancestors.version", ""))
                    + ", \"date\": " + BeastCheck.quote(java.time.LocalDate.now().toString())
                    + ",\n \"runs\": [\n  " + String.join(",\n  ", REPORT) + "]}\n");
        if (moved) System.out.println("\nThe sampler is not in its recorded state.");
        System.exit(strict && moved ? 1 : 0);
    }
}
