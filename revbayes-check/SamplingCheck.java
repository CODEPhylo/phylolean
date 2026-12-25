import java.io.BufferedReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.TreeMap;

/**
 * Which trees RevBayes' tree moves sample: as {@code SamplingCheck} of beast-check does for BEAST 3.
 *
 * <p>RevBayes stores a first and a second child at each node and writes them in that order. This
 * check runs RevBayes' MCMC on the Yule prior alone ({@code dnBDP} with {@code mu = 0}, given the root
 * age) on 3, 4 and 5 taxa, with the moves {@code mvNarrow} 15, {@code mvNNI} 15, {@code mvFNPR} 3,
 * {@code mvNodeTimeSlideUniform} 30 and {@code mvSubtreeScale} 3, one move an iteration, and counts
 * the stored trees it writes, a stored tree being a topology with its children in their stored order.
 * The topologies have their exact frequencies, {@code 2^(n-1) / (n! prod_v m(v))} with {@code m(v)}
 * the number of nodes at and below the node {@code v}, with or without the root age given; whether the
 * {@code 2^(n-1)} stored orientations of a topology are equally frequent is what is measured. The
 * seeds are fixed.
 *
 * <p>A single source file, run by {@code java revbayes-check/SamplingCheck.java path/to/rb [--strict]
 * [--json report.json] [--steps N] [--build NOTE]}. With {@code --strict} the exit code is 1 when a
 * frequency leaves its exact value, when a stored orientation is not visited, or when the stored
 * orientations have become equally frequent.
 */
public final class SamplingCheck {

    static final int BATCHES = 50, EVERY = 10;

    static boolean moved = false;

    /** The numbers of taxa at which the stored orientations are recorded as unequally frequent: a
     * share of a stored tree in its topology more than 6 standard errors from equal. */
    static final java.util.Set<Integer> UNEQUAL = java.util.Set.of(3, 4, 5);

    static final List<String> REPORT = new ArrayList<>();

    static void fail(String what) {
        moved = true;
        System.out.println("  !! " + what);
    }

    /** The frequency of a key and its standard error, from the batch means. */
    static double[] frequency(long[] counts, double perBatch) {
        if (counts == null) return new double[]{0, 0};
        double m = 0, v = 0;
        for (long c : counts) m += c / perBatch;
        m /= BATCHES;
        for (long c : counts) v += Math.pow(c / perBatch - m, 2);
        return new double[]{m, Math.sqrt(v / (BATCHES - 1) / BATCHES)};
    }

    static boolean near(double[] sampled, double exact) {
        return Math.abs(sampled[0] - exact) <= Math.max(6 * sampled[1], 0.002);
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

    static void yule(String rb, Path work, int n, long chain, long seed) throws Exception {
        List<String> taxa = new ArrayList<>();
        for (int k = 0; k < n; k++) taxa.add("taxon(\"" + (char) ('A' + k) + "\")");
        Path trees = work.resolve("yule" + n + ".trees"), script = work.resolve("yule" + n + ".Rev");
        Files.writeString(script, String.join("\n",
                "seed(" + seed + ")",
                "taxa <- [" + String.join(", ", taxa) + "]",
                "psi ~ dnBDP(lambda=1.0, mu=0.0, rho=1.0, rootAge=1.0, taxa=taxa)",
                "moves = VectorMoves()",
                "moves.append( mvNarrow(psi, weight=15.0) )",
                "moves.append( mvNNI(psi, weight=15.0) )",
                "moves.append( mvFNPR(psi, weight=3.0) )",
                "moves.append( mvNodeTimeSlideUniform(psi, weight=30.0) )",
                "moves.append( mvSubtreeScale(psi, weight=3.0) )",
                "monitors = VectorMonitors()",
                "monitors.append( mnFile(psi, filename=\"" + trees + "\", printgen=" + EVERY + ") )",
                "mymcmc = mcmc(model(psi), monitors, moves, moveschedule=\"single\")",
                "mymcmc.run(generations=" + chain + ")",
                "q()", ""));
        Process p = new ProcessBuilder(rb, script.toString()).redirectErrorStream(true)
                .redirectOutput(work.resolve("yule" + n + ".log").toFile()).start();
        if (p.waitFor() != 0 || !Files.exists(trees)) throw new IllegalStateException("rb failed on " + script);

        // the stored trees written, by batch of the chain: the state at iteration 0 is left out
        Map<String, long[]> stored = new TreeMap<>(), topology = new TreeMap<>();
        long samples = chain / EVERY, i = 0;
        try (BufferedReader in = Files.newBufferedReader(trees)) {
            in.readLine();   // the header
            in.readLine();   // iteration 0
            for (String line; (line = in.readLine()) != null && i < samples; i++) {
                String key = line.substring(line.lastIndexOf('\t') + 1)
                        .replaceAll("\\[[^\\]]*\\]", "").replaceAll(":[0-9.eE+-]+", "").replace(";", "");
                int b = (int) (i * BATCHES / samples);
                stored.computeIfAbsent(key, k -> new long[BATCHES])[b]++;
                topology.computeIfAbsent(sorted(key, new int[]{0}), k -> new long[BATCHES])[b]++;
            }
        }
        if (i != samples) throw new IllegalStateException("rb wrote " + i + " trees, not " + samples);
        Files.delete(trees);
        double perBatch = (double) samples / BATCHES;

        int fibre = 1 << (n - 1);
        double worst = 0, lo = Double.MAX_VALUE, hi = 0, total = 0, z = 0, cherryFirst = 0;
        System.out.println("\nYule on " + n + " taxa, " + chain + " steps, seed " + seed);
        for (var e : topology.entrySet()) {
            double[] f = frequency(e.getValue(), perBatch);
            double exact = yuleTopology(e.getKey(), n);
            total += exact;
            worst = Math.max(worst, Math.abs(f[0] - exact));
            if (!near(f, exact))
                fail(String.format(Locale.ROOT, "topology %s: sampled %.5f (se %.5f), exact %.5f", e.getKey(), f[0], f[1], exact));
        }
        if (Math.abs(total - 1) > 1e-9) fail("topologies not visited: those visited have total probability " + total);
        // the share of a stored tree in its topology, times 2^(n-1): 1 when orientations are equally frequent
        Map<String, double[]> shown = new TreeMap<>();
        for (var e : stored.entrySet()) {
            double[] f = frequency(e.getValue(), perBatch);
            double scale = fibre / frequency(topology.get(sorted(e.getKey(), new int[]{0})), perBatch)[0], share = f[0] * scale;
            // how far the share is from 1, in its standard errors
            if (f[1] > 0) z = Math.max(z, Math.abs(share - 1) / (f[1] * scale));
            lo = Math.min(lo, share);
            hi = Math.max(hi, share);
            if (n == 3) {
                shown.put(e.getKey(), f);
                if (e.getKey().startsWith("((")) cherryFirst += f[0];
            }
        }
        int storedAll = topology.size() * fibre;
        System.out.printf(Locale.ROOT, "  topologies: %d, largest difference of a frequency from its exact value %.5f%n",
                topology.size(), worst);
        System.out.printf(Locale.ROOT, "  stored trees visited: %d of %d%n", stored.size(), storedAll);
        System.out.printf(Locale.ROOT, "  frequency of a stored tree over that of its topology, times 2^(n-1): %.3f to %.3f "
                + "(1 if the orientations were equally frequent); the furthest from 1 is %.1f standard errors away%n",
                lo, hi, z);
        shown.forEach((k, f) -> System.out.printf(Locale.ROOT, "    %-12s %.5f (se %.5f)%n", k, f[0], f[1]));
        if (n == 3) System.out.printf(Locale.ROOT, "  the cherry is the first child of the root %.1f%% of the time%n", 100 * cherryFirst);
        if (stored.size() < storedAll) fail("a stored orientation is not visited");
        if (UNEQUAL.contains(n) && z < 6) fail("the stored orientations have become equally frequent: recorded as not");
        REPORT.add(String.format(Locale.ROOT, "{\"taxa\": %d, \"steps\": %d, \"topologies\": %d, \"topologyWorst\": %.5f, "
                + "\"stored\": %d, \"storedVisited\": %d, \"shareMin\": %.3f, \"shareMax\": %.3f, \"shareZ\": %.1f%s}",
                n, chain, topology.size(), worst, storedAll, stored.size(), lo, hi, z,
                n == 3 ? String.format(Locale.ROOT, ", \"cherryFirst\": %.4f", cherryFirst) : ""));
    }

    static String quote(String s) {
        return "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\"";
    }

    public static void main(String[] args) throws Exception {
        List<String> a = List.of(args);
        if (a.isEmpty()) {
            System.err.println("usage: SamplingCheck.java path/to/rb [--strict] [--json report.json] [--steps N] [--build NOTE]");
            System.exit(2);
        }
        boolean strict = a.contains("--strict");
        long steps = a.contains("--steps") ? Long.parseLong(a.get(a.indexOf("--steps") + 1)) : 5_000_000L;
        Path work = Files.createTempDirectory("revbayes-sampling-");
        for (int n = 3; n <= 5; n++) yule(a.get(0), work, n, steps, 10 + n);
        Process v = new ProcessBuilder(a.get(0), "--version").redirectErrorStream(true).start();
        String version = new String(v.getInputStream().readAllBytes()).strip().lines().findFirst().orElse("");
        if (a.contains("--build")) version += " (" + a.get(a.indexOf("--build") + 1) + ")";
        if (a.contains("--json"))
            Files.writeString(Path.of(a.get(a.indexOf("--json") + 1)), "{\"engine\": \"RevBayes\", \"version\": "
                    + quote(version) + ", \"date\": " + quote(java.time.LocalDate.now().toString())
                    + ",\n \"runs\": [\n  " + String.join(",\n  ", REPORT) + "]}\n");
        if (moved) System.out.println("\nThe sampler is not in its recorded state.");
        System.exit(strict && moved ? 1 : 0);
    }
}
