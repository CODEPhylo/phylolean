package phylolean;

import beast.base.evolution.alignment.Alignment;
import beast.base.evolution.alignment.Sequence;
import beast.base.evolution.tree.Tree;
import beast.base.evolution.tree.TreeParser;
import beast.base.spec.domain.PositiveReal;
import beast.base.spec.evolution.likelihood.TreeLikelihood;
import beast.base.spec.evolution.sitemodel.SiteModel;
import beast.base.spec.evolution.substitutionmodel.Frequencies;
import beast.base.spec.evolution.substitutionmodel.HKY;
import beast.base.spec.inference.parameter.RealScalarParam;
import beast.base.spec.inference.parameter.SimplexParam;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * BEAST 3's tree likelihood against the reference log-likelihoods of PhyloLean: the cases of
 * {@code lake exe phylospec-ref} whose distribution is PhyloCTMC, each a tree, an alignment and a
 * rate matrix.
 *
 * <pre>
 *   mvn -q compile exec:java -Dexec.mainClass=phylolean.LikelihoodCheck -Dexec.args="ref.json [--strict] [--json report.json]"
 * </pre>
 *
 * A family of cases is the reference when every case agrees to {@link #TOL}. With {@code --strict}
 * the run fails when a family is not, when a case throws, and when a family named in
 * {@link #FAMILIES} has no case compared.
 *
 * <p>The rate matrix of the reference is {@code mu (Pi - I)}, the equal-input (F81) matrix, at any
 * {@code mu}. BEAST scales a rate matrix to one expected substitution per unit of time, so the
 * matrix is given as HKY with kappa = 1 and the frequencies, and the site model is given the
 * mutation rate {@code mu (1 - sum pi^2)}, the expected rate of {@code mu (Pi - I)}.
 *
 * <p>Each case is computed twice, as two families: with BEAST's likelihood core in Java
 * (the system property java.only) and in the BEAGLE library, which TreeLikelihood takes when
 * libhmsbeagle is on java.library.path. Without the library the second family has no case, which
 * fails a run with {@code --strict}.
 */
public class LikelihoodCheck {
    static final double TOL = 1e-9;
    static final String F81 = "PhyloCTMC(tree, f81) vs TreeLikelihood(HKY, kappa = 1), Java core";
    static final String F81_BEAGLE = "PhyloCTMC(tree, f81) vs TreeLikelihood(HKY, kappa = 1), BEAGLE";
    static final String NOTE = "";
    static final List<String> FAMILIES = List.of(F81, F81_BEAGLE);

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: LikelihoodCheck reference-densities.json [--strict] [--json report.json]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(1, args.length);
        boolean strict = options.contains("--strict");
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        Object json = new BeastCheck.Json(Files.readString(Path.of(args[0]))).value();
        Map<String, double[]> worst = new LinkedHashMap<>();    // family -> {cases, worst difference}
        Map<String, Integer> skipped = new LinkedHashMap<>();
        List<String> errors = new ArrayList<>();
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            if (!((String) c.get("distribution")).endsWith(".PhyloCTMC")) continue;
            @SuppressWarnings("unchecked") Map<String, Object> a = (Map<String, Object>) c.get("arguments");
            String q = (String) a.get("qMatrix");
            if (!q.startsWith("f81(")) {
                skipped.merge("PhyloCTMC(tree, " + q.replaceAll("\\(.*", "") + ")", 1, Integer::sum);
                continue;
            }
            try {
                Matcher m = Pattern.compile("mu=([^,]+), pi=\\[([^\\]]*)\\]").matcher(q);
                if (!m.find()) throw new IllegalArgumentException("not read: " + q);
                double mu = Double.parseDouble(m.group(1));
                double[] pi = java.util.Arrays.stream(m.group(2).split(",")).mapToDouble(s -> Double.parseDouble(s.trim())).toArray();
                // twice: with BEAST's own likelihood core in Java, and in the BEAGLE library, which
                // TreeLikelihood takes when it is on java.library.path
                for (boolean beagle : new boolean[] {false, true}) {
                    System.setProperty("java.only", beagle ? "false" : "true");
                    Probe lik = f81(new TreeParser((String) c.get("newick"), false), sequences((String) a.get("alignment")), mu, pi);
                    if (lik.usesBeagle() != beagle) continue;     // no BEAGLE library: the family has no case
                    double v = lik.calculateLogP();
                    double d = Math.abs(v - (Double) c.get("logDensity"));
                    double[] w = worst.computeIfAbsent(beagle ? F81_BEAGLE : F81, k -> new double[2]);
                    w[0]++;
                    w[1] = Math.max(w[1], d);
                    System.out.printf("%s  %-6s %-9s BEAST %.12f  reference %.12f  difference %.1e%n",
                            d < TOL ? "ok " : "BAD", c.get("tree"), beagle ? "BEAGLE" : "Java core", v, (Double) c.get("logDensity"), d);
                }
            } catch (Exception e) {
                errors.add(c.get("tree") + ", " + q + ": " + e);
            }
        }
        boolean bad = false;
        List<String> report = new ArrayList<>();
        System.out.println();
        for (String family : FAMILIES) {
            double[] w = worst.get(family);
            if (w == null) {
                bad = true;
                System.out.println("!! no case compared: " + family);
                continue;
            }
            boolean ok = w[1] < TOL;
            bad |= !ok;
            System.out.printf("%s: %s on %d cases, the largest difference %.1e%n", family,
                    ok ? "the reference" : "differs", (int) w[0], w[1]);
            report.add("{\"family\": " + BeastCheck.quote(family) + ", \"state\": " + BeastCheck.quote(ok ? "reference" : "differs")
                    + ", \"cases\": " + (int) w[0] + ", \"worst\": " + w[1] + ", \"tolerance\": " + TOL
                    + ", \"note\": " + BeastCheck.quote(NOTE) + "}");
        }
        skipped.forEach((k, n) -> System.out.println("not compared: " + k + ", " + n + " cases"));
        errors.forEach(x -> System.out.println("!! threw: " + x));
        if (jsonPath != null) {
            List<String> skips = new ArrayList<>();
            skipped.forEach((k, n) -> skips.add("{\"what\": " + BeastCheck.quote(k) + ", \"cases\": " + n + "}"));
            Files.writeString(Path.of(jsonPath), "{\"engine\": \"BEAST 3\", \"version\": "
                    + BeastCheck.quote(System.getProperty("beast.version", ""))
                    + ",\n \"families\": [\n  " + String.join(",\n  ", report)
                    + "],\n \"skipped\": [\n  " + String.join(",\n  ", skips) + "]}\n");
        }
        if (strict && (bad || !errors.isEmpty())) System.exit(1);
    }

    /** The alignment written as [(A, ACGT), (B, ACGA)]: taxon and sequence. */
    static Map<String, String> sequences(String s) {
        Map<String, String> out = new LinkedHashMap<>();
        Matcher m = Pattern.compile("\\((\\w+), (\\w+)\\)").matcher(s);
        while (m.find()) out.put(m.group(1), m.group(2));
        return out;
    }

    /** TreeLikelihood, which says whether it computes in BEAGLE. */
    static class Probe extends TreeLikelihood {
        boolean usesBeagle() {
            return beagle != null;
        }
    }

    static Probe f81(Tree tree, Map<String, String> seqs, double mu, double[] pi) {
        List<Sequence> list = new ArrayList<>();
        seqs.forEach((taxon, value) -> list.add(new Sequence(taxon, value)));
        Alignment data = new Alignment(list, "nucleotide");
        Frequencies freqs = new Frequencies();
        freqs.initByName("frequencies", new SimplexParam(pi));
        HKY hky = new HKY();
        hky.initByName("kappa", new RealScalarParam<>(1.0, PositiveReal.INSTANCE), "frequencies", freqs);
        double sumSq = 0;
        for (double p : pi) sumSq += p * p;
        SiteModel site = new SiteModel();
        site.initByName("substModel", hky, "mutationRate", new RealScalarParam<>(mu * (1 - sumSq), PositiveReal.INSTANCE));
        Probe lik = new Probe();
        lik.initByName("data", data, "tree", tree, "siteModel", site);
        return lik;
    }
}
