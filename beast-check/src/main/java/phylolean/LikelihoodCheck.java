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
import beast.base.spec.evolution.substitutionmodel.JukesCantor;
import beast.base.evolution.substitutionmodel.SubstitutionModel;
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
 * <p>The rate matrices of the reference are PhyloSpec's {@code jc69()}, {@code k80(kappa)} and
 * {@code hky(kappa, baseFrequencies)}, each scaled to one expected substitution per unit of time as
 * BEAST's are, and {@code mu (Pi - I)}, the equal-input (F81) matrix, at any {@code mu}. BEAST is
 * given JukesCantor for the first, HKY with equal frequencies for the second and HKY for the third.
 * It has no F81 model, so the last is given as HKY with kappa = 1 and the frequencies, and the site
 * model is given the mutation rate {@code mu (1 - sum pi^2)}, the expected rate of
 * {@code mu (Pi - I)}.
 *
 * <p>Each case is computed twice, as two families: with BEAST's likelihood core in Java
 * (the system property java.only) and in the BEAGLE library, which TreeLikelihood takes when
 * libhmsbeagle is on java.library.path. Without the library the second family has no case, which
 * fails a run with {@code --strict}.
 */
public class LikelihoodCheck {
    static final double TOL = 1e-9;
    static final String JC69 = "PhyloCTMC(tree, jc69()) vs TreeLikelihood(JukesCantor)";
    static final String K80 = "PhyloCTMC(tree, k80(kappa)) vs TreeLikelihood(HKY, equal frequencies)";
    static final String F81 = "PhyloCTMC(tree, f81) vs TreeLikelihood(HKY, kappa = 1)";
    static final String HKY_ = "PhyloCTMC(tree, hky(kappa, baseFrequencies)) vs TreeLikelihood(HKY)";
    static final String JAVA = ", Java core", BEAGLE = ", BEAGLE";
    static final String NOTE = "";
    static final List<String> FAMILIES = List.of(JC69 + JAVA, JC69 + BEAGLE, K80 + JAVA, K80 + BEAGLE,
            F81 + JAVA, F81 + BEAGLE, HKY_ + JAVA, HKY_ + BEAGLE);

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
            String base = q.startsWith("f81(") ? F81 : q.startsWith("jc69(") ? JC69 : q.startsWith("k80(") ? K80
                    : q.startsWith("hky(") ? HKY_ : null;
            if (base == null) {
                skipped.merge("PhyloCTMC(tree, " + q.replaceAll("\\(.*", "") + ")", 1, Integer::sum);
                continue;
            }
            try {
                double mu = number(q, "mu", 1.0), kappa = number(q, "kappa", 1.0);
                Matcher m = Pattern.compile("pi=\\[([^\\]]*)\\]").matcher(q);
                double[] pi = !m.find() ? new double[] {0.25, 0.25, 0.25, 0.25}
                        : java.util.Arrays.stream(m.group(1).split(",")).mapToDouble(s -> Double.parseDouble(s.trim())).toArray();
                // twice: with BEAST's own likelihood core in Java, and in the BEAGLE library, which
                // TreeLikelihood takes when it is on java.library.path
                for (boolean beagle : new boolean[] {false, true}) {
                    System.setProperty("java.only", beagle ? "false" : "true");
                    Probe lik = likelihood(new TreeParser((String) c.get("newick"), false), sequences((String) a.get("alignment")),
                            base, mu, kappa, pi);
                    if (lik.usesBeagle() != beagle) continue;     // no BEAGLE library: the family has no case
                    double v = lik.calculateLogP();
                    double d = Math.abs(v - (Double) c.get("logDensity"));
                    double[] w = worst.computeIfAbsent(base + (beagle ? BEAGLE : JAVA), k -> new double[2]);
                    w[0]++;
                    w[1] = Math.max(w[1], d);
                    System.out.printf("%s  %-6s %-22s %-9s BEAST %.12f  reference %.12f  difference %.1e%n",
                            d < TOL ? "ok " : "BAD", c.get("tree"), q.replaceAll(", pi=.*", ", pi)").replaceAll("0+\\)", "0)"),
                            beagle ? "BEAGLE" : "Java core", v, (Double) c.get("logDensity"), d);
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

    /** A number written name=value in the rate matrix, or the default. */
    static double number(String q, String name, double otherwise) {
        Matcher m = Pattern.compile(name + "=([^,)]+)").matcher(q);
        return m.find() ? Double.parseDouble(m.group(1)) : otherwise;
    }

    static Probe likelihood(Tree tree, Map<String, String> seqs, String family, double mu, double kappa, double[] pi) {
        List<Sequence> list = new ArrayList<>();
        seqs.forEach((taxon, value) -> list.add(new Sequence(taxon, value)));
        Alignment data = new Alignment(list, "nucleotide");
        SubstitutionModel model;
        double rate = 1.0;
        if (family.equals(JC69)) {
            JukesCantor jc = new JukesCantor();
            jc.initAndValidate();
            model = jc;
        } else {
            Frequencies freqs = new Frequencies();
            freqs.initByName("frequencies", new SimplexParam(pi));
            HKY hky = new HKY();
            hky.initByName("kappa", new RealScalarParam<>(family.equals(F81) ? 1.0 : kappa, PositiveReal.INSTANCE), "frequencies", freqs);
            model = hky;
            if (family.equals(F81)) {
                double sumSq = 0;
                for (double p : pi) sumSq += p * p;
                rate = mu * (1 - sumSq);
            }
        }
        SiteModel site = new SiteModel();
        site.initByName("substModel", model, "mutationRate", new RealScalarParam<>(rate, PositiveReal.INSTANCE));
        Probe lik = new Probe();
        lik.initByName("data", data, "tree", tree, "siteModel", site);
        return lik;
    }
}
