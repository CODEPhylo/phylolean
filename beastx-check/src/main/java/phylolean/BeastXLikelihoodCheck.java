package phylolean;

import dr.evolution.alignment.SimpleAlignment;
import dr.evolution.alignment.SitePatterns;
import dr.evolution.datatype.Nucleotides;
import dr.evolution.sequence.Sequence;
import dr.evolution.tree.Tree;
import dr.evolution.util.Taxon;
import dr.evomodel.branchmodel.HomogeneousBranchModel;
import dr.evomodel.branchratemodel.StrictClockBranchRates;
import dr.evomodel.siteratemodel.GammaSiteRateModel;
import dr.evomodel.substmodel.FrequencyModel;
import dr.evomodel.substmodel.nucleotide.HKY;
import dr.evomodel.tree.DefaultTreeModel;
import dr.evomodel.treedatalikelihood.BeagleDataLikelihoodDelegate;
import dr.evomodel.treedatalikelihood.PreOrderSettings;
import dr.evomodel.treedatalikelihood.TreeDataLikelihood;
import dr.evomodel.treelikelihood.PartialsRescalingScheme;
import dr.inference.model.Parameter;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * BEAST X's tree likelihood against the reference log-likelihoods of PhyloLean: the cases of
 * {@code lake exe phylospec-ref} whose distribution is PhyloCTMC, each a tree, an alignment and a
 * rate matrix.
 *
 * <pre>
 *   mvn -q compile exec:java -Dexec.mainClass=phylolean.BeastXLikelihoodCheck -Dexec.args="ref.json [--strict] [--json report.json]"
 * </pre>
 *
 * A family of cases is the reference when every case agrees to {@link #TOL}, 1e-8. With {@code --strict}
 * the run fails when a family is not, when a case throws, and when a family named in
 * {@link #FAMILIES} has no case compared.
 *
 * <p>The rate matrices of the reference are PhyloSpec's {@code jc69()}, {@code k80(kappa)} and
 * {@code hky(kappa, baseFrequencies)}, each scaled to one expected substitution per unit of time as
 * BEAST X's are, and {@code mu (Pi - I)}, the equal-input (F81) matrix, at any {@code mu}. BEAST X
 * is given HKY for each: with kappa = 1 and equal frequencies for the first, as its own JC model
 * is, with equal frequencies for the second, and for the last with kappa = 1 and the frequencies
 * under a strict clock of rate {@code mu (1 - sum pi^2)}, the expected rate of
 * {@code mu (Pi - I)}. The likelihood is
 * TreeDataLikelihood with BeagleDataLikelihoodDelegate, the one of a BEAST X analysis, which
 * computes in the BEAGLE library: libhmsbeagle is to be on java.library.path.
 */
public class BeastXLikelihoodCheck {
    /**
     * 1e-8, where the tree priors are held to 1e-9: on some rate matrices the transition
     * probabilities of BEAST X's HKY are within 4e-11 of the closed form, where on the others they
     * are within 1e-16, and the log-likelihood of an alignment of six sites is then within 2.8e-9
     * of the reference. They are those of equal frequencies, and of the cases here kappa = 8 with
     * the frequencies 0.05, 0.6, 0.05, 0.3.
     */
    static final double TOL = 1e-8;
    static final String JC69 = "PhyloCTMC(tree, jc69()) vs TreeDataLikelihood(HKY, kappa = 1, equal frequencies), BEAGLE";
    static final String K80 = "PhyloCTMC(tree, k80(kappa)) vs TreeDataLikelihood(HKY, equal frequencies), BEAGLE";
    static final String F81 = "PhyloCTMC(tree, f81) vs TreeDataLikelihood(HKY, kappa = 1), BEAGLE";
    static final String HKY_ = "PhyloCTMC(tree, hky(kappa, baseFrequencies)) vs TreeDataLikelihood(HKY), BEAGLE";
    static final String NOTE = "With equal frequencies the transition probabilities of BEAST X's HKY are within "
            + "4e-11 of the closed form, and the log-likelihood of six sites within 1.5e-9 of the reference; with "
            + "unequal frequencies and kappa = 1 both agree to 1e-14.";
    static final String NOTE_HKY = "At kappa = 8 with the frequencies 0.05, 0.6, 0.05, 0.3 the log-likelihood of six "
            + "sites is within 2.8e-9 of the reference; at the other two rate matrices it agrees to 1e-14.";
    static final List<String> FAMILIES = List.of(JC69, K80, F81, HKY_);

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: BeastXLikelihoodCheck reference-densities.json [--strict] [--json report.json]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(1, args.length);
        boolean strict = options.contains("--strict");
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        Object json = new BeastXCheck.Json(Files.readString(Path.of(args[0]))).value();
        Map<String, double[]> worst = new LinkedHashMap<>();    // family -> {cases, worst difference}
        Map<String, Integer> skipped = new LinkedHashMap<>();
        List<String> errors = new ArrayList<>();
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            if (!((String) c.get("distribution")).endsWith(".PhyloCTMC")) continue;
            @SuppressWarnings("unchecked") Map<String, Object> a = (Map<String, Object>) c.get("arguments");
            String q = (String) a.get("qMatrix");
            String family = q.startsWith("f81(") ? F81 : q.startsWith("jc69(") ? JC69 : q.startsWith("k80(") ? K80
                    : q.startsWith("hky(") ? HKY_ : null;
            if (family == null) {
                skipped.merge("PhyloCTMC(tree, " + q.replaceAll("\\(.*", "") + ")", 1, Integer::sum);
                continue;
            }
            try {
                double mu = number(q, "mu", 1.0), kappa = number(q, "kappa", 1.0);
                Matcher m = Pattern.compile("pi=\\[([^\\]]*)\\]").matcher(q);
                double[] pi = !m.find() ? new double[] {0.25, 0.25, 0.25, 0.25}
                        : java.util.Arrays.stream(m.group(1).split(",")).mapToDouble(s -> Double.parseDouble(s.trim())).toArray();
                double sumSq = 0;
                for (double x : pi) sumSq += x * x;
                double v = likelihood(BeastXCheck.tree((String) c.get("newick")), sequences((String) a.get("alignment")),
                        family.equals(F81) ? 1.0 : kappa, pi, family.equals(F81) ? mu * (1 - sumSq) : 1.0);
                double d = Math.abs(v - (Double) c.get("logDensity"));
                double[] w = worst.computeIfAbsent(family, k -> new double[2]);
                w[0]++;
                w[1] = Math.max(w[1], d);
                System.out.printf("%s  %-6s %-22s BEAST X %.12f  reference %.12f  difference %.1e%n",
                        d < TOL ? "ok " : "BAD", c.get("tree"), q.replaceAll(", pi=.*", ", pi)").replaceAll("0+\\)", "0)"),
                        v, (Double) c.get("logDensity"), d);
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
            report.add("{\"family\": " + BeastXCheck.quote(family) + ", \"state\": " + BeastXCheck.quote(ok ? "reference" : "differs")
                    + ", \"cases\": " + (int) w[0] + ", \"worst\": " + w[1] + ", \"tolerance\": " + TOL
                    + ", \"note\": " + BeastXCheck.quote(family.equals(HKY_) ? NOTE_HKY : NOTE) + "}");
        }
        skipped.forEach((k, n) -> System.out.println("not compared: " + k + ", " + n + " cases"));
        errors.forEach(x -> System.out.println("!! threw: " + x));
        if (jsonPath != null) {
            List<String> skips = new ArrayList<>();
            skipped.forEach((k, n) -> skips.add("{\"what\": " + BeastXCheck.quote(k) + ", \"cases\": " + n + "}"));
            Files.writeString(Path.of(jsonPath), "{\"engine\": \"BEAST X\", \"version\": "
                    + BeastXCheck.quote(System.getProperty("beastx.version", ""))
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

    /** A number written name=value in the rate matrix, or the default. */
    static double number(String q, String name, double otherwise) {
        Matcher m = Pattern.compile(name + "=([^,)]+)").matcher(q);
        return m.find() ? Double.parseDouble(m.group(1)) : otherwise;
    }

    static double likelihood(Tree tree, Map<String, String> seqs, double kappa, double[] pi, double clockRate) {
        SimpleAlignment data = new SimpleAlignment();
        data.setDataType(Nucleotides.INSTANCE);
        seqs.forEach((taxon, value) -> data.addSequence(new Sequence(new Taxon(taxon), value)));
        SitePatterns patterns = new SitePatterns(data);
        HKY hky = new HKY(kappa, new FrequencyModel(Nucleotides.INSTANCE, pi));
        DefaultTreeModel treeModel = new DefaultTreeModel(tree);
        BeagleDataLikelihoodDelegate delegate = new BeagleDataLikelihoodDelegate(treeModel, patterns,
                new HomogeneousBranchModel(hky), new GammaSiteRateModel("siteModel"), false, false,
                PartialsRescalingScheme.DEFAULT, false, PreOrderSettings.getDefault());
        return new TreeDataLikelihood(delegate, treeModel,
                new StrictClockBranchRates(new Parameter.Default(clockRate))).getLogLikelihood();
    }
}
