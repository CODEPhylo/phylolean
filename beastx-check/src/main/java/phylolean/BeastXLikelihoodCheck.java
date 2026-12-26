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
 * <p>The rate matrix of the reference is {@code mu (Pi - I)}, the equal-input (F81) matrix, at any
 * {@code mu}. BEAST X scales a rate matrix to one expected substitution per unit of time, so the
 * matrix is given as HKY with kappa = 1 and the frequencies, under a strict clock of rate
 * {@code mu (1 - sum pi^2)}, the expected rate of {@code mu (Pi - I)}. The likelihood is
 * TreeDataLikelihood with BeagleDataLikelihoodDelegate, the one of a BEAST X analysis, which
 * computes in the BEAGLE library: libhmsbeagle is to be on java.library.path.
 */
public class BeastXLikelihoodCheck {
    /**
     * 1e-8, where the tree priors are held to 1e-9: with equal frequencies the transition
     * probabilities of BEAST X's HKY are within 4e-11 of the closed form, where with unequal
     * frequencies they are within 1e-16, and the log-likelihood of an alignment of six sites is
     * then within 1.3e-9 of the reference.
     */
    static final double TOL = 1e-8;
    static final String F81 = "PhyloCTMC(tree, f81) vs TreeDataLikelihood(HKY, kappa = 1), BEAGLE";
    static final String NOTE = "With equal frequencies the transition probabilities of BEAST X's HKY are within "
            + "4e-11 of the closed form, and the log-likelihood of six sites within 1.3e-9 of the reference; with "
            + "unequal frequencies both agree to 1e-14.";
    static final List<String> FAMILIES = List.of(F81);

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
            if (!q.startsWith("f81(")) {
                skipped.merge("PhyloCTMC(tree, " + q.replaceAll("\\(.*", "") + ")", 1, Integer::sum);
                continue;
            }
            try {
                Matcher m = Pattern.compile("mu=([^,]+), pi=\\[([^\\]]*)\\]").matcher(q);
                if (!m.find()) throw new IllegalArgumentException("not read: " + q);
                double mu = Double.parseDouble(m.group(1));
                double[] pi = java.util.Arrays.stream(m.group(2).split(",")).mapToDouble(s -> Double.parseDouble(s.trim())).toArray();
                double v = f81(BeastXCheck.tree((String) c.get("newick")), sequences((String) a.get("alignment")), mu, pi);
                double d = Math.abs(v - (Double) c.get("logDensity"));
                double[] w = worst.computeIfAbsent(F81, k -> new double[2]);
                w[0]++;
                w[1] = Math.max(w[1], d);
                System.out.printf("%s  %-6s BEAST X %.12f  reference %.12f  difference %.1e%n",
                        d < TOL ? "ok " : "BAD", c.get("tree"), v, (Double) c.get("logDensity"), d);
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
                    + ", \"note\": " + BeastXCheck.quote(NOTE) + "}");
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

    static double f81(Tree tree, Map<String, String> seqs, double mu, double[] pi) {
        SimpleAlignment data = new SimpleAlignment();
        data.setDataType(Nucleotides.INSTANCE);
        seqs.forEach((taxon, value) -> data.addSequence(new Sequence(new Taxon(taxon), value)));
        SitePatterns patterns = new SitePatterns(data);
        HKY hky = new HKY(1.0, new FrequencyModel(Nucleotides.INSTANCE, pi));
        double sumSq = 0;
        for (double p : pi) sumSq += p * p;
        DefaultTreeModel treeModel = new DefaultTreeModel(tree);
        BeagleDataLikelihoodDelegate delegate = new BeagleDataLikelihoodDelegate(treeModel, patterns,
                new HomogeneousBranchModel(hky), new GammaSiteRateModel("siteModel"), false, false,
                PartialsRescalingScheme.DEFAULT, false, PreOrderSettings.getDefault());
        return new TreeDataLikelihood(delegate, treeModel,
                new StrictClockBranchRates(new Parameter.Default(mu * (1 - sumSq)))).getLogLikelihood();
    }
}
