import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * RevBayes' dnPhyloCTMC against the reference log-likelihoods of PhyloLean: the cases of
 * `lake exe phylospec-ref` whose distribution is PhyloCTMC, each a tree, an alignment and a rate
 * matrix.
 *
 *   java revbayes-check/LikelihoodCheck.java ref.json path/to/rb [--strict] [--build TEXT] [--json report.json]
 *
 * One Rev script computes every case. A family is the reference when every case agrees to TOL;
 * with --strict the run fails when one is not, when a case has no value, or when a family has no
 * case.
 *
 * The rate matrices of the reference are PhyloSpec's jc69(), k80(kappa) and
 * hky(kappa, baseFrequencies), each scaled to one expected substitution per unit of time as
 * fnJC, fnK80 and fnHKY are, and mu (Pi - I), the equal-input (F81) matrix, at any mu. fnF81
 * gives the last scaled to one expected substitution per unit of time, so dnPhyloCTMC is given
 * the branch rate mu (1 - sum pi^2), the expected rate of mu (Pi - I).
 */
public class LikelihoodCheck {
    static final double TOL = 1e-9;
    static final String JC69 = "PhyloCTMC(tree, jc69()) vs dnPhyloCTMC(fnJC)";
    static final String K80 = "PhyloCTMC(tree, k80(kappa)) vs dnPhyloCTMC(fnK80)";
    static final String F81 = "PhyloCTMC(tree, f81) vs dnPhyloCTMC(fnF81)";
    static final String HKY = "PhyloCTMC(tree, hky(kappa, baseFrequencies)) vs dnPhyloCTMC(fnHKY)";
    static final List<String> FAMILIES = List.of(JC69, K80, F81, HKY);

    /** A number written name=value in the rate matrix, or the default. */
    static double number(String q, String name, double otherwise) {
        Matcher m = Pattern.compile(name + "=([^,)]+)").matcher(q);
        return m.find() ? Double.parseDouble(m.group(1)) : otherwise;
    }

    public static void main(String[] args) throws Exception {
        if (args.length < 2) {
            System.err.println("usage: LikelihoodCheck reference-densities.json path/to/rb [--strict] [--build TEXT] [--json report.json]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(2, args.length);
        boolean strict = options.contains("--strict");
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        String rb = Path.of(args[1].replaceFirst("^~", System.getProperty("user.home"))).toAbsolutePath().toString();
        Path work = Files.createTempDirectory("revbayes-likelihood-");
        // the cases are read from the file as text: one object of the array to a line of
        // `lake exe phylospec-ref`, with its fields in a fixed order
        List<String[]> cases = new ArrayList<>();     // tree, newick, q, alignment, logDensity
        Pattern p = Pattern.compile("\"distribution\": \"[^\"]*\\.PhyloCTMC\".*?\"qMatrix\": \"((?:f81|jc69|k80|hky)\\([^\"]*)\".*?\"alignment\": \"([^\"]*)\""
                + ".*?\"tree\": \"([^\"]*)\".*?\"newick\": \"([^\"]*)\".*?\"logDensity\": ([-0-9.eE]+)", Pattern.DOTALL);
        for (String object : Files.readString(Path.of(args[0])).split("\\}\\s*,\\s*\\{(?=\\s*\"distribution\")")) {
            Matcher m = p.matcher(object);
            if (m.find()) cases.add(new String[] {m.group(3), m.group(4), m.group(1), m.group(2), m.group(5)});
        }
        List<String> rev = new ArrayList<>(List.of("setOption(\"outputPrecision\", 17)"));
        for (int i = 0; i < cases.size(); i++) {
            String[] c = cases.get(i);
            Matcher q = Pattern.compile("pi=\\[([^\\]]*)\\]").matcher(c[2]);
            String pi = q.find() ? q.group(1) : "0.25, 0.25, 0.25, 0.25";
            double mu = number(c[2], "mu", 1.0), kappa = number(c[2], "kappa", 1.0), sumSq = 0;
            for (String x : pi.split(",")) sumSq += Math.pow(Double.parseDouble(x.trim()), 2);
            StringBuilder fasta = new StringBuilder();
            Matcher s = Pattern.compile("\\((\\w+), (\\w+)\\)").matcher(c[3]);
            while (s.find()) fasta.append(">").append(s.group(1)).append("\n").append(s.group(2)).append("\n");
            Files.writeString(work.resolve("case" + i + ".fasta"), fasta);
            Files.writeString(work.resolve("case" + i + ".nwk"), c[1] + "\n");
            rev.add("data = readDiscreteCharacterData(\"case" + i + ".fasta\")");
            rev.add("tree = readBranchLengthTrees(\"case" + i + ".nwk\")[1]");
            rev.add(c[2].startsWith("jc69(") ? "Q := fnJC(4)"
                    : c[2].startsWith("k80(") ? "Q := fnK80(" + kappa + ")"
                    : c[2].startsWith("hky(") ? "Q := fnHKY(" + kappa + ", simplex(" + pi + "))"
                    : "Q := fnF81(simplex(" + pi + "))");
            rev.add("x ~ dnPhyloCTMC(tree=tree, Q=Q, branchRates=" + (c[2].startsWith("f81(") ? mu * (1 - sumSq) : 1.0)
                    + ", type=\"DNA\")");
            rev.add("x.clamp(data)");
            rev.add("print(\"CASE\", " + i + ", x.lnProbability())");
        }
        rev.add("q()");
        Files.write(work.resolve("likelihood.Rev"), rev);
        String out = run(work, rb, "likelihood.Rev");
        Map<Integer, Double> got = new LinkedHashMap<>();
        Matcher m = Pattern.compile("CASE\\s+(\\d+)\\s+(\\S+)").matcher(out);
        while (m.find()) got.put(Integer.parseInt(m.group(1)), Double.parseDouble(m.group(2)));
        Map<String, double[]> worst = new LinkedHashMap<>();    // family -> {cases, worst difference}
        boolean missing = false;
        for (int i = 0; i < cases.size(); i++) {
            String[] c = cases.get(i);
            String family = c[2].startsWith("jc69(") ? JC69 : c[2].startsWith("k80(") ? K80 : c[2].startsWith("hky(") ? HKY : F81;
            double ref = Double.parseDouble(c[4]);
            Double v = got.get(i);
            String q = c[2].replaceAll(", pi=.*", ", pi)").replaceAll("0+\\)", "0)");
            if (v == null || !Double.isFinite(v)) {
                missing = true;
                System.out.printf("!!   %-6s %-22s no value%n", c[0], q);
                continue;
            }
            double d = Math.abs(v - ref);
            double[] w = worst.computeIfAbsent(family, k -> new double[2]);
            w[0]++;
            w[1] = Math.max(w[1], d);
            System.out.printf("%s  %-6s %-22s RevBayes %.12f  reference %.12f  difference %.1e%n", d < TOL ? "ok " : "BAD", c[0], q, v, ref, d);
        }
        if (missing) {
            Matcher e = Pattern.compile("Error:\\s*(.*)").matcher(out);
            System.out.println("!! a case has no value" + (e.find() ? ": " + e.group(1) : ""));
        }
        boolean ok = !missing;
        List<String> report = new ArrayList<>();
        System.out.println();
        for (String family : FAMILIES) {
            double[] w = worst.get(family);
            if (w == null) {
                ok = false;
                System.out.println("!! no case compared: " + family);
                continue;
            }
            boolean good = w[1] < TOL;
            ok &= good;
            System.out.printf("%s: %s on %d cases, the largest difference %.1e%n", family, good ? "the reference" : "differs", (int) w[0], w[1]);
            report.add("{\"family\": \"" + family + "\", \"state\": \"" + (good ? "reference" : "differs")
                    + "\", \"cases\": " + (int) w[0] + ", \"worst\": " + w[1] + ", \"tolerance\": " + TOL + ", \"note\": \"\"}");
        }
        String version = run(work, rb, "--version").strip().lines().findFirst().orElse("");
        if (options.contains("--build")) version += " (" + options.get(options.indexOf("--build") + 1) + ")";
        if (jsonPath != null)
            Files.writeString(Path.of(jsonPath), "{\"engine\": \"RevBayes\", \"version\": \"" + version.replace("\"", "'")
                    + "\",\n \"families\": [\n  " + String.join(",\n  ", report) + "],\n \"skipped\": [\n  ]}\n");
        if (strict && !ok) System.exit(1);
    }

    static String run(Path dir, String... command) throws Exception {
        Process process = new ProcessBuilder(command).directory(dir.toFile()).redirectErrorStream(true).start();
        String out = new String(process.getInputStream().readAllBytes());
        process.waitFor();
        return out;
    }
}
