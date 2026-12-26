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
 * One Rev script computes every case. The family is the reference when every case agrees to TOL;
 * with --strict the run fails when it is not, or when a case has no value.
 *
 * The rate matrix of the reference is mu (Pi - I), the equal-input (F81) matrix, at any mu.
 * fnF81 gives it scaled to one expected substitution per unit of time, so dnPhyloCTMC is given
 * the branch rate mu (1 - sum pi^2), the expected rate of mu (Pi - I).
 */
public class LikelihoodCheck {
    static final double TOL = 1e-9;
    static final String F81 = "PhyloCTMC(tree, f81) vs dnPhyloCTMC(fnF81)";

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
        Pattern p = Pattern.compile("\"distribution\": \"[^\"]*\\.PhyloCTMC\".*?\"qMatrix\": \"(f81\\([^\"]*)\".*?\"alignment\": \"([^\"]*)\""
                + ".*?\"tree\": \"([^\"]*)\".*?\"newick\": \"([^\"]*)\".*?\"logDensity\": ([-0-9.eE]+)", Pattern.DOTALL);
        for (String object : Files.readString(Path.of(args[0])).split("\\}\\s*,\\s*\\{(?=\\s*\"distribution\")")) {
            Matcher m = p.matcher(object);
            if (m.find()) cases.add(new String[] {m.group(3), m.group(4), m.group(1), m.group(2), m.group(5)});
        }
        List<String> rev = new ArrayList<>(List.of("setOption(\"outputPrecision\", 17)"));
        for (int i = 0; i < cases.size(); i++) {
            String[] c = cases.get(i);
            Matcher q = Pattern.compile("mu=([^,]+), pi=\\[([^\\]]*)\\]").matcher(c[2]);
            if (!q.find()) throw new IOException("not read: " + c[2]);
            double mu = Double.parseDouble(q.group(1)), sumSq = 0;
            for (String x : q.group(2).split(",")) sumSq += Math.pow(Double.parseDouble(x.trim()), 2);
            StringBuilder fasta = new StringBuilder();
            Matcher s = Pattern.compile("\\((\\w+), (\\w+)\\)").matcher(c[3]);
            while (s.find()) fasta.append(">").append(s.group(1)).append("\n").append(s.group(2)).append("\n");
            Files.writeString(work.resolve("case" + i + ".fasta"), fasta);
            Files.writeString(work.resolve("case" + i + ".nwk"), c[1] + "\n");
            rev.add("data = readDiscreteCharacterData(\"case" + i + ".fasta\")");
            rev.add("tree = readBranchLengthTrees(\"case" + i + ".nwk\")[1]");
            rev.add("Q := fnF81(simplex(" + q.group(2) + "))");
            rev.add("x ~ dnPhyloCTMC(tree=tree, Q=Q, branchRates=" + (mu * (1 - sumSq)) + ", type=\"DNA\")");
            rev.add("x.clamp(data)");
            rev.add("print(\"CASE\", " + i + ", x.lnProbability())");
        }
        rev.add("q()");
        Files.write(work.resolve("likelihood.Rev"), rev);
        String out = run(work, rb, "likelihood.Rev");
        Map<Integer, Double> got = new LinkedHashMap<>();
        Matcher m = Pattern.compile("CASE\\s+(\\d+)\\s+(\\S+)").matcher(out);
        while (m.find()) got.put(Integer.parseInt(m.group(1)), Double.parseDouble(m.group(2)));
        double worst = 0;
        boolean missing = cases.isEmpty();
        for (int i = 0; i < cases.size(); i++) {
            String[] c = cases.get(i);
            double ref = Double.parseDouble(c[4]);
            Double v = got.get(i);
            if (v == null || !Double.isFinite(v)) {
                missing = true;
                System.out.printf("!!   %-6s no value%n", c[0]);
                continue;
            }
            double d = Math.abs(v - ref);
            worst = Math.max(worst, d);
            System.out.printf("%s  %-6s RevBayes %.12f  reference %.12f  difference %.1e%n", d < TOL ? "ok " : "BAD", c[0], v, ref, d);
        }
        if (missing) {
            Matcher e = Pattern.compile("Error:\\s*(.*)").matcher(out);
            System.out.println("!! a case has no value" + (e.find() ? ": " + e.group(1) : ""));
        }
        boolean ok = !missing && worst < TOL;
        System.out.printf("%n%s: %s on %d cases, the largest difference %.1e%n", F81, ok ? "the reference" : "differs", got.size(), worst);
        String version = run(work, rb, "--version").strip().lines().findFirst().orElse("");
        if (options.contains("--build")) version += " (" + options.get(options.indexOf("--build") + 1) + ")";
        if (jsonPath != null)
            Files.writeString(Path.of(jsonPath), "{\"engine\": \"RevBayes\", \"version\": \"" + version.replace("\"", "'")
                    + "\",\n \"families\": [\n  {\"family\": \"" + F81 + "\", \"state\": \"" + (ok ? "reference" : "differs")
                    + "\", \"cases\": " + got.size() + ", \"worst\": " + worst + ", \"tolerance\": " + TOL + ", \"note\": \"\"}],\n \"skipped\": [\n  ]}\n");
        if (strict && !ok) System.exit(1);
    }

    static String run(Path dir, String... command) throws Exception {
        Process process = new ProcessBuilder(command).directory(dir.toFile()).redirectErrorStream(true).start();
        String out = new String(process.getInputStream().readAllBytes());
        process.waitFor();
        return out;
    }
}
