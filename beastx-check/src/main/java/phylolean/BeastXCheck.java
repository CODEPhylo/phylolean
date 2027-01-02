package phylolean;

import dr.evomodel.birthdeath.EfficientBirthDeathLikelihood;
import dr.evomodel.birthdeath.EpisodicBirthDeathSamplingModel;
import dr.evolution.io.NewickImporter;
import dr.evolution.tree.FlexibleTree;
import dr.evolution.tree.Tree;
import dr.evolution.tree.NodeRef;
import dr.evolution.util.Taxon;
import dr.evolution.util.Units;
import dr.evomodel.coalescent.BNPRSamplingLikelihood;
import dr.evomodel.coalescent.BayesianSkylineLikelihood;
import dr.evomodel.coalescent.CoalescentLikelihood;
import dr.evomodel.coalescent.TreeIntervals;
import dr.evomodel.coalescent.demographicmodel.ConstantPopulationModel;
import dr.evomodel.coalescent.demographicmodel.DemographicModel;
import dr.evomodel.coalescent.demographicmodel.ExpansionModel;
import dr.evomodel.coalescent.demographicmodel.ExponentialConstantModel;
import dr.evomodel.coalescent.demographicmodel.ExponentialGrowthModel;
import dr.evomodel.coalescent.demographicmodel.LogisticGrowthModel;
import dr.evomodel.coalescent.demographicmodel.PiecewisePopulationModel;
import dr.evomodel.speciation.Gernhard08BirthDeathModel;
import dr.evomodel.speciation.MultiSpeciesCoalescent;
import dr.evomodel.speciation.SpeciationLikelihood;
import dr.evomodel.speciation.SpeciesBindings;
import dr.evomodel.speciation.SpeciesTreeModel;
import dr.evomodel.tree.DefaultTreeModel;
import dr.evomodel.tree.TreeModel;
import dr.inference.model.Parameter;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.IntToDoubleFunction;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Evaluates BEAST X's tree priors on the trees of phylolean's reference suite
 * ({@code lake exe phylospec-ref}) and compares them with the reference log-densities, which are
 * proved in Lean to be the logs of the densities of the PhyloSpec bindings on labelled unoriented
 * trees ({@code logDensity}). The log-density of the same law carried to labelled oriented trees, its
 * orientation uniform ({@code logDensityOriented}), is the reference less {@code (n-1) log 2}.
 *
 * <p>The report is that of the BEAST 3 check ({@code beast-check}): a family of cases is the
 * reference, or the density on oriented trees, when every difference is below the tolerance, and the
 * reference times a constant when the difference depends only on the number of taxa. The reference
 * integrates to 1 over labelled unoriented trees, so {@code exp(BEAST - reference)} is the total mass of BEAST's density
 * there.
 *
 * <p>Usage: {@code BeastXCheck reference-densities.json [--strict] [--json report.json]}. With {@code --strict} the exit
 * code is 1 unless every family is in the expected state recorded in {@link #EXPECTED}, a family of {@link #KNOWN} differs by the
 * amount recorded, a family of {@link #LOSES_DIGITS} differs by less than its bound, every family recorded there
 * was compared (those of {@link #absent} apart) and no case threw an exception.
 */
public final class BeastXCheck {

    static final double TOL = 1e-9;

    /** The qualifiers of the families of this check: a restriction of the cases of a family, after
     * the name of its prior, which the report gives as a field of its own so that two families of
     * one prior and one class of the engine are told apart. */
    static final List<String> QUALIFIERS = List.of("deathRate = birthRate", "deathRate near birthRate",
            "individuals of a species sampled at different ages", "a species with no individual",
            "rates by epoch", "rates by epoch, a node at a change time",
            "rates by epoch, a change time between the root and the origin",
            "rates by epoch, deathRate = birthRate in an epoch");

    static String qualifier(String family) {
        String prior = family.contains(" vs ") ? family.substring(0, family.indexOf(" vs ")) : family;
        for (String q : QUALIFIERS) if (prior.endsWith(", " + q)) return q;
        return "";
    }

    /** A reference case of a law of the library that has no name in PhyloSpec, in words. */
    static String unnamed(String dist, java.util.Collection<String> arguments) {
        if (dist.equals("FossilizedBirthDeathGivenTaxa"))
            return "the fossilized birth-death prior given the numbers of extant and fossil taxa, the ages random "
                    + "(a law of the library with no name in PhyloSpec)";
        return dist + "(" + String.join(", ", arguments) + ")";
    }

    /** The families that differ from the reference by a known amount, which is not a constant: the
     * {@code logNormaliser} of each case, here the log of the probability Z that the coalescent
     * completes. The check fails under --strict when the difference of a case is another. */
    static final Map<String, String> KNOWN = new LinkedHashMap<>();

    /** What each family is expected to do; the check fails under --strict when a family moves. */
    static final Map<String, String> EXPECTED = new LinkedHashMap<>();

    /** What is known about a family that does not agree with a reference. */
    static final Map<String, String> NOTES = new LinkedHashMap<>();

    /** The cases on which BEAST X is recorded as throwing an exception, "family on tree" to the
     * exception, its class or its class and message: such a case is not compared, and the check fails
     * when it no longer throws it. */
    static final Map<String, String> THROWS = new LinkedHashMap<>();

    /** For a family that differs by a constant: the constant, BEAST X less the reference, as a
     * function of the number of taxa. The check fails under --strict when it is another. */
    record Constant(String formula, IntToDoubleFunction of) {}

    static final Map<String, Constant> CONSTANTS = new LinkedHashMap<>();

    static double logFactorial(int n) {
        double v = 0;
        for (int k = 2; k <= n; k++) v += Math.log(k);
        return v;
    }

    /** The families whose cases have a death rate near the birth rate, on which the engine loses digits
     * to cancellation. The difference is a rounding error, which depends on the machine, so no amount is
     * recorded: on each case the difference from the reference, plus the constant where there is one, is
     * held below {@code n c 2^-52 (b / |b - d|)^power}, {@code n} the number of taxa: the rounding error
     * times what the cancellation multiplies it by. The check fails under --strict when a case is above it,
     * and when every case is within the tolerance, the digits being there. */
    record LosesDigits(Constant constant, double c, int power) {
        double bound(int n, double b, double d) {
            return n * c * Math.ulp(1.0) * Math.pow(b / Math.abs(b - d), power);
        }
    }

    static final Map<String, LosesDigits> LOSES_DIGITS = new LinkedHashMap<>();

    static final Constant NONE = new Constant("", n -> 0);

    /** Whether the death rate is near the birth rate and not equal to it: a rule on the arguments
     * alone. */
    static boolean near(double b, double d) {
        return b != d && Math.abs(b - d) <= 1e-4 * b;
    }

    static final Constant GERNHARD = new Constant("log (n-1)! - (n-1) log 2", n -> logFactorial(n - 1) - (n - 1) * Math.log(2));
    static final Constant GERNHARD_ROOT =
            new Constant("log (n! (n-1)) - (n-1) log 2",
                    n -> logFactorial(n) + Math.log(n - 1) - (n - 1) * Math.log(2));

    static final String REFERENCE = "is the reference";
    static final String ORIENTED = "is the reference over 2^(n-1): the density on oriented trees";
    static final String CONSTANT = "is the reference times a constant that depends only on the number of taxa";
    static final String DIFFERS = "DIFFERS, and not by a constant";
    /** The engine's value is NaN or an infinity on every case of the family: it gives no density to
     * compare, which is not the same as computing another density. */
    static final String NO_VALUE = "gives no value: NaN or an infinity on every case";

    static final Units.Type U = Units.Type.YEARS;

    /** The density of the tree and the taxa jointly: the tree prior given the taxa and their ages
     * times the law of the taxa given a sample. Its reference is {@code logDensity + logTaxaDensity}. */
    static final String BD_JOINT = "BirthDeath given the origin times the law of the number of taxa vs "
            + "EpisodicBirthDeathSamplingModel(psi = 0, conditioned)";
    static final String BD_JOINT_EQ = "BirthDeath given the origin times the law of the number of taxa, "
            + "deathRate = birthRate vs EpisodicBirthDeathSamplingModel(psi = 0, conditioned)";
    /** The cases with a death rate near the birth rate ({@link #near}), each a family of its own. */
    static final String NEAR = ", deathRate near birthRate";
    static final String BD_JOINT_NEAR = BD_JOINT.replace(" vs ", NEAR + " vs ");
    static final Constant ORIENTED_LABELS =
            new Constant("log n! - (n-1) log 2", n -> logFactorial(n) - (n - 1) * Math.log(2));
    static final String HELD = " The difference is a rounding error, which depends on the machine. The check holds "
            + "each case below ";
    static final String POISSON = "the Poisson taxa law on the window from the youngest to the oldest taxon, "
            + "preferential sampling vs BNPRSamplingLikelihood";
    static final String POISSON_AT_CHANGE = ", a tip at a change time";
    static final String FOSSIL_JOINT = "FossilizedBirthDeath times the law of the taxa, origin vs "
            + "EpisodicBirthDeathSamplingModel(r = 0, conditioned)";
    static final String EPOCHS = ", rates by epoch";
    /** A branching, or the node of a sampled ancestor, exactly at a change time. */
    static final String AT_CHANGE = ", a node at a change time";
    static final String ABOVE_ROOT = ", a change time between the root and the origin";
    /** The density of the tree and the taxa jointly, given a sample, with rates by epoch. */
    static final String EPOCHS_JOINT = "FossilizedBirthDeath times the law of the taxa, origin";
    static final String JOINT_REFERENCE = "The reference is the density of the tree and the taxa jointly, the taxa "
            + "labelled uniformly at random, given the origin and a sample: logDensity + logTaxaDensity. ";
    static final String EPOCHS_JOINT_ABOVE_ROOT = EPOCHS_JOINT + EPOCHS + ABOVE_ROOT
            + " vs EpisodicBirthDeathSamplingModel(r = 0, conditioned)";
    static final String EPOCHS_ABOVE_ROOT = "FossilizedBirthDeath given the taxa and ages, origin" + EPOCHS + ABOVE_ROOT
            + " vs EpisodicBirthDeathSamplingModel(r = 0, conditioned)";
    /** The birth-death prior with rates by epoch, the taxa all at the present: given the origin and the
     * number of taxa, and times the law of that number given a sample. */
    static final String BD_ORIGIN = "BirthDeath given the origin";
    static final String BD_COUNT = BD_ORIGIN + " times the law of the number of taxa";
    static final String EQUAL = ", deathRate = birthRate in an epoch";
    static final String PSI_0 = " vs EpisodicBirthDeathSamplingModel(psi = 0";
    static final String MSC = "MultispeciesCoalescent(speciesTree, populationSizes, taxa) vs "
            + "MultiSpeciesCoalescent(constantPopulation)";
    static final String MSC_EMPTY = MSC.replace(" vs ", ", a species with no individual vs ");
    /** What SpeciesBindings refuses a gene tree with no individual of one of the species with. */
    static final String MSC_REFUSAL = "Every gene tree must contain at least one tip from each species";
    static final String MSC_DATED = MSC.replace(" vs ", ", individuals of a species sampled at different ages vs ");

    static {
        String yule = "Yule(birthRate, taxa) vs Gernhard08BirthDeathModel as Yule, type ";
        String bd = "BirthDeath(…, taxa) vs Gernhard08BirthDeathModel, type ";
        String bdRoot = "BirthDeath(…, rootAge) vs Gernhard08BirthDeathModel(conditionalOnRoot), type ";
        EXPECTED.put(yule + "UNSCALED", CONSTANT);
        CONSTANTS.put(yule + "UNSCALED", GERNHARD);
        NOTES.put(yule + "UNSCALED", "BEAST X = reference + log (n-1)! - (n-1) log 2: the density of the node ages alone "
                + "without its n!. The XML element yuleModel is always UNSCALED, and Gernhard08BirthDeathModel "
                + "(birthDeathModel in 10.5.0) is by default.");
        EXPECTED.put(yule + "LABELED", REFERENCE);
        EXPECTED.put(bd + "UNSCALED", CONSTANT);
        CONSTANTS.put(bd + "UNSCALED", GERNHARD);
        NOTES.put(bd + "UNSCALED", "BEAST X = reference + log (n-1)! - (n-1) log 2, as for Yule.");
        EXPECTED.put(bd + "LABELED", REFERENCE);
        EXPECTED.put(bdRoot + "UNSCALED", CONSTANT);
        CONSTANTS.put(bdRoot + "UNSCALED", GERNHARD_ROOT);
        NOTES.put(bdRoot + "UNSCALED", "BEAST X = reference + log (n! (n-1)) - (n-1) log 2.");
        EXPECTED.put(bdRoot + "LABELED", REFERENCE);
        for (String cond : new String[]{"", ", conditioned"}) {
            String fbd = "FossilizedBirthDeath given the taxa and ages, origin vs EpisodicBirthDeathSamplingModel(r = 0"
                    + cond + ")";
            EXPECTED.put(fbd, DIFFERS);
            NOTES.put(fbd, "EpisodicBirthDeathSamplingModel describes itself as a birth-death model with serial sampling "
                    + "through time and sampled ancestors, and has every sample a tip: it gives no density of a sampled "
                    + "ancestor, and the trees with sampled ancestors have positive probability under the fossilized "
                    + "birth-death distribution. On a tree with one it returns the value of the tree with a short "
                    + "branch there. On the trees with none it is the density of the tree and the sampling ages "
                    + "jointly" + (cond.isEmpty() ? "" : ", given a sample") + ".");
        }
        EXPECTED.put(BD_JOINT, CONSTANT);
        CONSTANTS.put(BD_JOINT, new Constant("log n! - (n-1) log 2", n -> logFactorial(n) - (n - 1) * Math.log(2)));
        NOTES.put(BD_JOINT, "BEAST = reference + log (n!/2^(n-1)). The reference is the birth-death prior given the "
                + "origin and the number of taxa times the probability of that number given the origin and a "
                + "sampled tip, logDensity + logTaxaDensity: the model's density is that of the oriented tree "
                + "without the 1/n! of the labellings of the taxa, as on the fossilized trees with no sampled "
                + "ancestor.");
        EXPECTED.put(BD_JOINT_EQ, NO_VALUE);
        NOTES.put(BD_JOINT_EQ, "At deathRate = birthRate with no sampling through time the model gives NaN, on each "
                + "of the 12 cases.");
        // the death rate near the birth rate: the same densities, with digits lost
        for (String type : List.of("UNSCALED", "LABELED")) {
            String close = (bd + type).replace(" vs ", NEAR + " vs ");
            boolean labelled = type.equals("LABELED");
            EXPECTED.put(close, DIFFERS);
            LOSES_DIGITS.put(close, new LosesDigits(labelled ? NONE : GERNHARD, 2, 1));
            NOTES.put(close, "With the death rate near the birth rate Gernhard08BirthDeathModel loses digits. The largest "
                    + "difference from the reference" + (labelled ? "" : " + log (n-1)! - (n-1) log 2") + " is 1.4e-3 at "
                    + "birth rate 1 and death rate 1 - 1e-13, and 3.3e-12 at birth rate 2 and death rate 1.9999; it has no "
                    + "value to compare at a death rate above the birth rate, birthDiffRate being positive. The expression "
                    + "is rho + ((1 - rho) - a) e^(-r h) in logNodeProbability, r the difference of the rates and a their "
                    + "ratio: its value is of the size of r, and is what is left of two numbers of the size of rho." + HELD
                    + "2 n 2^-52 birthRate / |birthRate - deathRate|, n the number of taxa.");
        }
        EXPECTED.put(BD_JOINT_NEAR, DIFFERS);
        LOSES_DIGITS.put(BD_JOINT_NEAR, new LosesDigits(ORIENTED_LABELS, 2, 1));
        NOTES.put(BD_JOINT_NEAR, "With the death rate near the birth rate the model loses digits. The largest difference "
                + "from the reference + log n! - (n-1) log 2 is 3.7e-3 at birth rate 1 and death rate 1 - 1e-13, 1.2e-7 at "
                + "birth rate 1 and death rate 1 + 1e-9, and 1.4e-12 at birth rate 2 and death rate 1.9999. The expression "
                + "is (1 + B) e^(A t) + (1 - B), in logQ and p, with A = |lambda - mu| at psi = 0: B is divided by A, and "
                + "two numbers as large as lambda/A are added to give one of the size of 1." + HELD
                + "2 n 2^-52 birthRate / |birthRate - deathRate|, n the number of taxa.");
        EXPECTED.put(FOSSIL_JOINT, DIFFERS);
        NOTES.put(FOSSIL_JOINT, "The reference is the density of the tree and the taxa jointly, the taxa labelled "
                + "uniformly at random: the tree prior given the taxa and their ages times the law of the number of "
                + "taxa and their ages given a sample. EpisodicBirthDeathSamplingModel has every sample a tip and gives "
                + "no density of a sampled ancestor, so it differs on the trees with one. On the trees with none it is "
                + "the reference plus log n! - (n-1) log 2.");
        EXPECTED.put(POISSON, CONSTANT);
        CONSTANTS.put(POISSON, new Constant("log n!", n -> logFactorial(n)));
        NOTES.put(POISSON, "BNPRSamplingLikelihood is the sum of the log of the intensity e^{beta0} N^{beta1} over "
                + "the tips less its integral from the youngest tip to the oldest: the formula of the density of the "
                + "Poisson taxa law with the window set to the span of the taxa, without the 1/n! of the labellings. "
                + "The window of the reference is read off the taxa after they are sampled, which no generative law can do: the value is the density of neither generative law of the taxa. Against the Poisson taxa law on a window [0, T] given beforehand it lacks exp of minus the integral of the intensity from the oldest taxon to T, and against the arrivals taxa law, given the number of taxa, it has the intensity at the youngest taxon as an extra factor; each depends on the parameters sampled. "
                + "It takes no window, and the cases on a window that ends after the oldest taxon are not compared. "
                + "With one size and no change time the demographic model is a ConstantPopulationModel and the "
                + "epoch widths are {1}.");
        EXPECTED.put(POISSON + POISSON_AT_CHANGE, DIFFERS);
        KNOWN.put(POISSON + POISSON_AT_CHANGE, "log n! + beta1 log (N younger / N older) for each tip at a change time");
        NOTES.put(POISSON + POISSON_AT_CHANGE, "The trees with a tip exactly at a change time: BEAST X takes the "
                + "size on the younger side there and the reference the size on the older side. Such ages have "
                + "probability 0; this is a convention, not a difference between the densities.");
        EXPECTED.put("Coalescent(populationSize, taxa) vs ConstantPopulationModel", REFERENCE);
        EXPECTED.put("Coalescent(populationSize, dated taxa) vs ConstantPopulationModel", REFERENCE);
        EXPECTED.put("Coalescent(exponentialPopulationFunction, growthRate ≥ 0) vs ExponentialGrowthModel", REFERENCE);
        String neg = "Coalescent(exponentialPopulationFunction, growthRate < 0) vs ExponentialGrowthModel";
        EXPECTED.put(neg, DIFFERS);
        KNOWN.put(neg, "log Z, Z the probability that the coalescent completes");
        NOTES.put(neg, "BEAST X = reference + log Z, with Z < 1 the probability that the coalescent "
                + "completes, which depends on the tip ages and the parameters: BEAST X's density integrates to Z, "
                + "the reference divides by it. When the growth rate or the size is sampled the posterior is "
                + "multiplied by Z on the negative side only.");
        EXPECTED.put("Expansion: Coalescent(exponentialPopulationFunction, ancestralPopulationSize) vs ExpansionModel",
                REFERENCE);
        EXPECTED.put("Coalescent(logisticPopulationFunction, growthRate ≥ 0) vs LogisticGrowthModel", REFERENCE);
        EXPECTED.put("Coalescent(logisticPopulationFunction, growthRate < 0) vs LogisticGrowthModel", REFERENCE);
        String plateau = "exponential plateau: Coalescent(expansionPopulationFunction) vs ExponentialConstantModel";
        EXPECTED.put(plateau, DIFFERS);
        NOTES.put(plateau, "dr.evolution.coalescent.ExpConstant extends ExponentialGrowth and inherits its "
                + "getIntegral, (e^{r b} - e^{r a}) / (r N0), which CoalescentLikelihood uses: on the plateau the "
                + "integral of 1/N is that of the exponential. BEAST X is the reference, as for its other coalescent priors, on the trees with "
                + "fewer than two lineages during the plateau (dated2, dated3, dated4, and dated5 when the plateau is short) and on no other.");
        EXPECTED.put("SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkylineLikelihood", REFERENCE);
        THROWS.put("SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkylineLikelihood on two",
                "java.lang.ArrayIndexOutOfBoundsException");
        NOTES.put("SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkylineLikelihood",
                "On a tree of two taxa at the present BayesianSkylineLikelihood throws an ArrayIndexOutOfBoundsException "
                + "(OldAbstractCoalescentLikelihood.getTreeIntervals) and gives no value; on two taxa of different ages "
                + "and on every larger tree it is the reference.");
        String piece = "SkylineCoalescent(populationSizes, changeTimes) vs PiecewisePopulationModel";
        String pieceDated = "SkylineCoalescent(populationSizes, changeTimes, dated taxa) vs PiecewisePopulationModel";
        EXPECTED.put(piece, REFERENCE);
        EXPECTED.put(pieceDated, REFERENCE);
        for (String f : new String[]{piece, pieceDated}) {
            EXPECTED.put(f + ", a coalescence at a change time", CONSTANT);
            NOTES.put(f + ", a coalescence at a change time", "One tree, with a coalescence exactly at a change "
                    + "time: BEAST X takes the size on the younger side there and the reference the size on the older "
                    + "side, so they differ by the log of the ratio of the two sizes (log 4 here). Such trees have "
                    + "probability 0; this is a convention, not a difference between the densities.");
        }
    }

    static {
        EXPECTED.put(MSC, REFERENCE);
        NOTES.put(MSC, "SpeciesTreeModel with constantPopulation has one size for each node of the species tree, the "
                + "species first and then the internal nodes by in-order traversal, and a pair of lineages coalesces at "
                + "the rate 1/(ploidy × size): the check gives it the sizes of the case, in that order, and ploidy 1. "
                + "Without constantPopulation, its default, the size is linear along each branch.");
        EXPECTED.put(MSC_EMPTY, NO_VALUE);
        NOTES.put(MSC_EMPTY, "SpeciesBindings refuses a gene tree with no individual of one of the species: \"Every "
                + "gene tree must contain at least one tip from each species\".");
        EXPECTED.put(MSC_DATED, DIFFERS);
        KNOWN.put(MSC_DATED, "-(age of the later sample - age of the bottom of the branch) / populationSize of the "
                + "branch, for the species with two individuals");
        NOTES.put(MSC_DATED, "Two individuals of one species sampled at different ages: MultiSpeciesCoalescent does not "
                + "read the ages of the tips of the gene tree, and counts the pair as present in the branch of the "
                + "species from the bottom of the branch, where the reference counts it from the age of the later "
                + "sample. BEAST X is the reference less that time over the population size of the branch. "
                + "SpeciesBindings asserts that the tips of a gene tree are at age 0, and with Java's assertions off, "
                + "the default, such a tree is accepted (beast-dev/beast-mcmc#1331).");
    }

    static {
        String moved = " EfficientBirthDeathLikelihood moves a node exactly at a change time by a random amount of up "
                + "to 1e-5, to the one side or the other, when it is constructed: the value is that of the tree with "
                + "the node moved, and the birth rate is that of the epoch the node is moved to. The reference takes "
                + "the rate of the older epoch.";
        String ancestors = "log (2 birthRate p0) at the age of each sampled ancestor, p0 the probability of no sample";
        for (boolean at : new boolean[]{false, true}) {
            String prior = EPOCHS + (at ? AT_CHANGE : "") + " vs EpisodicBirthDeathSamplingModel(r = 0";
            String nodes = at ? " + the change of log (birthRate q) at each node moved" : "";
            for (boolean condition : new boolean[]{false, true}) {
                String f = "FossilizedBirthDeath given the taxa and ages, origin" + prior
                        + (condition ? ", conditioned)" : ")");
                EXPECTED.put(f, DIFFERS);
                KNOWN.put(f, (condition ? "logTaxaDensity + log n! - (n-1) log 2 + " : "logNormaliser + ") + ancestors + nodes);
                NOTES.put(f, "The birth, death and sampling rates by epoch, from the present backwards, with the change "
                        + "times as grids, and the sampling probability that of the present and 0 at each change time. "
                        + "As with constant rates: on the trees with no sampled ancestor the model is the density of "
                        + "the tree and the sampling ages jointly" + (condition ? ", given a sample" : "")
                        + "; it gives no density of a sampled ancestor, which it takes for a tip on a branch of length "
                        + "zero below a branching. The amount at a sampled ancestor is computed in the check from the "
                        + "functions by epoch and is not a value of the suite." + (at ? moved : ""));
            }
            for (boolean condition : new boolean[]{false, true}) {
                String joint = EPOCHS_JOINT + prior + (condition ? ", conditioned)" : ")");
                EXPECTED.put(joint, DIFFERS);
                KNOWN.put(joint, "log n! - (n-1) log 2 + " + ancestors + (condition ? "" : " + log (1 - p0(origin))") + nodes);
                NOTES.put(joint, JOINT_REFERENCE + "On the trees with no sampled ancestor the model "
                        + (condition ? "" : "not conditioned on a sample ") + "is that plus log n! - (n-1) log 2"
                        + (condition ? ", as with constant rates" : " + log (1 - p0(origin))")
                        + ". It gives no density of a sampled ancestor, and differs on the trees with one. "
                        + (condition ? "" : "Not conditioned it is a density of another law, whose law of the taxa is not "
                        + "proved. ") + "The amounts beyond log n! - (n-1) log 2 are computed in the check from the functions "
                        + "by epoch and are not values of the suite." + (at ? moved : ""));
            }
        }
        // the birth-death prior with rates by epoch and no sampling through time
        String count = "log n! - (n-1) log 2 + ";
        String where = ", T the origin, g the density of a lineage (1/4 at the present) and u the integral of birthRate g "
                + "from the present. This amount is computed in the check from the functions by epoch and is not a value of "
                + "the suite, where no law of the number of taxa without a condition on a sample is proved";
        String rounded = " A branching at a change time is above it by the rounding of the heights on these trees, and "
                + "has the birth rate of the older epoch, as in the reference; one exactly at a change time would be moved, "
                + "as in the fossilized families.";
        for (boolean condition : new boolean[]{false, true}) {
            String vs = PSI_0 + (condition ? ", conditioned)" : ")");
            String law = condition ? "logTaxaDensity" : "log ((4 rho)^n g(T) u(T)^(n-1))";
            String f = BD_ORIGIN + EPOCHS + vs;
            EXPECTED.put(f, DIFFERS);
            KNOWN.put(f, count + law);
            NOTES.put(f, "The birth and death rates by epoch, from the present backwards, with the change times as "
                    + "grids, the sampling rate 0 and the sampling probability that of the present and 0 at each "
                    + "change time. The model is the density of the tree and its number of tips jointly, given the "
                    + "origin" + (condition ? " and a sample" : "") + ", where the reference is given the number of "
                    + "taxa, and it has not the 1/n! of the labellings: BEAST X = reference + " + count + law
                    + (condition ? ", logTaxaDensity the log of the probability of the number of taxa given the origin and a "
                    + "sample" : where) + "." + rounded);
            EXPECTED.put(BD_ORIGIN + EPOCHS + EQUAL + vs, NO_VALUE);
            NOTES.put(BD_ORIGIN + EPOCHS + EQUAL + vs, "With deathRate = birthRate and no sampling through time in an "
                    + "epoch, the youngest here, the model gives NaN.");
        }
        String joint = BD_COUNT + EPOCHS + PSI_0 + ", conditioned)";
        EXPECTED.put(joint, CONSTANT);
        CONSTANTS.put(joint, CONSTANTS.get(BD_JOINT));
        NOTES.put(joint, "BEAST X = reference + log (n!/2^(n-1)), as with constant rates. The reference is the birth-death "
                + "prior given the origin and the number of taxa times the probability of that number given the origin "
                + "and a sample: logDensity + logTaxaDensity." + rounded);
        EXPECTED.put(BD_COUNT + EPOCHS + EQUAL + PSI_0 + ", conditioned)", NO_VALUE);
        NOTES.put(BD_COUNT + EPOCHS + EQUAL + PSI_0 + ", conditioned)", "With deathRate = birthRate and no sampling "
                + "through time in an epoch, the youngest here, the model gives NaN.");
        EXPECTED.put(EPOCHS_ABOVE_ROOT, DIFFERS);
        KNOWN.put(EPOCHS_ABOVE_ROOT, "logNormaliser + " + ancestors + " - log (1 - p(origin)), p the value the model has "
                + "for p0");
        EXPECTED.put(EPOCHS_JOINT_ABOVE_ROOT, DIFFERS);
        KNOWN.put(EPOCHS_JOINT_ABOVE_ROOT, "log n! - (n-1) log 2 + " + ancestors + " + log ((1 - p0(origin)) / (1 - "
                + "p(origin))), p the value the model has for p0");
        String wrong = "With a change time between the root and the origin the model conditions on a sample "
                + "with a wrong probability. processOrigin leaves the model at the epoch of the origin, and "
                + "logConditioningProbability starts again from the epoch of the root: for the probability of no sample "
                + "at the first change time above the root it uses the birth, death and sampling rates of the epoch of "
                + "the origin, and the constants A and B computed from them, over the length of the epoch of the root, "
                + "where the constants of the epoch of the root belong; the epochs above are computed from that value. "
                + "The value is not the density given a sample, and it changes with the change time when the rates are "
                + "the same in every epoch. Not conditioned, the model has no such error, and these cases are in the "
                + "families of the others (beast-dev/beast-mcmc#1332). The amounts at a sampled ancestor and of the "
                + "condition are computed in the check from the functions by epoch and are not values of the suite.";
        NOTES.put(EPOCHS_ABOVE_ROOT, wrong);
        NOTES.put(EPOCHS_JOINT_ABOVE_ROOT, JOINT_REFERENCE + wrong);
    }

    /**
     * The functions of the birth-death-sampling process with rates by epoch, from the present
     * backwards, a change time in the older epoch: used for the amounts of {@link #KNOWN} that are no value of
     * the suite, the density of the taxa made of them held to logTaxaDensity ({@link #checkTaxa}), and
     * written from the equations of the reference ({@code PhyloLean/Exec/EpochBD.lean}), not from
     * BEAST X, in the form that divides by nothing that vanishes at a sampling rate of 0 or at equal
     * birth and death rates. {@code p0} is the probability that a lineage leaves no sample, {@code q} the
     * density of a lineage, 1 at the present: 4 g of the reference, and {@code u} the integral of
     * {@code lambda g} from the present.
     */
    record Epochs(double[] lam, double[] mu, double[] psi, double[] times, double rho) {
        int epoch(double t) {
            int j = 0;
            while (j < times.length && t >= times[j]) j++;
            return j;
        }

        double lambda(double t) {
            return lam[epoch(t)];
        }

        /** The start of an epoch. */
        double start(int j) {
            return j == 0 ? 0 : times[j - 1];
        }

        /** p0 at the time s after the start of a stretch with the rates of epoch j, from its value at the
         * start, the log of the factor of q over the stretch, and the integral of lambda g over it for
         * g = 1/4 at its start. */
        double[] step(int j, double p0, double s) {
            double l = lam[j], f = psi[j], x = l - mu[j] - f, some = 1 - p0;
            double c = Math.sqrt(x * x + 4 * l * f), e = Math.exp(-c * s);
            double area = c > 0 ? -Math.expm1(-c * s) / (2 * c) : s / 2;
            double beta = e + (c - x + 2 * l * some) * area;
            return new double[]{1 - (some * e + (2 * f + some * (c + x)) * area) / beta,
                    -c * s - 2 * Math.log(beta), l * area / (2 * beta)};
        }

        /** p0, log q and u at the age t. */
        double[] at(double t) {
            double p0 = 1 - rho, logQ = 0, u = 0;
            for (int j = 0; ; j++) {
                boolean last = j == epoch(t);
                double[] v = step(j, p0, (last ? t : times[j]) - start(j));
                p0 = v[0];
                u += Math.exp(logQ) * v[2];
                logQ += v[1];
                if (last) return new double[]{p0, logQ, u};
            }
        }

        /** The log of the probability of n sampled tips at the present given the origin, with no
         * sampling through time, and with no condition on a sample. */
        double logCount(double origin, int n) {
            double[] v = at(origin);
            return n * Math.log(4 * rho) + v[1] - Math.log(4) + (n - 1) * Math.log(v[2]);
        }

        /** What the model conditions with for p0 at the origin: at the first change time above the root,
         * p0 by the rates of the epoch of the origin, from p0 at the start of that epoch, over the
         * length of the epoch of the root; from there on by the rates of each epoch. It is p0 when the
         * root and the origin are in one epoch. */
        double conditioningP0(double root, double origin) {
            int i = epoch(root), last = epoch(origin);
            if (i == last) return at(origin)[0];
            double p = step(last, at(start(last))[0], start(i + 1) - start(i))[0];
            for (int j = i + 1; j < last; j++) p = step(j, p, start(j + 1) - start(j))[0];
            return step(last, p, origin - start(last))[0];
        }

        /** What the tree model as the likelihood holds it adds to the log of the product of the factors of
         * the tree: log (2 λ p0) for the node of a sampled ancestor, which the model takes for a
         * branching and a tip, and the change of log (λ q) for a node that was moved. */
        double excess(Tree given, Tree held) {
            double sum = 0;
            for (int i = 0; i < given.getInternalNodeCount(); i++) {
                NodeRef node = given.getInternalNode(i);
                double x = onChange(given.getNodeHeight(node)), y = heldHeight(given, node, held);
                sum += Math.log(lambda(y)) + at(y)[1] - at(x)[1];
                boolean ancestor = false;
                for (int k = 0; k < given.getChildCount(node); k++) {
                    NodeRef child = given.getChild(node, k);
                    ancestor |= given.isExternal(child) && Math.abs(given.getNodeHeight(child) - x) < 1e-9;
                }
                sum += ancestor ? Math.log(2 * at(x)[0]) : -Math.log(lambda(x));
            }
            return sum;
        }

        /** The height, or the change time within rounding of it. */
        double onChange(double x) {
            for (double t : times) if (Math.abs(x - t) < 1e-9) return t;
            return x;
        }

        /** The height in the tree model of the node with the same taxa below it. */
        static double heldHeight(Tree given, NodeRef node, Tree held) {
            java.util.Set<String> taxa = dr.evolution.tree.TreeUtils.getDescendantLeaves(given, node);
            return held.getNodeHeight(dr.evolution.tree.TreeUtils.getCommonAncestorNode(held, taxa));
        }
    }

    /** Holds the log-density of the taxa given a sample, computed in the check from {@link Epochs}, to the
     * logTaxaDensity of the case. */
    static void checkTaxa(Map<String, Object> c, double computed, List<String> errors) {
        if (!(Math.abs(computed - (Double) c.get("logTaxaDensity")) < TOL))
            errors.add("the density of the taxa of " + c.get("distribution") + " on " + c.get("tree") + ": " + computed
                    + " computed in the check, " + c.get("logTaxaDensity") + " in the reference");
    }

    record Row(String family, String tree, int n, double unoriented, double oriented, double beast) {}

    static Parameter p(double x) {
        return new Parameter.Default(x);
    }

    /** The families of {@link #EXPECTED} that may have no case compared, each with the reason: none.
     * A family with no case compared fails the check under --strict. */
    static Map<String, String> absent() {
        return Map.of();
    }

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("usage: BeastXCheck reference-densities.json [--strict] [--json report.json]");
            System.exit(2);
        }
        List<String> options = List.of(args).subList(1, args.length);
        boolean strict = options.contains("--strict");
        String jsonPath = options.contains("--json") ? options.get(options.indexOf("--json") + 1) : null;
        Object json = new Json(Files.readString(Path.of(args[0]))).value();
        // the difference from the reference of a row of a family of KNOWN: the logNormaliser of its case
        @SuppressWarnings("unchecked") Map<String, Object>[] current = new Map[1];
        Map<Row, Double> known = new java.util.IdentityHashMap<>();
        // the bound on the difference of a row of a family of LOSES_DIGITS
        Map<Row, Double> bounds = new java.util.IdentityHashMap<>();
        List<Row> rows = new ArrayList<>() {
            @Override public boolean add(Row r) {
                Object z = current[0] == null ? null : current[0].get("logNormaliser");
                if (KNOWN.containsKey(r.family) && z != null) known.put(r, (Double) z);
                LosesDigits lost = LOSES_DIGITS.get(r.family);
                if (lost != null) {
                    @SuppressWarnings("unchecked") Map<String, Object> q = (Map<String, Object>) current[0].get("arguments");
                    bounds.put(r, lost.bound(r.n, num(q, "birthRate"), num(q, "deathRate")));
                }
                return super.add(r);
            }
        };
        Map<String, Integer> skipped = new LinkedHashMap<>();
        List<String> errors = new ArrayList<>();
        Map<String, Integer> threw = new LinkedHashMap<>();
        for (Object o : (List<?>) json) {
            @SuppressWarnings("unchecked") Map<String, Object> c = (Map<String, Object>) o;
            current[0] = c;
            if (((String) c.get("distribution")).endsWith(".PreferentialPoissonTaxa")) {
                // a law of the number of taxa and their ages: BNPRSamplingLikelihood as it returns it,
                // on the cases whose window ends at the oldest taxon
                @SuppressWarnings("unchecked") Map<String, Object> q = (Map<String, Object>) c.get("arguments");
                String name = (String) c.get("tree");
                try {
                    Tree tree = tree((String) c.get("newick"));
                    int n = tree.getExternalNodeCount();
                    double oldest = 0;
                    for (int i = 0; i < n; i++) oldest = Math.max(oldest, tree.getNodeHeight(tree.getExternalNode(i)));
                    if (Math.abs(num(q, "window") - oldest) > 1e-12) {
                        skipped.merge("the Poisson taxa law on a window that ends after the oldest taxon "
                                + "(BNPRSamplingLikelihood takes no window)", 1, Integer::sum);
                        continue;
                    }
                    double b0 = num(q, "beta0"), b1 = num(q, "beta1"), ref = (Double) c.get("logDensity");
                    double[] theta = doubles(q.get("populationSizes")), times = doubles(q.get("changeTimes"));
                    double[] epochs = new double[Math.max(times.length, 1)];
                    epochs[0] = 1;
                    for (int i = 0; i < times.length; i++) epochs[i] = times[i] - (i == 0 ? 0 : times[i - 1]);
                    DemographicModel model = times.length == 0 ? new ConstantPopulationModel(p(theta[0]), U)
                            : new PiecewisePopulationModel("piecewise", new Parameter.Default(theta), epochs, false, U);
                    double v = new BNPRSamplingLikelihood(tree, new Parameter.Default(new double[]{b0, b1}), model,
                            epochs, null, null, null).getLogLikelihood();
                    // a tip exactly at a change time: BEAST X takes the size on the younger side there
                    // and the reference the size on the older side
                    double atChange = 0;
                    boolean any = false;
                    for (int i = 0; i < n; i++) {
                        for (int j = 0; j < times.length; j++) {
                            if (Math.abs(tree.getNodeHeight(tree.getExternalNode(i)) - times[j]) < 1e-9) {
                                atChange += b1 * (Math.log(theta[j]) - Math.log(theta[j + 1]));
                                any = true;
                            }
                        }
                    }
                    Row r = new Row(POISSON + (any ? POISSON_AT_CHANGE : ""), name, n, ref, ref, v);
                    rows.add(r);
                    known.put(r, logFactorial(n) + atChange);
                } catch (Throwable e) {
                    System.out.printf("ERROR %s on %s: %s%n", POISSON, name, e);
                    errors.add(POISSON + " on " + name + ": " + e);
                }
                continue;
            }
            if (!c.containsKey("logDensityOriented")) continue;   // not a tree prior
            @SuppressWarnings("unchecked") Map<String, Object> a = (Map<String, Object>) c.get("arguments");
            String dist = ((String) c.get("distribution")).replaceAll(".*\\.", "");
            String name = (String) c.get("tree");
            Tree tree = tree((String) c.get("newick"));
            int n = tree.getExternalNodeCount();
            double un = (Double) c.get("logDensity"), or = (Double) c.get("logDensityOriented");
            String family = null;
            try {
                if (dist.equals("Yule")) {
                    for (Gernhard08BirthDeathModel.TreeType t : new Gernhard08BirthDeathModel.TreeType[]{
                            Gernhard08BirthDeathModel.TreeType.UNSCALED, Gernhard08BirthDeathModel.TreeType.LABELED}) {
                        family = "Yule(birthRate, taxa) vs Gernhard08BirthDeathModel as Yule, type " + t;
                        Gernhard08BirthDeathModel m = new Gernhard08BirthDeathModel(p(num(a, "birthRate")), null, null, t, U);
                        rows.add(new Row(family, name, n, un, or, speciation(tree, m)));
                    }
                } else if (dist.equals("Coalescent") && a.get("populationSize") instanceof Double theta) {
                    family = (a.containsKey("taxa") ? "Coalescent(populationSize, dated taxa)"
                            : "Coalescent(populationSize, taxa)") + " vs ConstantPopulationModel";
                    rows.add(new Row(family, name, n, un, or, coalescent(tree, new ConstantPopulationModel(p(theta), U))));
                } else if (dist.equals("Coalescent")) {
                    String f = (String) a.get("populationSize");
                    Map<String, Double> q = named(f);
                    if (f.startsWith("exponentialPopulationFunction") && !q.containsKey("ancestralPopulationSize")) {
                        double g = q.get("growthRate");
                        family = "Coalescent(exponentialPopulationFunction, growthRate "
                                + (g < 0 ? "< 0" : "≥ 0") + ") vs ExponentialGrowthModel";
                        rows.add(new Row(family, name, n, un, or, coalescent(tree,
                                new ExponentialGrowthModel(p(q.get("populationSize")), p(g), U, true))));
                    } else if (f.startsWith("exponentialPopulationFunction")) {
                        double n0 = q.get("populationSize"), na = q.get("ancestralPopulationSize");
                        if (na > n0) {
                            skipped.merge("Expansion with ancestralPopulationSize > populationSize (ExpansionModel "
                                    + "takes the ancestral size as a proportion ≤ 1)", 1, Integer::sum);
                        } else {
                            family = "Expansion: Coalescent(exponentialPopulationFunction, ancestralPopulationSize) "
                                    + "vs ExpansionModel";
                            // ExpansionModel takes the ancestral size as a proportion of the present size
                            rows.add(new Row(family, name, n, un, or, coalescent(tree,
                                    new ExpansionModel(p(n0), p(na / n0), p(q.get("growthRate")), U, true))));
                        }
                    } else if (f.startsWith("logisticPopulationFunction")) {
                        // PhyloSpec: N(u) = K / (1 + e^{g (u - τ)}). BEAST X: N(u) = N0 (1 + c) / (1 + c e^{g u}),
                        // c = 1 / (e^{g t50} - 2): so c = e^{-g τ}, N0 = K / (1 + c), t50 = log(2 + 1/c) / g
                        double g = q.get("growthRate"), tau = q.get("inflectionAge"), k = q.get("carryingCapacity");
                        double cc = Math.exp(-g * tau);
                        family = "Coalescent(logisticPopulationFunction, growthRate " + (g < 0 ? "< 0" : "≥ 0")
                                + ") vs LogisticGrowthModel";
                        rows.add(new Row(family, name, n, un, or, coalescent(tree, new LogisticGrowthModel(
                                p(k / (1 + cc)), p(g), p(Math.log(2 + 1 / cc) / g), 0.5, U, true))));
                    } else if (f.startsWith("expansionPopulationFunction") && !q.containsKey("ancestralPopulationSize")) {
                        // growth at rate g up to the size N_C, reached at age x and kept since:
                        // ExponentialConstantModel has N0 e^{-g t} before age x, so N0 = N_C e^{g x}
                        double nc = q.get("populationSize"), g = q.get("growthRate"), x = q.get("transitionAge");
                        family = "exponential plateau: Coalescent(expansionPopulationFunction) vs ExponentialConstantModel";
                        rows.add(new Row(family, name, n, un, or, coalescent(tree,
                                new ExponentialConstantModel(p(nc * Math.exp(g * x)), p(g), p(x), U))));
                    } else {
                        skipped.merge("Coalescent(" + f.replaceAll("\\(.*", "")
                                + (q.containsKey("ancestralPopulationSize") ? ", ancestralPopulationSize" : "")
                                + ")", 1, Integer::sum);
                    }
                } else if (dist.equals("SkylineCoalescent") && a.containsKey("groupSizes")) {
                    family = "SkylineCoalescent(populationSizes, groupSizes) vs BayesianSkylineLikelihood";
                    double[] theta = doubles(a.get("populationSizes"));
                    int[] g = ints(a.get("groupSizes"));
                    Parameter gs = new Parameter.Default(g.length);
                    for (int i = 0; i < g.length; i++) gs.setParameterValue(i, g[i]);
                    BayesianSkylineLikelihood m = new BayesianSkylineLikelihood(tree, new Parameter.Default(theta), gs,
                            BayesianSkylineLikelihood.STEPWISE_TYPE);
                    rows.add(new Row(family, name, n, un, or, m.getLogLikelihood()));
                } else if (dist.equals("SkylineCoalescent")) {
                    family = "SkylineCoalescent(populationSizes, changeTimes" + (a.containsKey("taxa") ? ", dated taxa" : "")
                            + ") vs PiecewisePopulationModel";
                    double[] theta = doubles(a.get("populationSizes")), times = doubles(a.get("changeTimes"));
                    if (times.length == 0) {
                        family = null;
                        skipped.merge("SkylineCoalescent(populationSizes, changeTimes) with one size and no change time "
                                + "(PiecewisePopulationModel fails without an epoch)", 1, Integer::sum);
                    } else {
                        boolean atChange = false;
                        for (int i = 0; i < tree.getInternalNodeCount(); i++) {
                            for (double t : times) {
                                atChange |= Math.abs(tree.getNodeHeight(tree.getInternalNode(i)) - t) < 1e-9;
                            }
                        }
                        if (atChange) family += ", a coalescence at a change time";
                        double[] epochs = new double[times.length];
                        for (int i = 0; i < times.length; i++) epochs[i] = times[i] - (i == 0 ? 0 : times[i - 1]);
                        rows.add(new Row(family, name, n, un, or, coalescent(tree,
                                new PiecewisePopulationModel("piecewise", new Parameter.Default(theta), epochs, false, U))));
                    }
                } else if (dist.equals("BirthDeath")) {
                    double b = num(a, "birthRate"), d = num(a, "deathRate"), rho = num(a, "samplingProbability");
                    boolean root = a.containsKey("rootAge");
                    if (root && rho != 1) {
                        skipped.merge("BirthDeath(…, rootAge) with samplingProbability < 1 (Gernhard08BirthDeathModel "
                                + "refuses conditionalOnRoot with a sampling probability)", 1, Integer::sum);
                    } else if (b <= d) {
                        skipped.merge("BirthDeath with deathRate ≥ birthRate (Gernhard08BirthDeathModel has "
                                + "birthDiffRate > 0)", 1, Integer::sum);
                    } else {
                        for (Gernhard08BirthDeathModel.TreeType t : new Gernhard08BirthDeathModel.TreeType[]{
                                Gernhard08BirthDeathModel.TreeType.UNSCALED, Gernhard08BirthDeathModel.TreeType.LABELED}) {
                            family = (root ? "BirthDeath(…, rootAge)" : "BirthDeath(…, taxa)") + (near(b, d) ? NEAR : "")
                                    + " vs Gernhard08BirthDeathModel" + (root ? "(conditionalOnRoot)" : "") + ", type " + t;
                            Gernhard08BirthDeathModel m = new Gernhard08BirthDeathModel("birthDeath", p(b - d), p(d / b),
                                    root ? null : p(rho), t, U, root);
                            rows.add(new Row(family, name, n, un, or, speciation(tree, m)));
                        }
                    }
                } else if (dist.equals("FossilizedBirthDeathGivenOrigin")) {
                    // EpisodicBirthDeathSamplingModel at treatment probability 0, on every tree, those
                    // with a sampled ancestor (a branch of length zero) included; its value is compared
                    // as it is
                    double lam = num(a, "speciationRate"), mu = num(a, "extinctionRate");
                    double psi = num(a, "serialSamplingRate"), rho = num(a, "samplingProbability");
                    double t0 = num(a, "origin");
                    for (boolean condition : new boolean[]{false, true}) {
                        family = "FossilizedBirthDeath given the taxa and ages, origin vs "
                                + "EpisodicBirthDeathSamplingModel(r = 0" + (condition ? ", conditioned" : "") + ")";
                        EpisodicBirthDeathSamplingModel m = new EpisodicBirthDeathSamplingModel(p(lam), p(mu),
                                p(psi), p(0.0), p(rho), p(t0), condition, 1, Double.POSITIVE_INFINITY, U);
                        m.setupTimeline(null);
                        double v = new EfficientBirthDeathLikelihood(new DefaultTreeModel(tree), m, null, "fbd")
                                .getLogLikelihood();
                        rows.add(new Row(family, name, n, un, or, v));
                        // the conditioned value against the density of the tree and the taxa jointly,
                        // given a sample
                        if (condition) {
                            double taxa = (Double) c.get("logTaxaDensity");
                            rows.add(new Row(FOSSIL_JOINT, name, n, un + taxa, or + taxa, v));
                        }
                    }
                } else if (dist.equals("FossilizedBirthDeathEpochsGivenOrigin")) {
                    // the same model with its parameters by epoch, which it takes from the present backwards
                    // as the case has them, and the change times as the grids of the XML element, the start
                    // of each epoch from 0; its sampling probability is that at the start of each epoch, 0
                    // but at the present
                    Epochs q = new Epochs(doubles(a.get("speciationRates")), doubles(a.get("extinctionRates")),
                            doubles(a.get("serialSamplingRates")), doubles(a.get("changeTimes")),
                            num(a, "samplingProbability"));
                    int k = q.times.length + 1;
                    double t0 = num(a, "origin"), norm = (Double) c.get("logNormaliser");
                    double taxa = (Double) c.get("logTaxaDensity"), labels = logFactorial(n) - (n - 1) * Math.log(2);
                    double some = Math.log(1 - q.at(t0)[0]);
                    checkTaxa(c, norm - labels - some, errors);
                    double[] starts = new double[k], rhos = new double[k];
                    System.arraycopy(q.times, 0, starts, 1, k - 1);
                    rhos[0] = q.rho;
                    boolean atChange = false;
                    for (int i = 0; i < tree.getInternalNodeCount(); i++) {
                        for (double t : q.times) {
                            atChange |= Math.abs(tree.getNodeHeight(tree.getInternalNode(i)) - t) < 1e-9;
                        }
                    }
                    double rootHeight = tree.getNodeHeight(tree.getRoot());
                    boolean above = q.epoch(rootHeight) != q.epoch(t0);
                    String prior = EPOCHS + (atChange ? AT_CHANGE : "") + " vs EpisodicBirthDeathSamplingModel(r = 0";
                    // the likelihood moves a node at a change time at random: the same move in every run
                    dr.math.MathUtils.setSeed(1);
                    for (boolean condition : new boolean[]{false, true}) {
                        family = "FossilizedBirthDeath given the taxa and ages, origin" + prior
                                + (condition ? ", conditioned)" : ")");
                        // a tree with a node at a change time as well is in no recorded family
                        if (condition && above)
                            family = atChange ? family.replace(" vs ", ABOVE_ROOT + " vs ") : EPOCHS_ABOVE_ROOT;
                        EpisodicBirthDeathSamplingModel m = new EpisodicBirthDeathSamplingModel(
                                new Parameter.Default(q.lam), new Parameter.Default(q.mu), new Parameter.Default(q.psi),
                                new Parameter.Default(new double[k]), new Parameter.Default(rhos), p(t0), condition, k,
                                Double.POSITIVE_INFINITY, U);
                        m.setupTimeline(starts);
                        // fixHeights: by default the tree model lengthens a branch of length zero by a
                        // random amount
                        TreeModel held = new DefaultTreeModel("tree", tree, true, false);
                        double v = new EfficientBirthDeathLikelihood(held, m, null, "fbd").getLogLikelihood();
                        double excess = q.excess(tree, held);
                        Row r = new Row(family, name, n, un, or, v);
                        rows.add(r);
                        // what the model has for the log of the probability of a sample: none when it is not
                        // conditioned, and another with a change time between the root and the origin
                        double conditioned = !condition ? 0
                                : above ? Math.log(1 - q.conditioningP0(held.getNodeHeight(held.getRoot()), t0)) : some;
                        known.put(r, (condition && !above ? taxa + labels : norm - conditioned) + excess);
                        // the same value against the density of the tree and the taxa jointly, given a sample
                        r = new Row(family.replace("FossilizedBirthDeath given the taxa and ages, origin", EPOCHS_JOINT),
                                name, n, un + taxa, or + taxa, v);
                        rows.add(r);
                        known.put(r, labels + excess + some - conditioned);
                    }
                } else if (dist.equals("FossilizedBirthDeathEpochsGivenRootAge")) {
                    skipped.merge("the fossilized birth-death prior with rates by epoch, given the root age "
                            + "(EpisodicBirthDeathSamplingModel is given an origin)", 1, Integer::sum);
                } else if (dist.equals("BirthDeathEpochsGivenOrigin")) {
                    // the same model with the sampling rate 0, every tip at the present
                    double[] lam = doubles(a.get("speciationRates")), mu = doubles(a.get("extinctionRates"));
                    Epochs q = new Epochs(lam, mu, new double[lam.length], doubles(a.get("changeTimes")),
                            num(a, "samplingProbability"));
                    int k = lam.length;
                    double t0 = num(a, "origin"), labels = logFactorial(n) - (n - 1) * Math.log(2);
                    double count = q.logCount(t0, n), taxa = (Double) c.get("logTaxaDensity");
                    checkTaxa(c, count - Math.log(1 - q.at(t0)[0]), errors);
                    double[] starts = new double[k], rhos = new double[k];
                    System.arraycopy(q.times, 0, starts, 1, k - 1);
                    rhos[0] = q.rho;
                    boolean equal = false;
                    for (int j = 0; j < k; j++) equal |= lam[j] == mu[j];
                    boolean above = q.epoch(tree.getNodeHeight(tree.getRoot())) != q.epoch(t0);
                    String cases = EPOCHS + (equal ? EQUAL : "");
                    dr.math.MathUtils.setSeed(1);
                    for (boolean condition : new boolean[]{false, true}) {
                        // conditioned, with a change time between the root and the origin, the model has
                        // another value (beast-dev/beast-mcmc#1332): in the suite only with a NaN, and
                        // otherwise in no recorded family
                        String which = condition && above && !equal ? cases + ABOVE_ROOT : cases;
                        String vs = PSI_0 + (condition ? ", conditioned)" : ")");
                        family = BD_ORIGIN + which + vs;
                        EpisodicBirthDeathSamplingModel m = new EpisodicBirthDeathSamplingModel(
                                new Parameter.Default(lam), new Parameter.Default(mu), new Parameter.Default(q.psi),
                                new Parameter.Default(new double[k]), new Parameter.Default(rhos), p(t0), condition, k,
                                Double.POSITIVE_INFINITY, U);
                        m.setupTimeline(starts);
                        TreeModel held = new DefaultTreeModel("tree", tree, true, false);
                        double v = new EfficientBirthDeathLikelihood(held, m, null, "bd").getLogLikelihood();
                        Row r = new Row(family, name, n, un, or, v);
                        rows.add(r);
                        known.put(r, labels + (condition ? taxa : count));
                        if (condition) rows.add(new Row(BD_COUNT + which + vs, name, n, un + taxa, or + taxa, v));
                    }
                } else if (dist.equals("BirthDeathEpochsGivenRootAge") || dist.equals("BirthDeathEpochs")) {
                    skipped.merge("the birth-death prior with rates by epoch, given the root age or with the origin "
                            + "integrated out (EpisodicBirthDeathSamplingModel is given an origin, and "
                            + "Gernhard08BirthDeathModel has one birth rate and one death rate)", 1, Integer::sum);
                } else if (dist.equals("BirthDeathGivenOrigin")) {
                    // the same model with no sampling through time, conditioned: against the prior
                    // given the origin and the number of taxa plus the law of that number
                    double b = num(a, "birthRate"), d = num(a, "deathRate");
                    double rho = num(a, "samplingProbability"), t0 = num(a, "origin");
                    double taxa = (Double) c.get("logTaxaDensity");
                    EpisodicBirthDeathSamplingModel m = new EpisodicBirthDeathSamplingModel(p(b), p(d),
                            p(0.0), p(0.0), p(rho), p(t0), true, 1, Double.POSITIVE_INFINITY, U);
                    m.setupTimeline(null);
                    double v = new EfficientBirthDeathLikelihood(new DefaultTreeModel(tree), m, null, "bd")
                            .getLogLikelihood();
                    rows.add(new Row(b == d ? BD_JOINT_EQ : near(b, d) ? BD_JOINT_NEAR : BD_JOINT, name, n, un + taxa, or + taxa, v));
                } else if (dist.equals("MultispeciesCoalescent")) {
                    Map<String, String> speciesOf = new LinkedHashMap<>();
                    for (String x : ((String) a.get("taxa")).split(",")) {
                        speciesOf.put(x.substring(0, x.indexOf('=')), x.substring(x.indexOf('=') + 1));
                    }
                    Tree speciesTree = tree((String) a.get("speciesTree"));
                    Map<Long, Double> sizes = sizeOfClade(speciesTree, doubles(a.get("populationSizes")));
                    List<String> names = speciesNames(speciesTree);
                    // the tips of each species, and what a pair counted from the bottom of the branch of
                    // its species, and not from the age of its later sample, adds to the log-density
                    boolean dated = false, empty = false;
                    double early = 0;
                    for (int i = 0; i < names.size(); i++) {
                        empty |= !speciesOf.containsValue(names.get(i));
                        double youngest = Double.POSITIVE_INFINITY, oldest = 0;
                        int count = 0;
                        for (int j = 0; j < n; j++) {
                            NodeRef tip = tree.getExternalNode(j);
                            if (!speciesOf.get(tree.getNodeTaxon(tip).getId()).equals(names.get(i))) continue;
                            count++;
                            youngest = Math.min(youngest, tree.getNodeHeight(tip));
                            oldest = Math.max(oldest, tree.getNodeHeight(tip));
                        }
                        if (count < 2 || oldest - youngest < 1e-9) continue;
                        dated = true;
                        double bottom = speciesTree.getNodeHeight(
                                speciesTree.getExternalNode(speciesTree.getTaxonIndex(names.get(i))));
                        // a formula for two individuals: with more there is none here, and the check fails
                        early = count == 2 ? early - (oldest - bottom) / sizes.get(1L << i) : Double.NaN;
                    }
                    family = empty ? MSC_EMPTY : dated ? MSC_DATED : MSC;
                    double value;
                    try {
                        value = multispecies(tree, speciesOf, speciesTree, sizes);
                    } catch (Error e) {
                        // the refusal recorded for a species with no individual is no value; any other is an error
                        if (!empty || e.getMessage() == null || !e.getMessage().startsWith(MSC_REFUSAL)) throw e;
                        System.out.printf("REFUSED %s on %s: %s%n", family, name, e);
                        value = Double.NaN;
                    }
                    Row r = new Row(family, name, n, un, or, value);
                    rows.add(r);
                    if (dated && !empty) known.put(r, early);
                } else if (dist.equals("FossilizedBirthDeath")) {
                    skipped.merge("the fossilized birth-death prior given the root age or with the origin integrated out "
                            + "(EpisodicBirthDeathSamplingModel is given an origin)", 1, Integer::sum);
                } else {
                    skipped.merge(unnamed(dist, a.keySet()), 1, Integer::sum);
                }
            } catch (Throwable e) {
                String thrown = THROWS.get(family + " on " + name);
                if (thrown != null && (e.getClass().getName().equals(thrown) || e.toString().equals(thrown))) {
                    threw.merge(family + " on " + name, 1, Integer::sum);
                } else {
                    System.out.printf("ERROR %s on %s: %s%n", family, name, e);
                    errors.add((family != null ? family : c.get("distribution")) + " on " + name + ": " + e);
                }
            }
        }

        Map<String, List<Row>> families = new LinkedHashMap<>();
        for (Row r : rows) families.computeIfAbsent(r.family, k -> new ArrayList<>()).add(r);
        boolean moved = false;
        List<String> report = new ArrayList<>();
        for (var e : families.entrySet()) {
            System.out.println("\n" + e.getKey());
            System.out.printf("  %-9s %3s %22s %22s %22s %14s %14s%n", "tree", "n", "BEAST", "reference",
                    "oriented", "BEAST-ref.", "BEAST-orient.");
            double worstO = 0, worstU = 0;
            Map<Integer, double[]> byN = new LinkedHashMap<>();   // n -> min, max of BEAST - reference
            for (Row r : e.getValue()) {
                double dO = r.beast - r.oriented, dU = r.beast - r.unoriented;
                worstO = Math.max(worstO, Math.abs(dO));
                worstU = Math.max(worstU, Math.abs(dU));
                double[] mm = byN.computeIfAbsent(r.n, k -> new double[]{dU, dU});
                mm[0] = Math.min(mm[0], dU);
                mm[1] = Math.max(mm[1], dU);
                System.out.printf("  %-9s %3d %22.15f %22.15f %22.15f %14.3e %14.3e%n", r.tree, r.n, r.beast,
                        r.unoriented, r.oriented, dU, dO);
            }
            boolean constant = byN.values().stream().allMatch(mm -> mm[1] - mm[0] < TOL)
                    && !LOSES_DIGITS.containsKey(e.getKey());
            // a value that is not finite is no value; a family with a value on some cases only is in
            // no recorded state
            long none = e.getValue().stream().filter(r -> !Double.isFinite(r.beast)).count();
            String state = none == e.getValue().size() ? NO_VALUE
                    : worstU < TOL ? REFERENCE : worstO < TOL ? ORIENTED : constant ? CONSTANT : DIFFERS;
            if (none > 0 && none < e.getValue().size()) {
                moved = true;
                System.out.println("  !! no value for " + none + " of " + e.getValue().size() + " cases");
            }
            System.out.println("  => " + state);
            report.add("{\"family\": " + quote(e.getKey()) + ", \"qualifier\": " + quote(qualifier(e.getKey()))
                    + ", \"tolerance\": " + TOL + ", \"state\": "
                    + quote(state.equals(REFERENCE) ? "reference" : state.equals(ORIENTED) ? "oriented"
                            : state.equals(CONSTANT) ? "constant" : state.equals(NO_VALUE) ? "novalue" : "differs")
                    + ", \"cases\": " + e.getValue().size()
                    + ", \"constant\": " + quote(state.equals(CONSTANT) && CONSTANTS.containsKey(e.getKey()) ? CONSTANTS.get(e.getKey()).formula : "")
                    + ", \"detail\": \"\""
                    + ", \"note\": " + quote(NOTES.getOrDefault(e.getKey(), "")) + "}");
            if (!state.equals(DIFFERS) && !state.equals(NO_VALUE)) {
                // the reference integrates to 1 over unoriented trees, so this is BEAST's total mass there
                StringBuilder sb = new StringBuilder("     log of the total mass of BEAST's density over unoriented trees:");
                byN.forEach((n, mm) -> sb.append(String.format("  n=%d: %.9f", n, mm[0])));
                System.out.println(sb);
            }
            if (NOTES.containsKey(e.getKey())) System.out.println("     " + NOTES.get(e.getKey()));
            // a family that differs by a known amount: the difference is that amount, case by case
            if (KNOWN.containsKey(e.getKey())) {
                double worst = 0;
                boolean all = true;
                for (Row r : e.getValue()) {
                    Double z = known.get(r);
                    if (z == null) all = false;
                    else worst = Math.max(worst, Math.abs(r.beast - r.unoriented - z));
                }
                if (all && worst < TOL)
                    System.out.printf("     BEAST X - reference = %s, to %.1e%n", KNOWN.get(e.getKey()), worst);
                else {
                    moved = true;
                    System.out.println("  !! the difference is not " + KNOWN.get(e.getKey())
                            + (all ? String.format(": off by up to %.3e", worst) : ": a case has no logNormaliser"));
                }
            }
            Constant constantOf = CONSTANTS.get(e.getKey());
            if (constantOf != null) {
                StringBuilder sb = new StringBuilder("     " + constantOf.formula + ":");
                byN.keySet().forEach(n -> sb.append(String.format("  n=%d: %.9f", n, constantOf.of.applyAsDouble(n))));
                System.out.println(sb);
                if (!byN.entrySet().stream().allMatch(b -> Math.abs(b.getValue()[0] - constantOf.of.applyAsDouble(b.getKey())) < TOL)) {
                    moved = true;
                    System.out.println("  !! the constant is not " + constantOf.formula);
                }
            }
            // a family on which digits are lost: each difference is below its bound, and not all are
            // within the tolerance
            LosesDigits lost = LOSES_DIGITS.get(e.getKey());
            if (lost != null && none == 0) {
                double worst = 0, share = 0;
                for (Row r : e.getValue()) {
                    double off = Math.abs(r.beast - r.unoriented - lost.constant.of.applyAsDouble(r.n));
                    worst = Math.max(worst, off);
                    share = Math.max(share, off / bounds.get(r));
                }
                System.out.printf("     BEAST X differs from the reference%s by up to %.1e, and by up to %.3f of the bound "
                        + "of the case%n", lost.constant == NONE ? "" : " + " + lost.constant.formula, worst, share);
                if (share >= 1) {
                    moved = true;
                    System.out.println("  !! a difference is above its bound");
                }
                if (worst < TOL) {
                    moved = true;
                    System.out.println("  !! every difference is within the tolerance: no digits are lost");
                }
            }
            String want = EXPECTED.get(e.getKey());
            if (want == null || !want.equals(state)) {
                moved = true;
                System.out.println("  !! expected: " + (want == null ? "nothing recorded for this family" : want));
            }
        }
        System.out.println("\nReference cases with no class used here in BEAST X, not compared:");
        skipped.forEach((k, n) -> System.out.println("  " + k + ": " + n + " cases"));
        importedTreeProbe();
        if (jsonPath != null) {
            List<String> skips = new ArrayList<>();
            skipped.forEach((k, n) -> skips.add("{\"what\": " + quote(k) + ", \"cases\": " + n + "}"));
            Files.writeString(Path.of(jsonPath), "{\"engine\": " + quote("BEAST X")
                    + ", \"configuration\": \"\", \"released\": true, \"link\": \"\", \"tolerance\": " + TOL
                    + ", \"version\": " + quote(System.getProperty("beastx.version", ""))
                    + ", \"date\": " + quote(java.time.LocalDate.now().toString())
                    + ",\n \"families\": [\n  " + String.join(",\n  ", report)
                    + "],\n \"skipped\": [\n  " + String.join(",\n  ", skips) + "]}\n");
        }
        // a comparison that is lost is a failure too: a family recorded in EXPECTED with no case
        // compared, unless it is absent for a reason given in absent(), and a case that threw
        Map<String, String> absent = absent();
        List<String> lost = new ArrayList<>();
        for (String family : EXPECTED.keySet())
            if (!families.containsKey(family)) {
                if (absent.containsKey(family))
                    System.out.println("\nNot compared, " + absent.get(family) + ": " + family);
                else lost.add(family);
            }
        if (!lost.isEmpty()) {
            System.out.println("\nRecorded in EXPECTED, with no case compared:");
            lost.forEach(f -> System.out.println("  !! " + f));
        }
        if (!errors.isEmpty()) {
            System.out.println("\nCases that threw an exception, not compared, or whose density of the taxa computed in "
                    + "the check is not their logTaxaDensity:");
            errors.forEach(x -> System.out.println("  !! " + x));
        }
        for (var e : THROWS.entrySet()) {
            Integer k = threw.get(e.getKey());
            if (k != null) {
                System.out.println("\nThrows " + e.getValue() + ", as recorded, on " + k + " cases: " + e.getKey());
            } else {
                System.out.println("\n  !! recorded as throwing " + e.getValue() + ", and did not: " + e.getKey());
                moved = true;
            }
        }
        if (moved) System.out.println("\nA family is not in its recorded state.");
        if (strict && (moved || !lost.isEmpty() || !errors.isEmpty())) System.exit(1);
    }

    /**
     * The tree of a Newick string. NewickImporter takes node heights from the root down, which
     * leaves contemporaneous tips at heights that differ in the last bit; a tip within 1e-12 of
     * age 0 is put at 0, as the reference has it.
     */
    static Tree tree(String newick) throws Exception {
        FlexibleTree tree = new FlexibleTree(new NewickImporter(newick).importNextTree(), true);
        tree.beginTreeEdit();
        for (int i = 0; i < tree.getExternalNodeCount(); i++) {
            if (Math.abs(tree.getNodeHeight(tree.getExternalNode(i))) < 1e-12) {
                tree.setNodeHeight(tree.getExternalNode(i), 0.0);
            }
        }
        tree.endTreeEdit();
        return tree;
    }

    /**
     * Not a comparison with the reference: the tree (((A:0.2,B:0.2):0.3,C:0.5):0.6,(D:0.4,E:0.4):0.7)
     * as NewickImporter gives it has two tips at height 2.2e-16, and CoalescentLikelihood with a
     * size that is not constant returns minus infinity on it, because the integral of 1/N over an
     * interval of that length rounds to 0 (dr.evolution.coalescent.Coalescent).
     */
    static void importedTreeProbe() throws Exception {
        Tree raw = new NewickImporter("(((A:0.2,B:0.2):0.3,C:0.5):0.6,(D:0.4,E:0.4):0.7);").importNextTree();
        double min = 0, max = 0;
        for (int i = 0; i < raw.getExternalNodeCount(); i++) {
            max = Math.max(max, raw.getNodeHeight(raw.getExternalNode(i)));
        }
        java.util.logging.Logger.getLogger("dr.evomodel").setLevel(java.util.logging.Level.OFF);
        System.out.printf("%nTips within rounding of age 0 (not a comparison): on the five-taxon tree as NewickImporter%n"
                + "  gives it (largest tip height %.3g), ExponentialGrowthModel gives %s and ConstantPopulationModel %s%n",
                max, coalescent(raw, new ExponentialGrowthModel(p(1.3), p(0.4), U, true)),
                coalescent(raw, new ConstantPopulationModel(p(1.3), U)));
    }

    static double coalescent(Tree tree, DemographicModel model) {
        return new CoalescentLikelihood(new TreeIntervals(tree), model).getLogLikelihood();
    }

    static double speciation(Tree tree, Gernhard08BirthDeathModel model) {
        return new SpeciationLikelihood(new DefaultTreeModel(tree), model, "speciation").getLogLikelihood();
    }

    /** The species of a species tree by name, in the order of their ranks in a clade. */
    static List<String> speciesNames(Tree speciesTree) {
        List<String> names = new ArrayList<>();
        for (int i = 0; i < speciesTree.getExternalNodeCount(); i++) {
            names.add(speciesTree.getNodeTaxon(speciesTree.getExternalNode(i)).getId());
        }
        names.sort(null);
        return names;
    }

    /** The clade of a node of a species tree: the sum of 2^rank over the species below it. */
    static long clade(Tree speciesTree, NodeRef node, List<String> names) {
        if (speciesTree.isExternal(node)) return 1L << names.indexOf(speciesTree.getNodeTaxon(node).getId());
        long c = 0;
        for (int i = 0; i < speciesTree.getChildCount(node); i++) c |= clade(speciesTree, speciesTree.getChild(node, i), names);
        return c;
    }

    /** The population size of each clade of a species tree: the vector of a case has them in the order
     * of the clades, by number of species and then by the sum of 2^rank over them. */
    static Map<Long, Double> sizeOfClade(Tree speciesTree, double[] sizes) {
        List<String> names = speciesNames(speciesTree);
        List<Long> clades = new ArrayList<>();
        for (int i = 0; i < speciesTree.getNodeCount(); i++) clades.add(clade(speciesTree, speciesTree.getNode(i), names));
        clades.sort(Comparator.<Long>comparingInt(Long::bitCount).thenComparing(Comparator.naturalOrder()));
        if (clades.size() != sizes.length) throw new IllegalArgumentException("one size for each clade");
        Map<Long, Double> q = new LinkedHashMap<>();
        for (int i = 0; i < sizes.length; i++) q.put(clades.get(i), sizes[i]);
        return q;
    }

    /**
     * MultiSpeciesCoalescent of one gene tree at ploidy 1, with a constant size on each branch of the
     * species tree. SpeciesTreeModel reads the size of a species at the index of the species in
     * SpeciesBindings, and that of an internal node at the number of species plus the index
     * setPreorderIndices gives the node; that each node has its size is checked on the model, and that
     * the model has left the gene tree as it was, as it stretches a gene tree that does not fit.
     */
    static double multispecies(Tree geneTree, Map<String, String> speciesOf, Tree speciesTree, Map<Long, Double> sizes) {
        List<String> names = speciesNames(speciesTree);
        TreeModel gene = new DefaultTreeModel(geneTree);
        SpeciesBindings.SPinfo[] species = new SpeciesBindings.SPinfo[names.size()];
        for (int i = 0; i < species.length; i++) {
            List<Taxon> individuals = new ArrayList<>();
            for (int j = 0; j < gene.getExternalNodeCount(); j++) {
                Taxon t = gene.getNodeTaxon(gene.getExternalNode(j));
                if (speciesOf.get(t.getId()).equals(names.get(i))) individuals.add(t);
            }
            species[i] = new SpeciesBindings.SPinfo(names.get(i), individuals.toArray(new Taxon[0]));
        }
        SpeciesBindings bindings = new SpeciesBindings(species, new TreeModel[]{gene}, new double[]{1.0});
        Parameter pops = SpeciesTreeModel.createSplitPopulationsParameter(bindings, 1.0, false, true);
        SpeciesTreeModel model = new SpeciesTreeModel(bindings, pops, null, null, speciesTree, false, false, true);
        int[] order = new int[model.getNodeCount()];
        model.setPreorderIndices(order);
        for (int i = 0; i < model.getNodeCount(); i++) {
            NodeRef node = model.getNode(i);
            pops.setParameterValue(model.isExternal(node) ? model.speciesIndex(node)
                    : names.size() + order[node.getNumber()], sizes.get(clade(model, node, names)));
        }
        for (int i = 0; i < model.getNodeCount(); i++) {
            NodeRef node = model.getNode(i);
            if (model.getNodeDemographic(node).getDemographic(0) != sizes.get(clade(model, node, names)))
                throw new IllegalStateException("a size is not on the branch of its clade");
        }
        if (gene.getNodeHeight(gene.getRoot()) != geneTree.getNodeHeight(geneTree.getRoot()))
            throw new IllegalStateException("SpeciesTreeModel has changed the gene tree");
        return new MultiSpeciesCoalescent(bindings, model).getLogLikelihood();
    }

    /** A JSON string literal. */
    static String quote(String s) {
        return "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n") + "\"";
    }

    static double num(Map<String, Object> a, String k) {
        return (Double) a.get(k);
    }

    static double[] doubles(Object o) {
        return ((List<?>) o).stream().mapToDouble(x -> (Double) x).toArray();
    }

    static int[] ints(Object o) {
        return ((List<?>) o).stream().mapToInt(x -> (int) Math.round((Double) x)).toArray();
    }

    /** The named arguments of a population function written as name(a=1, b=2). */
    static Map<String, Double> named(String f) {
        Map<String, Double> q = new LinkedHashMap<>();
        Matcher m = Pattern.compile("(\\w+)=([^,)]+)").matcher(f);
        while (m.find()) q.put(m.group(1), Double.parseDouble(m.group(2)));
        return q;
    }

    /** A JSON reader for the reference file: objects, arrays, strings and numbers. */
    static final class Json {
        final String s;
        int i = 0;

        Json(String s) {
            this.s = s;
        }

        void ws() {
            while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++;
        }

        Object value() {
            ws();
            char c = s.charAt(i);
            if (c == '{') {
                Map<String, Object> m = new LinkedHashMap<>();
                i++;
                ws();
                while (s.charAt(i) != '}') {
                    String k = (String) value();
                    ws();
                    i++;   // :
                    m.put(k, value());
                    ws();
                    if (s.charAt(i) == ',') i++;
                    ws();
                }
                i++;
                return m;
            }
            if (c == '[') {
                List<Object> l = new ArrayList<>();
                i++;
                ws();
                while (s.charAt(i) != ']') {
                    l.add(value());
                    ws();
                    if (s.charAt(i) == ',') i++;
                    ws();
                }
                i++;
                return l;
            }
            if (c == '"') {
                StringBuilder b = new StringBuilder();
                i++;
                while (s.charAt(i) != '"') {
                    if (s.charAt(i) == '\\') i++;
                    b.append(s.charAt(i++));
                }
                i++;
                return b.toString();
            }
            int j = i;
            while (i < s.length() && "+-.eE0123456789".indexOf(s.charAt(i)) >= 0) i++;
            if (j == i) throw new IllegalStateException("cannot read JSON at " + j);
            return Double.parseDouble(s.substring(j, i));
        }
    }
}
