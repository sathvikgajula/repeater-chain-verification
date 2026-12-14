# Quantum repeater chain verification

Reproducibility materials for *What pairwise link tests certify in quantum repeater chains* by Sathvik Gajula. The model uses simultaneous elementary links and ideal, deterministic Bell swaps with frame correction. A separate analysis treats outcome selection. One statistical cross-check uses published experimental counts.

## Reproduce

Use Python 3.12 with assertions enabled. Run from this directory, preferably in a fresh virtual environment. The CSV files are regenerated in place. Check supplied hashes before running.

    sha256sum -c SHA256SUMS
    python -m pip install -r requirements.txt
    python verify.py
    python pairwise.py
    python operational.py
    python scores.py
    python audit_examples.py

The corresponding reference outputs are checks.txt, pairwise.txt, operational.txt, scores.txt and examples.txt. LP solver and floating-point residuals may vary by platform. Assertions test tolerances. Rational checks use exact arithmetic.

- verify.py constructs the joint measurement operator for two to four links and tests the stronger proper-subset constraints by exact construction and two linear programs. See exact.csv and sensitivity.csv.
- pairwise.py builds lower and upper witnesses and independently optimizes over small chains. In pairwise_witnesses.csv each row gives a mass on the orbit of a label histogram under position permutations and a common permutation of the three nonzero labels.
- operational.py checks the three-link perturbation bounds and records a synthetic path enumeration in graph.csv. The six-node topology is from the [SimDisQ-Net routing example](https://github.com/tyl-99/SimDisQ-Net/blob/81d9a5b2fb94b279e8d8e8e2dcf84650bedc8bfb/examples/02_routing.py). No simulator or hardware performance is inferred.
- scores.py tests the corrected local scores against the whole-word inequalities. The conversion from the fraction of error pairs to the lower-bound term is 2/n times n choose 2, which equals n−1. This script checks 21,824 full words in addition to the pair-level tests.
- audit_examples.py recomputes all 16 ordered pair probabilities directly from the exported orbits.

## Outcome selection and additional checks

Run `bash run_checks.sh` to regenerate all thirteen Python checks and their outputs, including the eight below. The script overwrites local outputs. NumPy and SciPy handle numerical optimization and matrix checks. SymPy supplies exact matrix arithmetic. Each additional script has a matching .txt transcript.

- `verify_calibration.py` constructs noisy endpoint laws with rational arithmetic at lengths through 1,000. It also solves linear programs over full words at 3, 4 and 5 links. Every pair and single-link distribution there has its own absolute-deviation variables.
- `verify_selection_edges.py` checks the character construction directly in the input product Bell basis. For each nontrivial character at three and four links it checks all two-link reductions and every corrected measurement outcome, including the phase cancellation on unchanged links. It tests strict excursions for two choices of filter and both bounds, and a rational three-link crossing.
- `verify_resources.py` checks the CHSH expressions, measurement inequalities for relative entropy, product cases and retention bounds with deterministic random seeds.
- `verify_filters.py` projects six-qubit Pauli perturbations exactly for every nontrivial character and all 16 swap records. It checks all 65,534 nonempty proper subsets of records and the Pauli support argument at lengths 3 through 8.
- `verify_protocol.py` tests physical density matrices at three and four links, including bilateral dephasing, two acceptance rules per character and the partial-transpose spectra of the retained states. The deterministic rule keeps the positive records. The randomized rule also keeps a quarter of negative records in expectation.
- `verify_repeater_postselection.py` constructs both rational six-qubit inputs at f = 13/16. It verifies positivity, all pair marginals, each corrected output matrix and its probability, and the separable decomposition for the positive-sign group.
- `check_swap_witness.py` recalculates the three-basis statistic using the published Fig. 2(b) counts in [Fernández et al., arXiv:2611.41647v1](https://arxiv.org/abs/2611.41647v1). It numerically optimizes a binomial tail under their count model. The estimated standard error and the Gaussian equivalent of that tail answer different questions. This check uses published counts, without a new measurement or a guarantee of a global numerical optimum.
- `verify_parity.py` checks the single-cube and joint linear programs at lengths 2 through 8.

The main certificates average all corrected outcomes. Postselection tests concern ideal complete Bell measurements with an acceptance probability depending only on their record. No loss model, device-independent security statement or hardware performance estimate is inferred.

## Lean

Install Elan and Python 3. Run `bash run_lean.sh` from a clean checkout. The first two files use Lean's default imports. The last requires Mathlib. Both releases are pinned to v4.37.0-rc2. The script writes compiler output under `build/` and checks every public theorem's transitive axiom report with `audit.py`.

| Source | Public theorems | Scope |
| --- | ---: | --- |
| [Repeater.lean](Repeater.lean) | 10 | Counting inequalities, integer mixtures and four finite witnesses |
| [RepeaterCore.lean](RepeaterCore.lean) | 36 | Bell-label parity, cleared moment bounds, fixed-count color profiles, ordered-pair tables, discrete Abel summation, acceptance bounds and the 13/16 split |
| [Network.lean](Network.lean) | 23 | Bounds for real weights, the two calibration regimes, endpoint arithmetic, score and CHSH identities, a subset inequality and selection bounds |

The count of 69 includes overlapping results and auxiliary lemmas. The list does not constitute an end-to-end formalization. In particular, the quantum reduction, general attainability proofs, entropy argument and conditional output states require the mathematical arguments in the paper. The audit allows only propext, Classical.choice and Quot.sound. The code and tests were developed with assistance from OpenAI ChatGPT.
