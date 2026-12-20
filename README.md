![Neo Quipus: A Calculus of Evidence and Decisions](neo-quipus.png)

[Victor H. Aguiar](https://vaguiarl.github.io/) · Department of Economics, Simon Fraser University

**What can we still know when something disappears?** Dina chooses Film.
Then Film cancels. Can we offer her the better of Art and Jazz without
asking her again?

| Record | What survives the cancellation? | Lean |
| :--- | :--- | :--- |
| Film over Art, Art over Jazz | Offer Art. | [`chain_answer`](Quipu/Plates.lean) |
| Film over Art, Film over Jazz | Ask Dina. Either ranking of Art and Jazz is possible. | [`fork_silent`](Quipu/Plates.lean) |

Now let Art disappear instead. If the two comparisons in the chain come
from separate sessions, combining the sessions **before** hiding Art
preserves Film over Jazz. Hiding Art inside each session first loses it.
The proof is [`premature_hiding`](Quipu/Plates.lean).

## The book and its proofs

[Neo Quipus: A Calculus of Evidence and Decisions](https://www.alphaxiv.org/abs/2612.neo-quipus-evidence-decisions)
is the companion book. Use the root project for Parts I-V and VII-IX
and the separate [compactness project](compact/) for Part VI. The two
projects share the same Lean source for Part V.

## Parts I-V and VII-IX: finite records

From this directory, use Lean 4.33.1 (pinned) and Python 3.10 or later:

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean --run Export.lean
    python3 -B check_research.py
    python3 -B experiments/unique/check.py
    python3 -B experiments/complexity/test_solver.py
    python3 -B experiments/complexity/test_embedding.py
    python3 -B experiments/attention/test_cuts.py

No Mathlib, network data, matching project, or private checkout is required.
The exporter writes the comparison knots used in the book to
`build/plates.tex`. [Audit.lean](Audit.lean) lists the 140 statements whose
axiom dependencies are displayed. The Python checks are finite examples,
separate from the proofs.

## Three uses of a cut

- **Part VII, pp. 69-77.** Which hidden columns can have a unique reading?
  [Compression](Quipu/Compression.lean) prunes disputed columns.
  [Uniform](Quipu/Uniform.lean), [Embedding](Quipu/Embedding.lean) and
  [SingleRule](Quipu/SingleRule.lean) check the graph encoding. The book
  gives the complexity arguments and distinguishes compact from listed input.
- **Part VIII, pp. 78-81.** Which pairwise questions must we ask before
  learning which options remain? [RevealedChoice](Quipu/RevealedChoice.lean)
  and [ChoiceMenus](Quipu/ChoiceMenus.lean) characterize the least fixed
  questionnaire. [ProtectedCut](Quipu/ProtectedCut.lean) tests whether a
  pair matters. [AttentionPath](Quipu/AttentionPath.lean) checks the
  local inferences along a line.
- **Part IX, pp. 82-87.** Which baskets must we price? Import
  [CycleScreen](Quipu/CycleScreen.lean) to use the return-path test on
  arbitrary relations. [AfriatScreen](Quipu/AfriatScreen.lean) specializes
  it to grouped goods and rational thresholds. In
  [AfriatCertificate](Quipu/AfriatCertificate.lean), `common_certificate`
  proves that one set of utility levels and positive multipliers works
  for all completions above the retained lower bills at fixed outlays.

For the [Part IX numerical illustration](experiments/afriat/README.md),
install NumPy and SciPy, then run:

    python3 -B experiments/afriat/test_screen.py
    python3 -B experiments/afriat/benchmark.py --n 1024 --repeats 6

The checks use synthetic panels and an independent exact cycle test.
The Lean results concern the mathematical operations, not Python runtimes.

## Part VI: arbitrary alphabets

Run these commands from the repository root, in order. The subproject
pins Lean and mathlib 4.35.0. Its first build needs network access to
fetch dependencies.

    cd compact
    lake exe cache get
    lake build

The compactness proof takes limits of binary answers to finite panels,
not of labels. A line and a ray with the same successor rule show why
testing only ordinary transformations misses a failure of definability.
The build prints axiom reports for nine statements.

| Book | Result | Lean source |
| --- | --- | --- |
| Part IV, pp. 51-56 | Reference composition and minimal supports | [ReferenceComposition](Quipu/ReferenceComposition.lean) |
| Theorems 19-20, Proposition 21 | Equalizer test, depth and reverse inclusion | [Peeling](Quipu/Peeling.lean) |
| Theorem 22 | Finite forcing lists reconstruct finite diagrams | [Local](compact/Local.lean) |
| Theorem 23 | Compact preservation, duality and finite agreement | [Compact](compact/Compact.lean) |
| Proposition 24 | The successor counterexample | [Successor](compact/Successor.lean) |

The preservation question is from [Lagerkvist and Nordh, MFCS 2019, section 5](https://arxiv.org/pdf/1906.07031#page=17).
The [logical compactness module](compact/MathEconLib/ForMathlib/LogicalCompactness.lean)
comes from the MathEconLib infinite-Afriat contribution at commit
`8491d8cf900e191b7189d47b270a243dd7ac9b50`. It implements the finite-local
compactness argument used by [Gonczarowski, Kominers and Shorrer](https://doi.org/10.3982/TE5878).

## From the diagrams to the proofs

- [Core](Quipu/Core.lean), [Decision](Quipu/Decision.lean) and
  [Plates](Quipu/Plates.lean): the illustrated course.
- [Object](Quipu/Object.lean) and [Reading](Quipu/Reading.lean): the five-coordinate structure, typed histories,
  composition, projection and substitution under loss.
- [Boundary](Quipu/Boundary.lean): future sessions, families of interfaces and canonical public diagrams.
- [Archive](Quipu/Archive.lean): witness thresholds and exact budget feasibility.
- [Provenance](Quipu/Provenance.lean): the path interpretation and preservation after disturbances.
- [Finite checks](check_research.py): small exhaustive checks independent of the proofs.

The historical application takes the four maps and loss-panel computation
from the cited Revealed History manuscript. The matching application takes
the settlement target from the joint paper with Dian Hong. Neither companion
paper, its data nor its formal development is part of this package.

The code is under the [MIT license](LICENSE), except for the unmodified
MathEconLib module distributed under [Apache 2.0](compact/LICENSE-MathEconLib).
See the proof guide in the book for
the distinction between checked statements, written arguments and examples.
