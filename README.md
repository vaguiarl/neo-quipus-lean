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

## Verification package

From this directory, use Lean 4.33.1 (pinned) and Python 3.10 or later:

    lake build
    lake env lean Audit.lean
    lake env lean --run Export.lean
    python3 -B check_research.py

No Mathlib, network data, matching project, or private checkout is required.
The exporter writes the comparison knots used in the book to
`build/plates.tex`. [Audit.lean](Audit.lean) lists the 39 statements whose
axiom dependencies are displayed. The Python checks are finite examples,
separate from the proofs.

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

The MIT license accompanies the code. See the proof guide in the book for
the distinction between checked statements, written arguments and examples.
