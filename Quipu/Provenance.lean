import Quipu.Boundary
import Quipu.Archive

/-! Combining the observation boundary and loss of evidence. -/
namespace Quipu.Provenance
open Boundary Archive
variable {X I D G U : Type}

/-- First disturb the archive, then expose the permitted names and extend it. -/
theorem future_iff (ports : I → X → Prop) (r s : D → Ties X) :
    (∀ d, Trace ports (r d) = Trace ports (s d)) ↔
    (∀ d i F, On (ports i) F →
      Table (ports i) (overlay (r d) F) = Table (ports i) (overlay (s d) F)) :=
  ⟨fun h d => (trace_iff ports).mp (h d),fun h d => (trace_iff ports).mpr (h d)⟩

/-- One common root, named intermediate sources, and terminal labels. -/
inductive Label (G U : Type) where
  | root
  | source (g : G)
  | item (u : U)

open Label

def diagram (e : U → List G) (lost : List G) : Ties (Label G U)
  | root, source g => g ∉ lost
  | source g, item u => g ∈ e u
  | _, _ => False

private def reached (e : U → List G) (d : List G) : Label G U → Prop
  | root => False
  | source g => g ∉ d
  | item u => Reads (e u) d

private theorem classify {e : U → List G} {d : List G} {x : Label G U}
    (p : Path (diagram e d) root x) : reached e d x := by
  generalize eq : Label.root = start at p
  induction p with
  | @one a b h =>
    subst a
    cases b with
    | source => exact h
    | root | item => exact False.elim h
  | @step a b c _ edge ih =>
    specialize ih eq
    cases b with
    | root => exact False.elim ih
    | source g =>
      cases c with
      | item u => exact ⟨g,edge,ih⟩
      | root | source => exact False.elim edge
    | item => cases c <;> exact False.elim edge

theorem read_path (e : U → List G) (lost : List G) (u : U) :
    Path (diagram e lost) root (item u) ↔ Reads (e u) lost := by
  constructor
  · intro p
    exact classify p
  · rintro ⟨g,listed,survives⟩
    exact .step (.one (y := source g) survives) listed

theorem path_threshold (e t : U → List G) (u : U) (f : Nat)
    (unique : (e u).Nodup) (sub : (t u).Sublist (e u)) :
    (∀ d : List G, d.length ≤ f →
      (Path (diagram e d) root (item u) ↔ Path (diagram t d) root (item u))) ↔
    demand f (e u) ≤ (t u).length := by
  simp only [read_path]
  exact threshold f unique sub

end Quipu.Provenance
