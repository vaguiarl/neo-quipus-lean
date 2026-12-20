import Quipu.Core

/-!
A weak path with a distinguished strict return edge. A coarse envelope
may have false positives. Only its returning ties can matter, even after
arbitrary further deletion of ties. No economic assumptions here.
-/
namespace Quipu.CycleScreen
variable {X : Type} {P W S V T : Ties X} {x y z : X}

def Within (R Q : Ties X) := ∀ ⦃i j⦄, R i j → Q i j
def Conflict (W S : Ties X) := ∃ i j, S i j ∧ Path W j i
def Screen (P R : Ties X) : Ties X := fun i j => R i j ∧ Path P j i

theorem within_path (inc : Within W P) : Extends P W :=
  tie_test.mpr fun _ _ e => .one (inc e)

theorem conflict_mono (weak : Within W V) (strict : Within S T) :
    Conflict W S → Conflict V T := by
  rintro ⟨i,j,e,p⟩
  exact ⟨i,j,strict e,within_path weak p⟩

/-- A return path for the whole walk gives one for every edge of the walk. -/
theorem keep_walk (inc : Within W P) (p : Path W x y) (back : Path P y x) :
    Path (Screen P W) x y := by
  induction p with
  | one e => exact .one ⟨e,back⟩
  | step prev e ih =>
    exact .step (ih ((Path.one (inc e)).append back))
      ⟨e,back.append (within_path inc prev)⟩

theorem screen_exact (w : Within W P) (s : Within S P) :
    Conflict (Screen P W) (Screen P S) ↔ Conflict W S := by
  constructor
  · exact conflict_mono (fun _ _ h => h.1) (fun _ _ h => h.1)
  · rintro ⟨i,j,e,p⟩
    exact ⟨i,j,⟨e,within_path w p⟩,keep_walk w p (.one (s e))⟩

/-- A finer envelope never reopens a discarded tie. -/
theorem refine (inc : Within V P) : Within (Screen V W) (Screen P W) :=
  fun _ _ h => ⟨h.1,within_path inc h.2⟩

end Quipu.CycleScreen
