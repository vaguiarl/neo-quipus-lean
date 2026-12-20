import Quipu.RevealedChoice

/-!
Overlapping three-option menus, each with its middle option chosen and
at least one rival considered. One verified binary answer can identify
many earlier latent consideration sets. We index the path from zero.
-/
namespace Quipu.RevealedChoice
open Quipu.Ancestors
variable {X : Type} {r : Order X} {p : Nat → X} {n i j : Nat} {x y z : X}

/-- The chosen option is implicit; A is the set of attended rivals. -/
def PossibleLosers (r : Order X) (x y z : X) (A : Bundle X) :=
  rival y z A ∧ Sub A (r.beats x)

theorem excluded_better (yx : r.beats y x) (xz : r.beats x z) :
    ∀ A, PossibleLosers r x y z A ↔ A = (fun w => w = z) := by
  intro A
  constructor
  · rintro ⟨⟨one,only⟩,sub⟩
    have ny : ¬ A y := fun ay => asymm yx (sub _ ay)
    have az := one.resolve_left ny
    funext w
    apply propext
    exact ⟨fun aw => (only w aw).resolve_left fun e => ny (e ▸ aw),
      fun e => e.symm ▸ az⟩
  · rintro rfl
    exact ⟨⟨.inr rfl,fun _ e => .inr e⟩,fun _ e => e.symm ▸ xz⟩

theorem peak_ambiguous (xy : r.beats x y) (xz : r.beats x z) (ne : y ≠ z) :
    ∃ A B, PossibleLosers r x y z A ∧ PossibleLosers r x y z B ∧ A ≠ B := by
  refine ⟨fun i => i = y,fun i => i = z,
    ⟨⟨.inl rfl,fun _ e => .inl e⟩,fun _ e => e.symm ▸ xy⟩,
    ⟨⟨.inr rfl,fun _ e => .inr e⟩,fun _ e => e.symm ▸ xz⟩,?_⟩
  intro e
  exact ne (Eq.mp (congrFun e y) rfl)

def ChainData (r : Order X) (p : Nat → X) (n : Nat) :=
  ∀ k, k + 2 < n → Up (rival (p k) (p (k+2))) (r.beats (p (k+1)))

theorem downhill (h : ChainData r p n) (ans : r.beats (p i) (p (i+1)))
    (le : i ≤ j) (valid : j+1 < n) : r.beats (p j) (p (j+1)) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ans
  | succ k ih =>
    by_cases e : i = k+1
    · subst i
      exact ans
    exact ((triple _ _ _).mp (h k valid)).resolve_left
      (asymm (ih (by omega) (by omega)))

theorem uphill (h : ChainData r p n) (ans : r.beats (p (i+1)) (p i))
    (le : j ≤ i) (valid : i+1 < n) : r.beats (p (j+1)) (p j) := by
  induction i with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact ans
  | succ k ih =>
    by_cases e : j = k+1
    · subst j
      exact ans
    exact ih (((triple _ _ _).mp (h k valid)).resolve_right (asymm ans))
      (by omega) (by omega)

theorem right_attention (h : ChainData r p n) (ans : r.beats (p i) (p (i+1)))
    (le : i ≤ j) (valid : j+2 < n) :
    ∀ A, PossibleLosers r (p (j+1)) (p j) (p (j+2)) A ↔ A = (fun w => w = p (j+2)) :=
  excluded_better (downhill h ans le (by omega))
    (downhill h ans (j := j+1) (by omega) valid)

theorem left_attention (h : ChainData r p n) (ans : r.beats (p (i+1)) (p i))
    (le : j+1 ≤ i) (valid : i+1 < n) :
    ∀ A, PossibleLosers r (p (j+1)) (p j) (p (j+2)) A ↔ A = (fun w => w = p j) := by
  intro A
  have e := excluded_better (uphill h ans le valid)
    (uphill h ans (j := j) (by omega) valid) A
  simpa only [PossibleLosers,rival,or_comm] using e

end Quipu.RevealedChoice
