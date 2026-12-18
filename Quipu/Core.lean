import Std

/-! A single owner's cord calculus. R a b means: b carries a knot named a.
The reader sees b preferred to a. A proof follows the arrows upward. -/
namespace Quipu

abbrev Ties (X : Type) := X → X → Prop
variable {X : Type} {R S T : Ties X} {a b c k : X}

inductive Path (R : Ties X) : Ties X where
  | one {x y} (e : R x y) : Path R x y
  | step {x y z} (p : Path R x y) (e : R y z) : Path R x z

theorem Path.append (p : Path R a b) (q : Path R b c) : Path R a c := by
  induction q with
  | one e => exact .step p e
  | step _ e ih => exact .step (ih p) e

def Extends (S R : Ties X) := ∀ ⦃x y⦄, Path R x y → Path S x y

theorem tie_test : Extends S R ↔ ∀ ⦃x y⦄, R x y → Path S x y := by
  constructor
  · exact fun h _ _ e => h (.one e)
  · intro h x y p
    induction p with
    | one e => exact h e
    | step _ e ih => exact ih.append (h e)

theorem close_twice : Path (Path R) = Path R := by
  funext x y
  exact propext ⟨fun p => tie_test.mpr (fun _ _ e => e) p, Path.one⟩

def overlay (R S : Ties X) : Ties X := fun x y => R x y ∨ S x y
def Consistent (R : Ties X) := ∀ x, ¬ Path R x x

theorem least_extension : Extends T (overlay R S) ↔ Extends T R ∧ Extends T S := by
  simp only [tie_test, overlay]
  exact ⟨fun h => ⟨fun _ _ e => h (.inl e), fun _ _ e => h (.inr e)⟩,
    fun ⟨f,g⟩ _ _ e => e.elim (fun r => f r) (fun s => g s)⟩

theorem compatible :
    (∃ T, Consistent T ∧ Extends T R ∧ Extends T S) ↔ Consistent (overlay R S) := by
  constructor
  · rintro ⟨_, ok, h⟩ x cycle
    exact ok x (least_extension.mpr h cycle)
  · intro ok
    exact ⟨_, ok, least_extension.mp (fun _ _ p => p)⟩

theorem overlay_assoc : overlay (overlay R S) T = overlay R (overlay S T) := by
  funext x y
  exact propext or_assoc

/-- A cover is a comparison with no known intermediate. -/
def Cover (R : Ties X) : Ties X := fun x y =>
  Path R x y ∧ ¬ ∃ z, Path R x z ∧ Path R z y

theorem indispensable (same : Path S = Path R) (e : Cover R a b) : S a b := by
  unfold Cover at e
  rw [← same] at e
  obtain ⟨p, no⟩ := e
  cases p with
  | one edge => exact edge
  | step l r => exact (no ⟨_,l,.one r⟩).elim

/-- A numerical height is only a proof of acyclicity. It adds no ties. -/
theorem covers_generate (h : X → Nat) (up : ∀ ⦃x y⦄, R x y → h x < h y) :
    Path (Cover R) = Path R := by
  have inc : ∀ ⦃x y⦄, Path R x y → h x < h y := by
    intro x y p
    induction p with
    | one e => exact up e
    | step _ e ih => exact Nat.lt_trans ih (up e)
  have split : ∀ n x y, h y - h x < n → Path R x y → Path (Cover R) x y := by
    intro n
    induction n with
    | zero => intro x y bound; omega
    | succ n ih =>
      intro x y bound p
      by_cases mid : ∃ z, Path R x z ∧ Path R z y
      · obtain ⟨z,l,r⟩ := mid
        have := inc l
        have := inc r
        exact (ih x z (by omega) l).append (ih z y (by omega) r)
      · exact .one ⟨p,mid⟩
  funext x y
  exact propext ⟨fun p => (tie_test (R := Cover R) (S := R)).mpr (fun _ _ e => e.1) p,
    split (h y - h x + 1) x y (Nat.lt_succ_self _)⟩

/-- Retain direct ties and bypass the hidden cord at each two-step crossing. -/
def splice (k : X) (R : Ties X) : Ties X := fun x y =>
  x ≠ k ∧ y ≠ k ∧ (R x y ∨ (R x k ∧ R k y))

theorem splice_sound : Extends R (splice k R) :=
  tie_test.mpr fun _ _ e => e.2.2.elim Path.one (fun t => .step (.one t.1) t.2)

-- Carry one pending edge if the last vertex is the hidden one.
private theorem bypass (p : Path R a b) (ha : a ≠ k) :
    (b ≠ k → Path (splice k R) a b) ∧
    (b = k → ∀ z, z ≠ k → R k z → Path (splice k R) a z) := by
  induction p with
  | one e =>
    exact ⟨fun hb => .one ⟨ha,hb,.inl e⟩,
      fun eq _ hz r => .one ⟨ha,hz,.inr ⟨eq ▸ e,r⟩⟩⟩
  | @step x y z _ e ih =>
    specialize ih ha
    by_cases hy : y = k
    · exact ⟨fun hz => ih.2 hy _ hz (hy ▸ e), fun _ => ih.2 hy⟩
    · exact ⟨fun hz => .step (ih.1 hy) ⟨hy,hz,.inl e⟩,
        fun eq _ hw r => .step (ih.1 hy) ⟨hy,hw,.inr ⟨eq ▸ e,r⟩⟩⟩

theorem splice_exact (ha : a ≠ k) (hb : b ≠ k) :
    Path (splice k R) a b ↔ Path R a b :=
  ⟨fun p => splice_sound p, fun p => (bypass p ha).1 hb⟩

def hide (R : Ties X) (ks : List X) := ks.foldl (fun r k => splice k r) R

theorem hide_exact (ks : List X) (ha : a ∉ ks) (hb : b ∉ ks) :
    Path (hide R ks) a b ↔ Path R a b := by
  induction ks generalizing R with
  | nil => exact Iff.rfl
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at ha hb
    exact (ih (R := splice k R) ha.2 hb.2).trans (splice_exact ha.1 hb.1)

end Quipu
