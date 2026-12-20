import Quipu.AfriatScreen

/-! A certificate for an entire interval of expenditure tables.
A nonreturning tie can be kept at its cheapest possible price. -/
namespace Quipu.CycleScreen

variable {X : Type} {W S : Ties X}

noncomputable def tally (P : X → Prop) : List X → Nat := by
  classical
  exact fun xs => (xs.filter (fun x => decide (P x))).length

theorem tally_order {P Q : X → Prop} (sub : ∀ x, P x → Q x) (xs : List X) :
    tally P xs ≤ tally Q xs ∧
      (∀ z ∈ xs, Q z → ¬ P z → tally P xs < tally Q xs) := by
  classical
  unfold tally
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := ih.1
    constructor
    · by_cases p : P a
      · simp [p, sub a p, h]
      · by_cases q : Q a <;> simp [p, q] <;> omega
    · intro z hz q p
      rcases List.mem_cons.mp hz with rfl | mem
      · simp [p,q]; omega
      · have lt := ih.2 z mem q p
        by_cases pa : P a
        · simp [pa,sub a pa, lt]
        · by_cases qa : Q a <;> simp [pa, qa] <;> omega

/-- An exponent decreases along a weak tie, strictly at each strict tie.
The proof uses a covering list; duplicate names cause no problem. -/
theorem descending (xs : List X) (cover : ∀ x, x ∈ xs)
    (sub : Within S W) (ne : ∀ i j, S i j → i ≠ j) (ok : ¬ Conflict W S) :
    ∃ r : X → Nat, (∀ x, r x ≤ xs.length) ∧
      (∀ i j, W i j → r j ≤ r i) ∧ (∀ i j, S i j → r j < r i) := by
  let up (i j : X) := i = j ∨ Path W i j
  have inc (i j : X) (h : W i j) : ∀ z, up j z → up i z := by
    rintro z (rfl | p)
    · exact .inr (.one h)
    · exact .inr ((Path.one h).append p)
  refine ⟨fun i => tally (up i) xs, fun i => List.length_filter_le _ _,
    fun i j h => (tally_order (inc i j h) xs).1, ?_⟩
  intro i j h
  apply (tally_order (inc i j (sub h)) xs).2 i (cover i) (.inl rfl)
  rintro (e | p)
  · exact ne i j h e.symm
  · exact ok ⟨_,_,h,p⟩

end Quipu.CycleScreen

namespace Quipu.AfriatScreen
open Quipu.CycleScreen
variable {X : Type} {C H L : Cost X} {d u l : X → Nat}

/-- The diagonal d is always the actual outlay. -/
def Supports (C : Cost X) (d u l : X → Nat) :=
  (∀ t, 0 < l t) ∧ ∀ t s, u s + l t * d t ≤ u t + l t * C t s

theorem transfer (support : Supports H d u l) (inc : LE H C) : Supports C d u l :=
  ⟨support.1, fun t s => Nat.le_trans (support.2 t s)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (inc t s)) _)⟩

theorem supports_pass (support : Supports C d u l) : Pass C d 1 1 := by
  have rise {i j} (edge : Weak C d 1 1 i j) : u i ≤ u j := by
    have b := edge.2
    simp only [Nat.one_mul] at b
    have h := Nat.mul_le_mul_left (l j) b
    have f := support.2 j i
    omega
  rintro ⟨i,j,strict,path⟩
  have walk {a b} (p : Path (Weak C d 1 1) a b) : u a ≤ u b := by
    induction p with
    | one e => exact rise e
    | step _ e ih => exact Nat.le_trans ih (rise e)
  have b := strict.2
  simp only [Nat.one_mul] at b
  have h := Nat.mul_lt_mul_of_pos_left b (support.1 j)
  have f := support.2 j i
  have g := walk path
  omega

/-- A closed-form construction from any valid exponent schedule. -/
theorem geometric {n D : Nat} (bound : ∀ t, d t ≤ D)
    (diag : ∀ t, C t t = d t) (r : X → Nat) (cap : ∀ t, r t ≤ n)
    (weak : ∀ i j, Weak C d 1 1 i j → r j ≤ r i)
    (strict : ∀ i j, Strict C d 1 1 i j → r j < r i) :
    Supports C d (fun t => (D+1)^n - (D+1)^r t) (fun t => (D+1)^r t) := by
  have pos : 0 < D+1 := Nat.succ_pos _
  have cap' (i) := Nat.pow_le_pow_right pos (cap i)
  refine ⟨fun _ => Nat.pow_pos pos, ?_⟩
  intro t s
  dsimp only
  have a := cap' t
  have b := cap' s
  by_cases eq : s = t
  · subst s; simp [diag]
  rcases Nat.lt_trichotomy (C t s) (d t) with cheap | same | high
  · have step := strict s t ⟨eq, by simpa using cheap⟩
    have jump := Nat.pow_le_pow_right pos (Nat.succ_le_of_lt step)
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one] at jump
    have bill := Nat.mul_le_mul_left ((D+1)^r t) (bound t)
    omega
  · have step := weak s t ⟨eq, by simp [same]⟩
    have jump := Nat.pow_le_pow_right pos step
    rw [same]
    omega
  · have jump := Nat.mul_le_mul_left ((D+1)^r t) (Nat.succ_le_of_lt high)
    rw [Nat.mul_succ] at jump
    omega

theorem finite_afriat (xs : List X) (cover : ∀ x, x ∈ xs)
    {D : Nat} (bound : ∀ t, d t ≤ D) (diag : ∀ t, C t t = d t) :
    Pass C d 1 1 ↔ ∃ u l, Supports C d u l := by
  constructor
  · intro ok
    obtain ⟨r,cap,w,s⟩ := descending xs cover
      (fun _ _ e => ⟨e.1,Nat.le_of_lt e.2⟩) (fun _ _ e => e.1) ok
    exact ⟨_,_,geometric bound diag r cap w s⟩
  · rintro ⟨_,_,h⟩
    exact supports_pass h

/-- Only returnable comparisons require exact bills. One certificate for H
also works for every true table above H with the same outlays. -/
theorem common_certificate (xs : List X) (cover : ∀ x, x ∈ xs)
    {D : Nat} (bound : ∀ t, d t ≤ D) (diag : ∀ t, H t t = d t)
    (lo : LE L H) (hi : LE H C)
    (exactOn : ∀ t s, Possible L d s t → Path (Possible L d) t s → H t s = C t s) :
    Pass C d 1 1 ↔ ∃ u l, Supports H d u l ∧ ∀ M, LE H M → Supports M d u l := by
  constructor
  · intro ok
    have pass : Pass H d 1 1 := by
      apply (all_efficiencies lo (by decide : 0 < 1) (Nat.le_refl 1)).mp
      have sub : Within (Screen (Possible L d) (Weak H d 1 1)) (Weak C d 1 1) := by
        rintro i j ⟨w,p⟩
        unfold Weak
        rw [← exactOn j i (weak_possible lo (by decide) (Nat.le_refl 1) w) p]
        exact w
      rintro ⟨i,j,⟨s,p⟩,walk⟩
      have possible := weak_possible lo (by decide : 0 < 1) (Nat.le_refl 1)
        (show Weak H d 1 1 i j from ⟨s.1,Nat.le_of_lt s.2⟩)
      have v := s
      unfold Strict at v
      rw [exactOn j i possible p] at v
      exact ok ⟨i,j,v,within_path sub walk⟩
    obtain ⟨u,l,h⟩ := (finite_afriat xs cover bound diag).mp pass
    exact ⟨u,l,h,fun _ inc => transfer h inc⟩
  · rintro ⟨u,l,h,_⟩
    exact supports_pass (transfer h hi)

end Quipu.AfriatScreen
