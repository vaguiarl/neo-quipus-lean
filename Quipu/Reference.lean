import Quipu.Reading

/-!
Anonymous reference in a Neo Quipu. A port stands for an occurrence, not a
person's name. Only equal/different tests, conjunction and hiding are allowed.
The syntax is independent of the number of possible identities.
-/

namespace Quipu.Reference

inductive Cord : Type → Type 1 where
  | blank {P} : Cord P
  | same {P} (i j : P) : Cord P
  | switchAt {P} (i j : P) : Cord P
  | join {P} (q r : Cord P) : Cord P
  | hide {P} (q : Cord (Option P)) : Cord P

variable {P A : Type}

def put (x : P → A) (a : A) : Option P → A
  | none => a
  | some i => x i

def reads {P : Type} : Cord P → (P → A) → Prop
  | .blank, _ => True
  | .same i j, x => x i = x j
  | .switchAt i j, x => x i ≠ x j
  | .join q r, x => reads q x ∧ reads r x
  | .hide q, x => ∃ a, reads q (put x a)

theorem book_join (q r : Cord P) :
    (reads (A := A) (.join q r)) =
    Reading.join (D := fun _ : P => A) (reads q) (reads r) := rfl

theorem book_hide (q : Cord (Option P)) (x : P → A) (placeholder : A) :
    reads (.hide q) x ↔
    Reading.keep (D := fun _ : Option P => A) (fun p => p ≠ none)
      (reads q) (put x placeholder) := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨put x a, h, ?_⟩
    rintro (_ | i) hi
    · exact False.elim (hi rfl)
    · rfl
  · rintro ⟨y, h, e⟩
    have he : put x (y none) = y := by
      funext i
      cases i with
      | none => rfl
      | some i => exact (e (some i) (by simp)).symm
    exact ⟨y none, he.symm ▸ h⟩

abbrev Link (X Y : Type) := X → Y → Prop
variable {B C D : Type}

/-- Read from left to right. A single value is shared by the two ends. -/
def chain (r : Link A B) (s : Link B C) : Link A C :=
  fun x z => ∃ y, r x y ∧ s y z

def same : Link A A := Eq
def different : Link A A := Ne
def silent : Link A B := fun _ _ => True
def either (r s : Link A B) : Link A B := fun x y => r x y ∨ s x y
def reverse (r : Link A B) : Link B A := fun y x => r x y

theorem chain_assoc (r : Link A B) (s : Link B C) (t : Link C D) :
    chain (chain r s) t = chain r (chain s t) := by
  funext x w; apply propext
  exact ⟨fun ⟨z,⟨y,l,m⟩,h⟩ => ⟨y,l,z,m,h⟩,
         fun ⟨y,l,z,m,h⟩ => ⟨z,⟨y,l,m⟩,h⟩⟩

theorem same_left (r : Link A B) : chain same r = r := by
  funext x z; simp [chain,same]

theorem same_right (r : Link A B) : chain r same = r := by
  funext x z; simp [chain,same]

theorem reverse_chain (r : Link A B) (s : Link B C) :
    reverse (chain r s) = chain (reverse s) (reverse r) := by
  funext x z; simp only [chain,reverse,and_comm]

theorem chain_either (r : Link A B) (s t : Link B C) :
    chain r (either s t) = either (chain r s) (chain r t) := by
  funext x z; simp only [chain,either,and_or_left,exists_or]

theorem either_chain (r s : Link A B) (t : Link B C) :
    chain (either r s) t = either (chain r t) (chain s t) := by
  funext x z; simp only [chain,either,or_and_right,exists_or]

theorem not_commutative :
    ∃ r s : Link Bool Bool, chain r s ≠ chain s r := by
  let r : Link Bool Bool := fun i j => i = false ∧ j = true
  refine ⟨r,reverse r,fun e => ?_⟩
  have h : chain (reverse r) r false false := e ▸
    (show chain r (reverse r) false false from ⟨true,⟨rfl,rfl⟩,rfl,rfl⟩)
  obtain ⟨_,⟨_,bad⟩,_⟩ := h
  cases bad

/-- A path of two switch knots in the book syntax. -/
def twoKnots : Cord Bool :=
  .hide (.join (.switchAt (some false) none) (.switchAt none (some true)))

theorem two_knots (x : Bool → A) :
    reads twoKnots x ↔ chain different different (x false) (x true) := Iff.rfl

theorem two_switches :
    chain (different : Link Bool Bool) different = same := by
  funext x z; apply propext; revert x z; unfold chain different same; decide

/-- Three distinct names suffice even if the rest of the roster is infinite. -/
theorem many_switches (a b c : A) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    chain (different : Link A A) different = silent := by
  funext x z; apply propext
  refine iff_true_intro ?_
  by_cases e : x = a
  · subst x
    by_cases f : b = z
    · exact ⟨c,ac,fun h => bc (f.trans h.symm)⟩
    · exact ⟨b,ab,f⟩
  · by_cases f : a = z
    · by_cases g : x = b
      · exact ⟨c,fun h => bc (g.symm.trans h),fun h => ac (f.trans h.symm)⟩
      · exact ⟨b,g,fun h => ab (f.trans h.symm)⟩
    · exact ⟨a,e,f⟩

def switches : Nat → Link A A
  | 0 => same
  | n+1 => chain (switches n) different

theorem two_period (n : Nat) :
    (switches (n+2) : Link Bool Bool) = switches n := by
  rw [switches, switches, chain_assoc, two_switches, same_right]

theorem many_silent (a b c : A) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (n : Nat) :
    (switches (n+2) : Link A A) = silent := by
  induction n with
  | zero =>
    rw [switches, switches, switches, same_left, many_switches a b c ab bc ac]
  | succ n ih =>
    rw [switches, ih]
    funext x z; apply propext
    refine iff_true_intro ?_
    by_cases e : a = z
    · exact ⟨b,trivial,fun h => ab (e.trans h.symm)⟩
    · exact ⟨a,trivial,e⟩

/-- All arms use one hidden occurrence, not one fresh occurrence per arm. -/
def shared (x : P → A) := ∃ h : A, ∀ i, h ≠ x i

theorem shared_iff (x : P → A) : shared x ↔ ¬ (∀ a, ∃ i, x i = a) := by
  constructor
  · rintro ⟨h,no⟩ all
    obtain ⟨i,e⟩ := all h
    exact no i e.symm
  · intro missing
    obtain ⟨h,absent⟩ := Classical.not_forall.mp missing
    exact ⟨h,fun i e => absent ⟨i,e.symm⟩⟩

/-- At every arity a complete roster can fail jointly while passing all
    proper subfamilies, with the same hidden variable in each subtest. -/
theorem proper_arms :
    ¬ shared (fun i : A => i) ∧
      ∀ keep : A → Prop, (∃ i, ¬ keep i) → ∃ h, ∀ i, keep i → h ≠ i := by
  constructor
  · rintro ⟨h,d⟩; exact d h rfl
  · rintro keep ⟨i,missing⟩
    exact ⟨i,fun j hj e => missing (e.symm ▸ hj)⟩

end Quipu.Reference
