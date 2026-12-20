import Quipu.CycleScreen

/-!
Prices and quantities use nonnegative integer units. Cost t s is the cost
of basket s at t's prices; arrows point from affordable basket to choice.
Diagonal outlays are exact. Threshold a/b is never rounded.
-/
namespace Quipu.AfriatScreen
open Quipu.CycleScreen
variable {X G : Type}

def bill (goods : List G) (p q : G → Nat) :=
  (goods.map (fun g => p g * q g)).sum

theorem bill_mono (goods : List G) (l p q : G → Nat)
    (bound : ∀ g ∈ goods, l g ≤ p g) : bill goods l q ≤ bill goods p q := by
  induction goods with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [bill,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (bound g (by simp)))
      (ih fun j h => bound j (List.mem_cons_of_mem _ h))

def mass (B : List G) (q : G → Nat) := (B.map q).sum

/-- Credit a known common quantity at every price, even when the price
floor varies by good. The remaining units still use their floor prices. -/
theorem quantity_credit (goods : List G) (l p q : G → Nat) (f : Nat)
    (bounds : ∀ g ∈ goods, l g ≤ p g ∧ f ≤ q g) :
    bill goods l q + (mass goods p - mass goods l) * f ≤ bill goods p q := by
  have decomp (B : List G) (le : ∀ g ∈ B, l g ≤ p g) :
      mass B p = mass B l + mass B (fun g => p g - l g) ∧
      bill B p q = bill B l q + bill B (fun g => p g - l g) q := by
    induction B with
    | nil => simp [mass,bill]
    | cons g gs ih =>
      obtain ⟨m,v⟩ := ih fun j h => le j (List.mem_cons_of_mem _ h)
      have split := Nat.add_sub_of_le (le g (by simp))
      have prod := congrArg (fun z => z * q g) split
      simp only [Nat.add_mul] at prod
      simp only [mass,bill,List.map_cons,List.sum_cons] at m v ⊢
      omega
  let diff := fun g => p g - l g
  have fbound (B : List G) (le : ∀ g ∈ B, f ≤ q g) :
      mass B diff * f ≤ bill B diff q := by
    induction B with
    | nil => simp [mass,bill]
    | cons g gs ih =>
      change (diff g + mass gs diff) * f ≤ diff g * q g + bill gs diff q
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (le g (by simp)))
        (ih fun j h => le j (List.mem_cons_of_mem _ h))
  obtain ⟨m,v⟩ := decomp goods fun g h => (bounds g h).1
  rw [m,Nat.add_sub_cancel_left,v]
  exact Nat.add_le_add_left (fbound goods fun g h => (bounds g h).2) _

theorem constant_bill (B : List G) (c : Nat) (q : G → Nat) :
    bill B (fun _ => c) q = c * mass B q := by
  induction B with
  | nil => simp [bill,mass]
  | cons g gs ih =>
    change c * q g + bill gs (fun _ => c) q = c * (q g + mass gs q)
    rw [Nat.mul_add,ih]

def summary (blocks : List (List G)) (price : List G → Nat) (q : G → Nat) :=
  (blocks.map (fun B => price B * mass B q)).sum

theorem block_bounds (blocks : List (List G)) (lo hi : List G → Nat) (p q : G → Nat)
    (bounds : ∀ B ∈ blocks, ∀ g ∈ B, lo B ≤ p g ∧ p g ≤ hi B) :
    summary blocks lo q ≤ bill blocks.flatten p q ∧
      bill blocks.flatten p q ≤ summary blocks hi q := by
  induction blocks with
  | nil => simp [bill,summary]
  | cons B rest ih =>
    obtain ⟨l,u⟩ := ih fun C h => bounds C (List.mem_cons_of_mem _ h)
    have lower := bill_mono B (fun _ => lo B) p q fun g hg => (bounds B (by simp) g hg).1
    have upper := bill_mono B p (fun _ => hi B) q fun g hg => (bounds B (by simp) g hg).2
    rw [constant_bill] at lower upper
    have split : bill (B :: rest).flatten p q = bill B p q + bill rest.flatten p q :=
      by simp [bill]
    rw [split]
    exact ⟨Nat.add_le_add lower l,Nat.add_le_add upper u⟩

abbrev Cost (X : Type) := X → X → Nat
def LE (C D : Cost X) := ∀ i j, C i j ≤ D i j
def Weak (C : Cost X) (d : X → Nat) (a b : Nat) : Ties X :=
  fun i j => i ≠ j ∧ b * C j i ≤ a * d j
def Strict (C : Cost X) (d : X → Nat) (a b : Nat) : Ties X :=
  fun i j => i ≠ j ∧ b * C j i < a * d j
def Pass (C : Cost X) (d : X → Nat) (a b : Nat) :=
  ¬ Conflict (Weak C d a b) (Strict C d a b)

variable {L C U : Cost X} {d : X → Nat} {a b : Nat}

theorem pass_mono (le : LE L C) : Pass L d a b → Pass C d a b := by
  intro pass bad
  apply pass
  exact conflict_mono (W := Weak C d a b) (S := Strict C d a b)
    (fun i j e => ⟨e.1,Nat.le_trans (Nat.mul_le_mul_left _ (le j i)) e.2⟩)
    (fun i j e => ⟨e.1,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (le j i)) e.2⟩) bad

theorem sandwich (lower : LE L C) (upper : LE C U) :
    (Pass L d a b → Pass C d a b) ∧ (¬ Pass U d a b → ¬ Pass C d a b) :=
  ⟨pass_mono lower,fun bad good => bad (pass_mono upper good)⟩

def Possible (L : Cost X) (d : X → Nat) : Ties X :=
  fun i j => i ≠ j ∧ L j i ≤ d j

theorem weak_possible (lower : LE L C) (pos : 0 < b) (unit : a ≤ b) :
    Within (Weak C d a b) (Possible L d) := by
  intro i j h
  have le := Nat.le_trans h.2 (Nat.mul_le_mul_right (d j) unit)
  exact ⟨h.1,Nat.le_trans (lower j i) (Nat.le_of_mul_le_mul_left le pos)⟩

/-- The same coarse screen works for every rational efficiency, including
the endpoint. Weak equality alone is never a strict return. -/
theorem all_efficiencies (lower : LE L C) (pos : 0 < b) (unit : a ≤ b) :
    (¬ Conflict (Screen (Possible L d) (Weak C d a b))
      (Screen (Possible L d) (Strict C d a b))) ↔ Pass C d a b := by
  have w : Within (Weak C d a b) (Possible L d) := weak_possible lower pos unit
  exact not_congr (screen_exact w (fun _ _ e => w ⟨e.1,Nat.le_of_lt e.2⟩))

end Quipu.AfriatScreen
