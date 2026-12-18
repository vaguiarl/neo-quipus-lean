import Std

namespace Quipu

/-- A record supports settlement if all compatible worlds agree on the target. -/
def Settles {W Y : Type} (record : W → Prop) (target : W → Y) :=
  ∀ x y, record x → record y → target x = target y

theorem common_answer {W Y : Type} {s : W → Prop} {f : W → Y} (live : ∃ w, s w) :
    Settles s f ↔ ∃ y, ∀ w, s w → f w = y := by
  obtain ⟨w,hw⟩ := live
  exact ⟨fun h => ⟨f w,fun v hv => h v w hv hw⟩,
    fun ⟨_,h⟩ x y hx hy => (h x hx).trans (h y hy).symm⟩

-- Combining two factored records requires the same witness at the shared label.
theorem project_after_join {X Y Z : Type} (l : X → Y → Prop) (r : Y → Z → Prop)
    (x : X) (z : Z) : (∃ y, l x y ∧ r y z) → (∃ y, l x y) ∧ (∃ y, r y z) := by
  rintro ⟨y,a,b⟩
  exact ⟨⟨y,a⟩,⟨y,b⟩⟩

theorem lost_link :
    (∃ y : Bool, y = true) ∧ (∃ y : Bool, y = false) ∧
    ¬ ∃ y : Bool, y = true ∧ y = false := by decide

namespace LastSeat

/-- Dina gets her preferred studio. Leo and Sam compete at the other one. -/
inductive Ask where
  | dina | art | film
  deriving DecidableEq, Repr
open Ask

structure World where
  dinaTakesArt : Bool
  artTakesLeo : Bool
  filmTakesLeo : Bool

def read (w : World) : Ask → Bool
  | dina => w.dinaTakesArt
  | art => w.artTakesLeo
  | film => w.filmTakesLeo

def winner (w : World) : Bool :=
  if w.dinaTakesArt then w.filmTakesLeo else w.artTakesLeo

def next (answer : Bool) : Ask := if answer then film else art

theorem two_suffice (w : World) : read w (next (read w dina)) = winner w := by
  cases w with
  | mk a b c => cases a <;> rfl

def Enough (qs : List Ask) :=
  ∀ w v, (∀ q ∈ qs, read w q = read v q) → winner w = winner v

-- Witnesses that differ at just one coordinate.
def low : Ask → World
  | dina => ⟨false,false,true⟩
  | art => ⟨false,false,false⟩
  | film => ⟨true,false,false⟩

def high : Ask → World
  | dina => ⟨true,false,true⟩
  | art => ⟨false,true,false⟩
  | film => ⟨true,false,true⟩

theorem pivotal (q : Ask) : winner (low q) ≠ winner (high q) ∧
    ∀ p, p ≠ q → read (low q) p = read (high q) p := by
  cases q <;> constructor
  all_goals first | decide | intro p; cases p <;> decide

theorem fixed_iff (qs : List Ask) : Enough qs ↔ ∀ q, q ∈ qs := by
  constructor
  · intro h q
    apply Classical.byContradiction
    intro missing
    exact (pivotal q).1 (h _ _ fun p hp =>
      (pivotal q).2 p (fun eq => missing (eq ▸ hp)))
  · intro h w v same
    rw [← two_suffice w, ← two_suffice v, same dina (h dina)]
    exact same _ (h _)

theorem three_suffice : Enough [dina,art,film] := by
  apply (fixed_iff _).mpr
  intro q
  cases q <;> simp

theorem three_needed (qs : List Ask) (h : Enough qs) : 3 ≤ qs.length := by
  have all := (fixed_iff _).mp h
  have d := all dina
  have a := all art
  have f := all film
  match qs with
  | [] => simp at d
  | [x] => cases x <;> simp at d a f
  | [x,y] => cases x <;> cases y <;> simp at d a f
  | _::_::_::_ => simp

theorem one_insufficient (q : Ask) (decode : Bool → Bool) :
    ¬ ∀ w, decode (read w q) = winner w := by
  intro h
  have fixed : Enough [q] := by
    intro w v agree
    rw [← h w, ← h v, agree q (by simp)]
  have := three_needed [q] fixed
  simp at this

end LastSeat
end Quipu
