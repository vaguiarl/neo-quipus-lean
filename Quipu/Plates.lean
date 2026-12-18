import Quipu.Core

namespace Quipu.Plates
inductive Label where
  | art | film | jazz
  deriving DecidableEq, Repr
open Label

abbrev Plate := Label → Label → Bool
def ties (d : Plate) : Ties Label := fun x y => d x y = true
def chain : Plate
  | jazz, art | art, film => true
  | _, _ => false
def fork : Plate
  | art, film | jazz, film => true
  | _, _ => false

def bypassArt (d : Plate) : Plate := fun x y =>
  x != art && y != art && (d x y || (d x art && d art y))

theorem plate_splice (d : Plate) : ties (bypassArt d) = splice art (ties d) := by
  funext x y
  simp [ties,bypassArt,splice,and_assoc]

theorem chain_answer : Path (ties chain) jazz art := .one rfl

theorem fork_silent : ¬ Path (ties fork) jazz art ∧ ¬ Path (ties fork) art jazz := by
  constructor <;> intro p <;> cases p with
  | @one x y e => cases e
  | @step x y z _ e => cases y <;> cases e

theorem surviving_tie : Path (ties (bypassArt chain)) jazz film := by
  rw [plate_splice]
  exact (splice_exact (by decide) (by decide)).mpr (.step chain_answer rfl)

def monday : Plate
  | jazz, art => true
  | _, _ => false
def tuesday : Plate
  | art, film => true
  | _, _ => false

theorem both_sessions : overlay (ties monday) (ties tuesday) = ties chain := by
  funext x y
  cases x <;> cases y <;> apply propext <;> unfold overlay ties <;> decide

theorem premature_hiding :
    Path (splice art (overlay (ties monday) (ties tuesday))) jazz film ∧
    ¬ Path (overlay (splice art (ties monday)) (splice art (ties tuesday))) jazz film := by
  constructor
  · rw [both_sessions, ← plate_splice]
    exact surviving_tie
  · rw [← plate_splice, ← plate_splice]
    have none : ∀ x y, ¬ overlay (ties (bypassArt monday)) (ties (bypassArt tuesday)) x y := by
      intro x y
      cases x <;> cases y <;> unfold overlay ties <;> decide
    intro p
    cases p with
    | one e => exact none _ _ e
    | step _ e => exact none _ _ e

def labels := [art,film,jazz]
def name : Label → String
  | art => "A"
  | film => "F"
  | jazz => "J"

-- The vertical position only keeps two knots from overlapping.
def commands (d : Plate) : String := String.join (labels.map fun top =>
  String.join (((labels.filter fun child => d child top).zipIdx).map fun (child,slot) =>
    "\\Tie{" ++ name top ++ "}{" ++ name child ++ "}{" ++ toString slot ++ "}"))

end Quipu.Plates
