import Compact

/-!
One fixed binary relation on the disjoint union of two successor chains.
Every literal equalizer trace passes the target. A limit profile refutes it.
-/
namespace Quipu.TraceLogic.Successor
open Quipu.Peeling

abbrev Label := Sum Int Nat

def next : Label → Label
  | .inl z => .inl (z+1)
  | .inr m => .inr (m+1)

def edge : Quipu.Peeling.Rel Label 2 := fun x => next (x 1) = x 0
inductive rules : Language Label where
  | link : rules 2 edge

def line : Quipu.Peeling.Rel Label 1 := fun x => ∃ z : Int, x 0 = .inl z

theorem injective {x y : Label} (h : next x = next y) : x = y := by
  cases x <;> cases y <;> simp [next] at * <;> omega

theorem backwards (x : Nat → Label) (step : ∀ n, next (x (n+1)) = x n) :
    ∃ z : Int, x 0 = .inl z := by
  cases h : x 0 with
  | inl z => exact ⟨z,rfl⟩
  | inr m =>
    have all (n : Nat) : ∃ r : Nat, x n = .inr r ∧ r + n = m := by
      induction n with
      | zero => exact ⟨m,h,rfl⟩
      | succ n ih =>
        obtain ⟨r,e,b⟩ := ih
        have a := step n
        rw [e] at a
        cases h' : x (n+1) with
        | inl z => simp [h',next] at a
        | inr s =>
          simp [h',next] at a
          exact ⟨s,rfl,by omega⟩
    obtain ⟨r,_,e⟩ := all (m+1)
    omega

variable {I : Type}

def linkCols (x : Nat → I → Label) (n : Nat) : Fin 2 → I → Label :=
  fun j => if j = 0 then x n else x (n+1)

theorem protects (t : Trace I Label) (x : Nat → I → Label)
    (chain : ∀ n i, next (x (n+1) i) = x n i)
    (pass : ∀ n, Pass t ⟨edge,linkCols x n⟩) :
    Pass t ⟨line,fun _ => x 0⟩ := by
  induction t with
  | stop f => exact backwards (fun n => f (x n)) (fun n => pass n)
  | step f i _ ih =>
    have hs : ∀ n, next (f (x (n+1))) = f (x n) := fun n => (pass n).1
    refine ⟨backwards (fun n => f (x n)) hs, fun root => ih ?_⟩
    have agree (n : Nat) : f (x n) = x n i := by
      induction n with
      | zero => exact root 0
      | succ n prev => exact injective ((hs n).trans (prev.trans (chain n i).symm))
    intro n
    apply (pass n).2
    intro j
    change f (linkCols x n j) = linkCols x n j i
    unfold linkCols
    split <;> exact agree _

/-- No concrete full-power test of any arity, even infinite, detects the failure. -/
theorem all_literal (t : Trace I Label) (good : ∀ q, Basic rules q → Pass t q)
    (v : Fin 1 → I → Label) (rows : ∀ i, line (fun j => v j i)) :
    Pass t ⟨line,v⟩ := by
  let z := fun i => Classical.choose (rows i)
  let x := fun (n : Nat) (i : I) => (.inl (z i - (n : Int)) : Label)
  have c : ∀ n i, next (x (n+1) i) = x n i := by
    intro n i
    simp [next,x]
    omega
  have e : v = fun _ => x 0 := by
    funext j i
    have a : j = 0 := Subsingleton.elim _ _
    rw [a]
    simpa [x,z] using (show v 0 i = .inl (z i) from Classical.choose_spec (rows i))
  rw [e]
  exact protects t x c (fun n => good _ ⟨.link,fun i => c n i⟩)

/-- Translating the integer line far enough into the ray preserves any fixed finite window. -/
def shift (b : Nat) : Label → Label
  | .inl z => .inr (z + (b : Int)).toNat
  | .inr m => .inr m

theorem eventually_next (x : Label) :
    ∃ N : Nat, ∀ b ≥ N, next (shift b x) = shift b (next x) := by
  cases x with
  | inl z =>
    refine ⟨z.natAbs,?_⟩
    intro b hb
    simp [shift,next]
    omega
  | inr m => exact ⟨0, fun _ _ => rfl⟩

def zeroRow : Rows line := ⟨fun _ => .inl 0, 0, rfl⟩
def reading (b : Nat) : Op (Rows line) Label := fun c => shift b (c zeroRow)

theorem eventually_hit (q : Probe (Rows line) Label) (h : Basic rules q) :
    ∃ N : Nat, ∀ b ≥ N, Hit (reading b) q := by
  obtain ⟨S,v⟩ := q
  obtain ⟨base,rows⟩ := h
  cases base
  have eq : next (v 1 zeroRow) = v 0 zeroRow := rows zeroRow
  obtain ⟨N,hs⟩ := eventually_next (v 1 zeroRow)
  exact ⟨N, fun b hb => (hs b hb).trans (congrArg (shift b) eq)⟩

theorem no_certificate : ¬Cert rules (aim line) := by
  rintro ⟨qs,base,force⟩
  have joint (xs : List (Probe (Rows line) Label)) (all : ∀ q ∈ xs, Basic rules q) :
      ∃ N : Nat, ∀ b ≥ N, ∀ q ∈ xs, Hit (reading b) q := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons q tail ih =>
      obtain ⟨A,a⟩ := eventually_hit q (all q (by simp))
      obtain ⟨B,b⟩ := ih (fun r hr => all r (by simp [hr]))
      refine ⟨max A B, ?_⟩
      intro m hm r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · exact a m (by omega)
      · exact b m (by omega) r mem
  obtain ⟨N,h⟩ := joint qs base
  obtain ⟨z,hz⟩ := force (.stop (reading N)) (h N (Nat.le_refl _))
  change shift N (.inl 0) = .inl z at hz
  contradiction

theorem boundary : ¬UPP rules line ∧
    ∃ p : Profile (Rows line) Label, Limit p ∧ Models p rules ∧ p (aim line) ≠ true :=
  ⟨fun h => no_certificate (finite_certificate.mp h),compact_separation no_certificate⟩

#print axioms all_literal
#print axioms boundary
end Quipu.TraceLogic.Successor
