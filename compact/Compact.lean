import Local
import MathEconLib.ForMathlib.LogicalCompactness

/-!
Compact preservation: close the truth tables of traces, not the alphabet.
The finite-local compactness lemma is the Boolean specialization in MathEconLib.
-/
namespace Quipu.TraceLogic
open Quipu.Peeling
open MathEconLib.LogicalCompactness

variable {D I : Type} {n : Nat} {Γ : Language D} {R : Quipu.Peeling.Rel D n}

abbrev Profile (I D : Type) := Probe I D → Bool

/-- Every finite panel is answered by a single ordinary trace. -/
def Limit (p : Profile I D) : Prop :=
  ∀ qs : List (Probe I D), ∃ t, ∀ q ∈ qs, p q = true ↔ Pass t q

def Models (p : Profile I D) (Γ : Language D) :=
  ∀ q, Basic Γ q → p q = true

def Respects (p : Profile I D) (R : Quipu.Peeling.Rel D n) :=
  ∀ v, TrueRows (⟨R,v⟩ : Probe I D) → p ⟨R,v⟩ = true

def Valid (Γ : Language D) (R : Quipu.Peeling.Rel D n) :=
  ∀ (I : Type) (p : Profile I D), Limit p → Models p Γ → Respects p R

theorem sound_limit (h : UPP Γ R) : Valid Γ R := by
  intro I p coherent good v rows
  obtain ⟨qs,base,force⟩ := local_sound h v rows
  let a : Probe I D := ⟨R,v⟩
  obtain ⟨t,matchp⟩ := coherent (a :: qs)
  exact (matchp a (by simp)).mpr (force t (fun q m =>
    (matchp q (by simp [m])).mp (good q (base q m))))

/-- Extract one coherent separating profile, rather than a different counterexample
for each finite list. Neither the alphabet nor the input rows carry a topology. -/
theorem compact_separation {a : Probe I D} (neg : ¬Cert Γ a) :
    ∃ p : Profile I D, Limit p ∧ Models p Γ ∧ p a ≠ true := by
  classical
  let Q := Probe I D
  let allowed := fun (xs : List Q) (bits : Fin xs.length → Bool) =>
    ∃ t, ¬Pass t a ∧ ∀ i, (bits i = true ↔ Pass t (xs.get i)) ∧
      (Basic Γ (xs.get i) → Pass t (xs.get i))
  have localSat (s : Finset (List Q)) :
      ∃ p : Profile I D, ∀ xs ∈ s, allowed xs (fun i => p (xs.get i)) := by
    let qs := s.toList.flatten.filter (fun q => decide (Basic Γ q))
    have base : ∀ q ∈ qs, Basic Γ q :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have bad : ¬Forces qs a := fun h => neg ⟨qs,base,h⟩
    unfold Forces at bad
    obtain ⟨t,h⟩ := Classical.not_forall.mp bad
    have pass : ∀ q ∈ qs, Pass t q := by
      exact Classical.byContradiction fun no => h (fun yes => (no yes).elim)
    refine ⟨fun q => decide (Pass t q), ?_⟩
    intro xs mem
    refine ⟨t, fun e => h (fun _ => e), ?_⟩
    intro i
    refine ⟨by simp, fun b => pass _ (List.mem_filter.mpr ⟨?_,decide_eq_true b⟩)⟩
    exact List.mem_flatten.mpr ⟨xs,by simpa using mem,List.get_mem _ _⟩
  obtain ⟨p,answer⟩ := finite_local_bool_compactness
    (Key := fun xs : List Q => Fin xs.length) (fun xs i => xs.get i) allowed localSat
  refine ⟨p,?_,?_,?_⟩
  · intro xs
    obtain ⟨t,_,ht⟩ := answer xs
    refine ⟨t,?_⟩
    intro q m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact (ht i).1
  · intro q b
    obtain ⟨_,_,ht⟩ := answer [q]
    exact (ht 0).1.mpr ((ht 0).2 b)
  · obtain ⟨_,no,ht⟩ := answer [a]
    exact fun h => no ((ht 0).1.mp h)

theorem one_panel [Nonempty D] :
    UPP Γ R ↔ ∀ p : Profile (Rows R) D, Limit p → Models p Γ → p (aim R) = true := by
  constructor
  · exact fun d p lim m => sound_limit d _ p lim m (ports R) (fun r => r.property)
  · intro pass
    apply local_complete
    apply Classical.byContradiction
    intro no
    obtain ⟨p,lim,m,bad⟩ := compact_separation no
    exact bad (pass p lim m)

theorem arbitrary_alphabet [Nonempty D] : UPP Γ R ↔ Valid Γ R := by
  refine ⟨sound_limit,fun h => one_panel.mpr ?_⟩
  exact fun p lim m => h _ p lim m (ports R) (fun r => r.property)

theorem arbitrary_duality [Nonempty D] (Γ Δ : Language D) :
    (∀ k S, Δ k S → UPP Γ S) ↔
    ∀ (I : Type) (p : Profile I D), Limit p → Models p Γ → Models p Δ := by
  constructor
  · intro defs I p lim m q b
    exact sound_limit (defs _ _ b.1) _ p lim m q.col b.2
  · intro inc k S b
    apply arbitrary_alphabet.mpr
    exact fun I p lim m v r => inc I p lim m ⟨S,v⟩ ⟨b,r⟩

#print axioms compact_separation
#print axioms one_panel
#print axioms arbitrary_alphabet
#print axioms arbitrary_duality
theorem finite_agreement [Nonempty D] (fin : Quipu.Ancestors.Small D) :
    Valid Γ R ↔ Invariant Γ R :=
  arbitrary_alphabet.symm.trans (characterization fin)

/-- The finite forcing certificate, the compact test, and finite syntax are
equivalent. No axiom of compactness is supplied by the caller. -/
theorem compact_certificate [Nonempty D] :
    Valid Γ R ↔ Cert Γ (aim R) :=
  arbitrary_alphabet.symm.trans finite_certificate

#print axioms finite_agreement
#print axioms compact_certificate

end Quipu.TraceLogic
