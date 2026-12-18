import Quipu.Core

/-! What must survive to answer every permitted future comparison? -/
namespace Quipu.Boundary

variable {X : Type} {R S F : Ties X} {B : X → Prop} {a b : X}

/-- A later session may only tie names on the interface. -/
def On (B : X → Prop) (F : Ties X) := ∀ ⦃x y⦄, F x y → B x ∧ B y

def Table (B : X → Prop) (R : Ties X) : Ties X :=
  fun x y => B x ∧ B y ∧ Path R x y

-- Keep an unfinished old segment until we reach an interface name.
private theorem transfer
    (h : ∀ ⦃x y⦄, B x → B y → Path R x y → Path S x y)
    (legal : On B F) (p : Path (overlay R F) a b) (ha : B a) :
    ∀ z, B z → (b = z ∨ Path R b z) → Path (overlay S F) a z := by
  have old : Extends (overlay S F) S := tie_test.mpr fun _ _ e => .one (.inl e)
  induction p with
  | @one x y e =>
    intro z hz tail
    rcases e with r | f
    · apply old
      apply h ha hz
      exact tail.elim (fun eq => eq ▸ Path.one r) (fun q => (Path.one r).append q)
    · have head : Path (overlay S F) x y := .one (.inr f)
      exact tail.elim (fun eq => eq ▸ head)
        (fun q => head.append (old (h (legal f).2 hz q)))
  | @step x y w _ e ih =>
    intro z hz tail
    rcases e with r | f
    · apply ih ha z hz
      right
      exact tail.elim (fun eq => eq ▸ Path.one r) (fun q => (Path.one r).append q)
    · have head : Path (overlay S F) x w :=
        .step (ih ha y (legal f).1 (.inl rfl)) (.inr f)
      exact tail.elim (fun eq => eq ▸ head)
        (fun q => head.append (old (h (legal f).2 hz q)))

theorem continuation_iff :
    (∀ F, On B F → Table B (overlay R F) = Table B (overlay S F)) ↔
      Table B R = Table B S := by
  constructor
  · intro all
    have empty (r : Ties X) : overlay r (fun _ _ => False) = r := by
      funext i j
      simp [overlay]
    simpa only [empty] using all (fun _ _ => False) (fun _ _ e => False.elim e)
  · intro eq future legal
    have forward {r s : Ties X} (same : Table B r = Table B s) :
        ∀ ⦃x y⦄, Table B (overlay r future) x y → Table B (overlay s future) x y := by
      rintro x y ⟨hx,hy,p⟩
      refine ⟨hx,hy,transfer (S := s) ?_ legal p hx y hy (.inl rfl)⟩
      intro i j bi bj path
      have t : Table B r i j := ⟨bi,bj,path⟩
      rw [same] at t
      exact t.2.2
    funext x y
    exact propext ⟨fun e => forward eq e,fun e => forward eq.symm e⟩

/-- Different sessions may expose different sets of names. -/
def Trace {I : Type} (ports : I → X → Prop) (R : Ties X) : Ties X :=
  fun x y => ∃ i, Table (ports i) R x y

theorem trace_iff {I : Type} (ports : I → X → Prop) :
    Trace ports R = Trace ports S ↔
      ∀ i F, On (ports i) F →
        Table (ports i) (overlay R F) = Table (ports i) (overlay S F) := by
  have restrict (r : Ties X) (i : I) : Table (ports i) (Trace ports r) = Table (ports i) r := by
    have sound : Extends r (Trace ports r) :=
      tie_test.mpr fun _ _ e => by obtain ⟨_,_,_,p⟩ := e; exact p
    funext x y
    apply propext
    exact ⟨fun e => ⟨e.1,e.2.1,sound e.2.2⟩,fun e => ⟨e.1,e.2.1,.one ⟨i,e⟩⟩⟩
  constructor
  · intro same i
    apply continuation_iff.mpr
    rw [← restrict R i, same, restrict S i]
  · intro all
    funext x y
    unfold Trace
    exact propext (exists_congr fun i => by rw [continuation_iff.mp (all i)])

theorem trace_exact {I : Type} (ports : I → X → Prop) (R : Ties X) :
    Trace ports (Trace ports R) = Trace ports R := by
  have sound : Extends R (Trace ports R) :=
    tie_test.mpr fun _ _ e => by obtain ⟨_,_,_,p⟩ := e; exact p
  funext x y
  apply propext
  exact ⟨fun ⟨i,hx,hy,p⟩ => ⟨i,hx,hy,sound p⟩,
    fun ⟨i,t⟩ => ⟨i,t.1,t.2.1,.one ⟨i,t⟩⟩⟩

/-- A displayed knot must be visible at some permitted session. -/
def Public {I : Type} (ports : I → X → Prop) (R : Ties X) :=
  ∀ ⦃x y⦄, R x y → ∃ i, ports i x ∧ ports i y

theorem canonical {I : Type} (ports : I → X → Prop)
    (height : X → Nat) (up : ∀ ⦃x y⦄, R x y → height x < height y) :
    let A := Trace ports R
    Public ports (Cover A) ∧ Trace ports (Cover A) = A ∧
    ∀ S, Public ports S → Trace ports S = A → ∀ ⦃x y⦄, Cover A x y → S x y := by
  let A := Trace ports R
  have inc : ∀ ⦃x y⦄, Path R x y → height x < height y := by
    intro x y p
    induction p with
    | one e => exact up e
    | step _ e ih => exact Nat.lt_trans ih (up e)
  have gen : Path (Cover A) = Path A :=
    covers_generate height (fun _ _ e => by obtain ⟨_,_,_,p⟩ := e; exact inc p)
  have same : Trace ports (Cover A) = Trace ports A := by
    unfold Trace Table
    rw [gen]
  refine ⟨?_,same.trans (trace_exact ports R),?_⟩
  · intro x y edge
    obtain ⟨i,hx,hy,_⟩ := indispensable (R := A) rfl edge
    exact ⟨i,hx,hy⟩
  · intro S exposed eq
    change Trace ports S = A at eq
    have sub : Extends A S := by
      apply tie_test.mpr
      intro x y edge
      obtain ⟨i,hx,hy⟩ := exposed edge
      rw [← eq]
      exact .one ⟨i,hx,hy,.one edge⟩
    have rev : Extends S A := by
      rw [← eq]
      exact tie_test.mpr fun _ _ e => by obtain ⟨_,_,_,p⟩ := e; exact p
    have paths : Path S = Path A := by
      funext x y
      exact propext ⟨fun p => sub p,fun p => rev p⟩
    exact fun _ _ e => indispensable paths e

end Quipu.Boundary
