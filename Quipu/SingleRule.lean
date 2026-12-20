import Quipu.Embedding

/-!
One Boolean rule suffices. The all-zero cord survives every legal cut.
Using it as a guard, every surviving reading must preserve implication.
-/
namespace Quipu.Embedding
open Quipu.Ancestors Quipu.Peeling Quipu.Uniform Point

variable {n : Nat} {G H : Graph n} {I : Type}

inductive Only (G : Graph n) : Language Bool where
  | source : Only G (5*n) (Proper (orderOf G))

private theorem bits : Small Bool :=
  ⟨[false,true],fun b => by cases b <;> simp⟩

theorem zero_survives (i : Fin n) {K : Scope I Bool} (r : Reach (Only G) I K) :
    K (fun _ => false) := by
  induction r with
  | start => trivial
  | @step K f prev pol j ih =>
    refine ⟨ih,?_⟩
    have h := pol _ _ .source (fun _ _ => false) (fun _ => ih)
      (fun _ => ⟨by intro i l _; simp, by
        intro all
        have := all (index (pin i 0))
        contradiction⟩)
    cases e : f (fun _ => false) with
    | false => rfl
    | true => exact (h.2 fun _ => e).elim

private def wire (a b : I → Bool) : Point n → I → Bool
  | pin _ c => if c = 0 then a else fun _ => false
  | _ => b

private theorem wire_ok (i : Fin n) {a b : I → Bool} (ab : Below a b) (t : I) :
    Proper (orderOf G) (fun j => wire a b (read j) t) := by
  constructor
  · intro j l e
    change wire a b (read j) t = true → wire a b (read l) t = true
    unfold orderOf at e
    cases ej : read j <;> cases el : read l <;> rw [ej,el] at e <;>
      simp only [Le] at e
    · rw [e.1,e.2]
      exact id
    · simp only [wire]; split
      · exact ab t
      · simp
    · simp only [wire]; split
      · exact ab t
      · simp
    · exact id
    · exact id
  · intro all
    simpa [wire] using all (index (pin i 1))

theorem monotone_reading (i : Fin n) {K : Scope I Bool} {f : (I → Bool) → Bool}
    (r : Reach (Only G) I K) (pol : Pol (Only G) K f)
    {a b : I → Bool} (ha : K a) (hb : K b) (ab : Below a b) :
    f a = true → f b = true := by
  let v := fun j : Fin (5*n) => wire a b (read j)
  have onK (j) : K (v j) := by
    unfold v
    cases read j <;> simp only [wire]
    · split
      · exact ha
      · exact zero_survives i r
    · exact hb
    · exact hb
  have h := pol _ _ .source v onK (wire_ok i ab)
  have e : orderOf G (index (pin i 0)) (index (row i)) := by
    simp [orderOf,Le,Near]
  simpa [v,wire] using h.1 _ _ e

/-- A single rule and a target of the same arity. The implication table in
upp_iff_subgraph follows on every reachable scope, not just on the full power. -/
theorem single_iff_subgraph (hn : 5 ≤ n) (simple : ∀ i, ¬ G i i) :
    UPP (Only G) (Proper (orderOf H)) ↔ Embeds G H := by
  rw [← upp_iff_subgraph hn simple]
  let B := Basis (orderOf G) (orderOf H)
  have restrict {J : Type} (K : Scope J Bool) (f) (p : Pol B K f) : Pol (Only G) K f := by
    intro k S h
    cases h
    exact p _ _ .source
  have expand {J : Type} (K : Scope J Bool) (f) (t : Reach (Only G) J K)
      (p : Pol (Only G) K f) : Pol B K f := by
    intro k S h
    cases h with
    | source => exact p _ _ .source
    | order =>
      intro v hv rows i j e
      exact monotone_reading ⟨0,by omega⟩ t p (hv i) (hv j) fun a => rows a i j e
  rw [characterization bits,characterization bits]
  constructor
  · intro ok J size K f t p
    refine ok J size K f ?_ (restrict K f p)
    clear p
    induction t with
    | start => exact .start
    | step _ pol j ih => exact .step ih (restrict _ _ pol) j
  · intro ok J size K f t p
    refine ok J size K f ?_ (expand K f t p)
    clear p
    induction t with
    | start => exact .start
    | step prev pol j ih => exact .step ih (expand _ _ prev pol) j

/-- Even the source graph can be fixed by its size: take a directed path. -/
def chain (n : Nat) : Graph n := fun i j => i.val + 1 = j.val

theorem single_iff_path (hn : 5 ≤ n) :
    UPP (Only (chain n)) (Proper (orderOf H)) ↔
      ∃ σ : Fin n → Fin n, Function.Injective σ ∧ Function.Surjective σ ∧
        ∀ i j : Fin n, i.val + 1 = j.val → H (σ i) (σ j) := by
  rw [single_iff_subgraph hn (by intro i; unfold chain; omega)]
  constructor
  · rintro ⟨σ,inj,edges⟩
    exact ⟨σ,inj,onto inj,edges⟩
  · rintro ⟨σ,inj,_,edges⟩
    exact ⟨σ,inj,edges⟩

/- Size of the *listed* representation. Select every upper point and
any proper subset of the 3n pins. Distinct pin selections stay distinct. -/
def Pins (n : Nat) := {p : Fin n → Fin 3 → Bool // ¬ ∀ i c, p i c = true}

private def fill (p : Pins n) : Point n → Bool
  | pin i c => p.val i c
  | _ => true

def listRow (G : Graph n) (p : Pins n) :
    {x // Proper (orderOf G) x} := by
  refine ⟨fun j => fill p (read j),?_,?_⟩
  · intro j l e
    change fill p (read j) = true → fill p (read l) = true
    unfold orderOf at e
    cases ej : read j <;> cases el : read l <;> rw [ej,el] at e <;>
      simp only [Le] at e
    · rw [e.1,e.2]
      exact id
    all_goals exact fun _ => rfl
  · intro all
    apply p.property
    intro i c
    simpa only [read_index,fill] using all (index (pin i c))

theorem listed_lower_bound (G : Graph n) : Function.Injective (listRow G) := by
  intro a b e
  apply Subtype.ext
  funext i c
  have h := congrFun (congrArg Subtype.val e) (index (pin i c))
  simpa only [listRow,read_index,fill] using h

end Quipu.Embedding
