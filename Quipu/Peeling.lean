import Quipu.Ancestors
import Quipu.Reference

/-!
Equalizer traces for unique primitive-positive definability.
An operation is stored as a total function. Only values on its scope matter.
No enumeration of diagrams or bound on their number of hidden ports is assumed.
-/
namespace Quipu.Peeling
open Quipu.Ancestors

abbrev Rel (D : Type) (n : Nat) := (Fin n → D) → Prop
abbrev Language (D : Type) := (n : Nat) → Rel D n → Prop
abbrev Scope (I D : Type) := Bundle (I → D)

variable {D I V : Type} {n : Nat} {Γ : Language D} {R : Rel D n}

def Preserves (H : Scope I D) (f : (I → D) → D) (S : Rel D n) :=
  ∀ v : Fin n → I → D, (∀ j, H (v j)) →
    (∀ i, S (fun j => v j i)) → S (fun j => f (v j))

def Pol (Γ : Language D) (H : Scope I D) (f : (I → D) → D) :=
  ∀ k S, Γ k S → Preserves H f S

def cut (H : Scope I D) (f : (I → D) → D) (i : I) : Scope I D :=
  fun c => H c ∧ f c = c i

inductive Reach (Γ : Language D) (I : Type) : Scope I D → Prop where
  | start : Reach Γ I (fun _ => True)
  | step {H f} (prev : Reach Γ I H) (good : Pol Γ H f) (i : I) :
      Reach Γ I (cut H f i)

def Invariant (Γ : Language D) (R : Rel D n) :=
  ∀ (I : Type), Small I → ∀ H f, Reach Γ I H → Pol Γ H f → Preserves H f R

/-- A finite conjunction over the language, with equality and the empty conjunction. -/
inductive Diagram (Γ : Language D) (V : Type) : ((V → D) → Prop) → Prop where
  | empty : Diagram Γ V (fun _ => True)
  | fact {k S} (base : Γ k S) (w : Fin k → V) : Diagram Γ V (fun t => S (t ∘ w))
  | eq (v w : V) : Diagram Γ V (fun t => t v = t w)
  | both {p q} (a : Diagram Γ V p) (b : Diagram Γ V q) :
      Diagram Γ V (fun t => p t ∧ q t)

/-- The projection on the visible ports maps satisfying assignments bijectively onto R.
Repeated visible ports implement equality. All variables, including hidden ones, are in V. -/
def UPP (Γ : Language D) (R : Rel D n) :=
  ∃ (V : Type) (_ : Small V) (port : Fin n → V) (ok : (V → D) → Prop),
    Diagram Γ V ok ∧ (∀ t, ok t → R (t ∘ port)) ∧
    (∀ x, R x → ∃ t, ok t ∧ t ∘ port = x) ∧
    ∀ t u, ok t → ok u → t ∘ port = u ∘ port → t = u

theorem Diagram.map {ok : (V → D) → Prop} (a : Diagram Γ V ok)
    (t : I → V → D) {H : Scope I D} {f : (I → D) → D}
    (hf : Pol Γ H f) (mem : ∀ v, H (fun i => t i v)) (sat : ∀ i, ok (t i)) :
    ok (fun v => f (fun i => t i v)) := by
  induction a with
  | empty => trivial
  | fact base w => exact hf _ _ base (fun j i => t i (w j)) (fun j => mem (w j)) sat
  | eq v w => exact congrArg f (funext sat)
  | both _ _ a b => exact ⟨a (fun i => (sat i).1), b (fun i => (sat i).2)⟩

/-- If the visible cords survive a trace, so does every cord of a unique lift. -/
theorem survive {ok : (V → D) → Prop} (a : Diagram Γ V ok) (port : Fin n → V)
    (uniq : ∀ t u, ok t → ok u → t ∘ port = u ∘ port → t = u)
    (t : I → V → D) (sat : ∀ i, ok (t i)) {H : Scope I D} (trace : Reach Γ I H)
    (visible : ∀ j, H (fun i => t i (port j))) : ∀ v, H (fun i => t i v) := by
  induction trace with
  | start => exact fun _ => trivial
  | @step H f _ good i ih =>
    have old := ih (fun j => (visible j).1)
    have agree := uniq _ _ (a.map t good old sat) (sat i) (funext fun j => (visible j).2)
    exact fun v => ⟨old v, congrFun agree v⟩

theorem sound (h : UPP Γ R) : Invariant Γ R := by
  obtain ⟨V, _, port, ok, a, out, lift, uniq⟩ := h
  intro I _ H f trace good v visible rows
  let t := fun i => Classical.choose (lift _ (rows i))
  have sat : ∀ i, ok (t i) := fun i => (Classical.choose_spec (lift _ (rows i))).1
  have eq : ∀ i, t i ∘ port = fun j => v j i :=
    fun i => (Classical.choose_spec (lift _ (rows i))).2
  have cols (j) : (fun i => t i (port j)) = v j := funext fun i => congrFun (eq i) j
  have keep := survive a port uniq t sat trace (fun j => (cols j).symm ▸ visible j)
  have image := out _ (a.map t good keep sat)
  change R (fun j => f (fun i => t i (port j))) at image
  simpa only [cols] using image

/-- The greatest set of cords determined over the input rows, not necessarily
a successful definition. Its existence does not require invariance of R. -/
def Rigid (Γ : Language D) (u : Fin n → I → D) (H : Scope I D) :=
  (∀ j, H (u j)) ∧ ∀ f, Pol Γ H f → ∀ i, (∀ j, f (u j) = u j i) →
    ∀ c, H c → f c = c i

theorem rigid_survives {u : Fin n → I → D} {H K : Scope I D}
    (fixed : Rigid Γ u K) (trace : Reach Γ I H) (keep : ∀ j, H (u j)) : Sub K H := by
  induction trace with
  | start => exact fun _ _ => trivial
  | @step H f _ good i ih =>
    have sub := ih (fun j => (keep j).1)
    have restrict : Pol Γ K f :=
      fun k S h v hv => good k S h v (fun j => sub _ (hv j))
    exact fun c hc => ⟨sub c hc, fixed.2 f restrict i (fun j => (keep j).2) c hc⟩

theorem unique_core {u : Fin n → I → D} {H K : Scope I D}
    (a : Reach Γ I H) (b : Reach Γ I K) (x : Rigid Γ u H) (y : Rigid Γ u K) :
    H = K := (rigid_survives x b y.1).eq (rigid_survives y a x.1)

theorem core (Γ : Language D) (u : Fin n → I → D) (fin : Small (I → D)) :
    ∃ H, Reach Γ I H ∧ Rigid Γ u H := by
  let p : Family (I → D) := fun H => Reach Γ I H ∧ ∀ j, H (u j)
  have existsMin : Up (Min p) (fun _ => True) := by
    rw [up_min fin]
    exact ⟨_, ⟨.start, fun _ => trivial⟩, fun _ _ => trivial⟩
  obtain ⟨H, ⟨⟨trace, vis⟩, least⟩, _⟩ := existsMin
  refine ⟨H, trace, vis, ?_⟩
  intro f good i eq c hc
  have sub := least (cut H f i) ⟨.step trace good i, fun j => ⟨vis j, eq j⟩⟩
    (fun _ h => h.1)
  exact (sub c hc).2

private theorem smallSub {X : Type} (fin : Small X) (p : X → Prop) :
    Small {x // p x} := by
  classical
  obtain ⟨xs, all⟩ := fin
  refine ⟨xs.filterMap (fun x => if h : p x then some ⟨x,h⟩ else none), ?_⟩
  rintro ⟨x,h⟩
  exact List.mem_filterMap.mpr ⟨x, all x, by simp [h]⟩

private theorem smallMaps (fin : Small I) (alphabet : Small D) [Nonempty D] :
    Small (I → D) := by
  classical
  obtain ⟨xs, all⟩ := fin
  obtain ⟨ds, cover⟩ := alphabet
  have partialCover (ys : List I) : ∃ fs : List (I → D),
      ∀ f : I → D, ∃ g ∈ fs, ∀ i ∈ ys, g i = f i := by
    induction ys with
    | nil =>
      let g := fun _ : I => Classical.choice (inferInstance : Nonempty D)
      exact ⟨[g], fun _ => ⟨g, by simp, by simp⟩⟩
    | cons a ys ih =>
      obtain ⟨fs, h⟩ := ih
      let put := fun (g : I → D) (d : D) i => if i = a then d else g i
      refine ⟨fs.flatMap (fun g => ds.map (put g)), ?_⟩
      intro f
      obtain ⟨g,hg,e⟩ := h f
      refine ⟨put g (f a), List.mem_flatMap.mpr
        ⟨g,hg,List.mem_map.mpr ⟨f a, cover _, rfl⟩⟩, ?_⟩
      intro i hi
      by_cases ha : i = a
      · simp [ha, put]
      · exact (if_neg ha).trans (e i ((List.mem_cons.mp hi).resolve_left ha))
  obtain ⟨fs,h⟩ := partialCover xs
  refine ⟨fs, fun f => ?_⟩
  obtain ⟨g,hg,e⟩ := h f
  have eq : g = f := funext fun i => e i (all i)
  exact eq ▸ hg

abbrev Rows (R : Rel D n) := {x // R x}
def ports (R : Rel D n) (j : Fin n) (r : Rows R) := r.val j

private theorem smallRows (fin : Small D) [Nonempty D] (R : Rel D n) :
    Small (Rows R) :=
  smallSub (smallMaps ⟨List.finRange n, fun i => by simp⟩ fin) R

/-- One distinguishing atom per excluded assignment suffices, even for infinite Γ. -/
private theorem finiteDiagram (fin : Small (V → D)) (p : (V → D) → Prop)
    (sep : ∀ t, ¬p t → ∃ q, Diagram Γ V q ∧ (∀ u, p u → q u) ∧ ¬q t) :
    Diagram Γ V p := by
  obtain ⟨xs,all⟩ := fin
  have gather (ts : List (V → D)) :
      ∃ q, Diagram Γ V q ∧ (∀ u, p u → q u) ∧ (∀ t ∈ ts, q t → p t) := by
    induction ts with
    | nil => exact ⟨_, .empty, fun _ _ => trivial, by simp⟩
    | cons t ts ih =>
      obtain ⟨q,hq,inc,exc⟩ := ih
      by_cases ht : p t
      · refine ⟨q,hq,inc,?_⟩
        intro u hu h
        rcases List.mem_cons.mp hu with rfl | mem
        · exact ht
        · exact exc u mem h
      · obtain ⟨b,hb,bs,bt⟩ := sep t ht
        refine ⟨_, .both hq hb, fun u h => ⟨inc u h, bs u h⟩, ?_⟩
        intro u hu h
        rcases List.mem_cons.mp hu with rfl | mem
        · exact (bt h.2).elim
        · exact exc u mem h.1
  obtain ⟨q,hq,inc,exc⟩ := gather xs
  have eq : q = p := funext fun t => propext ⟨exc t (all t), inc t⟩
  exact eq ▸ hq

section Finite
variable [Nonempty D]

open Classical in
noncomputable def extend (H : Scope I D) (t : {c // H c} → D) (c : I → D) : D :=
  if h : H c then t ⟨c,h⟩ else Classical.choice (inferInstance : Nonempty D)

theorem onScope {H : Scope I D} (t : {c // H c} → D) {c} (hc : H c) :
    extend H t c = t ⟨c,hc⟩ := by simp [extend,hc]

theorem canonicalDiagram (Γ : Language D) (H : Scope I D)
    (fin : Small (I → D)) (alphabet : Small D) :
    Diagram Γ {c // H c} (fun t => Pol Γ H (extend H t)) := by
  apply finiteDiagram (smallMaps (smallSub fin H) alphabet)
  intro t bad
  apply Classical.byContradiction
  intro none
  apply bad
  intro k S base v hv rows
  let w : Fin k → {c // H c} := fun j => ⟨v j, hv j⟩
  have eq (u : {c // H c} → D) : (fun j => extend H u (v j)) = u ∘ w :=
    funext fun j => onScope u (hv j)
  rw [eq]
  apply Classical.byContradiction
  intro neg
  refine none ⟨_, .fact base w, ?_, neg⟩
  intro u hu
  rw [← eq]
  exact hu k S base v hv rows

/-- One terminal scope on the rows of R suffices. No other input matrices
or traces need to be tested for the converse. -/
theorem single_test (fin : Small D) {H : Scope (Rows R) D}
    (trace : Reach Γ (Rows R) H) (rigid : Rigid Γ (ports R) H) :
    UPP Γ R ↔ ∀ f, Pol Γ H f → R (fun j => f (ports R j)) := by
  have size := smallRows fin R
  constructor
  · intro h f good
    exact sound h _ size H f trace good (ports R) rigid.1 (fun r => r.property)
  intro test
  let V := {c // H c}
  let port : Fin n → V := fun j => ⟨ports R j, rigid.1 j⟩
  let ok := fun t => Pol Γ H (extend H t)
  have cols (t : V → D) : (fun j => extend H t (ports R j)) = t ∘ port :=
    funext fun j => onScope t (rigid.1 j)
  have out (t) (ht : ok t) : R (t ∘ port) := cols t ▸ test _ ht
  have fs := smallMaps size fin
  refine ⟨V, smallSub fs H, port, ok, canonicalDiagram Γ H fs fin, out, ?_, ?_⟩
  · intro x hx
    let i : Rows R := ⟨x,hx⟩
    let t : V → D := fun c => c.val i
    refine ⟨t, ?_, rfl⟩
    intro k S _ v hv rows
    have eq : (fun j => extend H t (v j)) = fun j => v j i :=
      funext fun j => onScope t (hv j)
    exact eq.symm ▸ rows i
  · intro t u ht hu eq
    let i : Rows R := ⟨t ∘ port, out t ht⟩
    have a := rigid.2 _ ht i (fun j => congrFun (cols t) j)
    have b := rigid.2 _ hu i (fun j => congrFun ((cols u).trans eq.symm) j)
    funext c
    exact (onScope t c.property).symm.trans ((a _ c.property).trans
      ((b _ c.property).symm.trans (onScope u c.property)))

theorem characterization (fin : Small D) : UPP Γ R ↔ Invariant Γ R := by
  refine ⟨sound, fun safe => ?_⟩
  have size := smallRows fin R
  obtain ⟨H,trace,rigid⟩ := core Γ (ports R) (smallMaps size fin)
  apply (single_test fin trace rigid).mpr
  exact fun f good => safe _ size H f trace good (ports R) rigid.1 (fun r => r.property)

/-- Inclusion of languages up to unique definitions is exactly reverse
inclusion of reachable operations, with their scopes. -/
theorem duality (fin : Small D) (Γ Δ : Language D) :
    (∀ k S, Δ k S → UPP Γ S) ↔
    ∀ (I : Type), Small I → ∀ H f, Reach Γ I H → Pol Γ H f →
      Reach Δ I H ∧ Pol Δ H f := by
  constructor
  · intro defs I size H f trace good
    have move : ∀ K g, Reach Γ I K → Pol Γ K g → Pol Δ K g :=
      fun K g a b k S h => sound (defs k S h) I size K g a b
    refine ⟨?_, move H f trace good⟩
    clear good f
    induction trace with
    | start => exact .start
    | step prev pol i ih => exact .step ih (move _ _ prev pol) i
  · intro incl k S h
    apply (characterization fin).mpr
    intro I size H f trace good
    exact (incl I size H f trace good).2 k S h

end Finite

/-! A sharp depth hierarchy. Count only equalizer cuts, not the final test. -/

inductive Depth (Γ : Language D) (I : Type) : Nat → Scope I D → Prop where
  | start : Depth Γ I 0 (fun _ => True)
  | step {d H f} (prev : Depth Γ I d H) (good : Pol Γ H f) (i : I) :
      Depth Γ I (d+1) (cut H f i)

theorem Depth.reach {d H} (h : Depth Γ I d H) : Reach Γ I H := by
  induction h with
  | start => exact .start
  | step _ good i ih => exact .step ih good i

theorem Reach.depth {H} (h : Reach Γ I H) : ∃ d, Depth Γ I d H := by
  induction h with
  | start => exact ⟨0, .start⟩
  | step _ good i ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d+1, .step h good i⟩

namespace Ladder
abbrev Node (k : Nat) := Option (Fin k × Bool)
variable {k d : Nat}

def level : Node k → Nat
  | none => 0
  | some (j,_) => j.val + 1

def twin : Node k → Node k
  | none => none
  | some (j,b) => some (j,!b)

theorem same_level (x : Node k) : level (twin x) = level x := by
  cases x with
  | none => rfl
  | some a => cases a; rfl

theorem moved (x : Node k) (pos : 0 < level x) : twin x ≠ x := by
  cases x with
  | none => exact (Nat.lt_irrefl _ pos).elim
  | some a => rcases a with ⟨j, _ | _⟩ <;> simp [twin]

def link (x : Node k) : Rel (Node k) 2 :=
  fun w => w 0 = x ∧ level (w 1) = level x + 1

inductive rules (k : Nat) : Language (Node k) where
  | edge (x : Node k) : rules k 2 (link x)

def root (k : Nat) : Rel (Node k) 1 := fun w => w 0 = none
def constCol (I : Type) (x : Node k) := fun _ : I => x

/-- Even arbitrary arities cannot remove a lower level while its successor survives. -/
theorem pinned {H : Scope I (Node k)} {f} (good : Pol (rules k) H f)
    (x : Node k) (hx : level x < k) (a : H (constCol I x))
    (b : ∀ y, level y = level x + 1 → H (constCol I y)) :
    f (constCol I x) = x := by
  let y : Node k := some (⟨level x,hx⟩,false)
  let v : Fin 2 → I → Node k := fun j => if j = 0 then constCol I x else constCol I y
  have mem : ∀ j, H (v j) := by
    intro j
    by_cases h : j = 0
    · simpa [v,h] using a
    · simpa [v,h] using b y rfl
  exact (good 2 (link x) (.edge x) v mem (fun _ => ⟨rfl,rfl⟩)).1

theorem remaining {H : Scope I (Node k)} (trace : Depth (rules k) I d H)
    (x : Node k) (bound : level x + d ≤ k) : H (constCol I x) := by
  induction trace generalizing x with
  | start => trivial
  | step _ good i ih =>
    have a := ih x (by omega)
    exact ⟨a, pinned good x (by omega) a (fun y e => ih y (by omega))⟩

theorem lower_bound {H : Scope I (Node k)} {f} (trace : Depth (rules k) I d H)
    (short : d < k) (good : Pol (rules k) H f) : Preserves H f (root k) := by
  intro v _ rows
  have eq : v 0 = constCol I (none : Node k) := funext fun i => rows i
  change f (v 0) = none
  rw [eq]
  exact pinned good none (by simp [level]; omega)
    (remaining trace _ (by simp [level]; omega))
    (fun y e => remaining trace y (by rw [e]; simp [level]; omega))

def layers (k m : Nat) : Scope Unit (Node k) := fun c => level (c ()) ≤ m
def swapTop (m : Nat) (c : Unit → Node k) : Node k :=
  if level (c ()) = m then twin (c ()) else c ()

theorem legal (k m : Nat) : Pol (rules k) (layers k m) (swapTop m) := by
  intro n S h v hv rows
  cases h with
  | edge x =>
    obtain ⟨a,b⟩ := rows ()
    have lim : level (v 1 ()) ≤ m := hv 1
    change v 0 () = x at a
    change level (v 1 ()) = level x + 1 at b
    constructor
    · change swapTop m (v 0) = x
      rw [swapTop, a, if_neg (by omega)]
    · change level (swapTop m (v 1)) = level x + 1
      simp only [swapTop]
      split <;> simp [same_level,b]

theorem ladder_trace (k d m : Nat) (sum : m + d = k) :
    Depth (rules k) Unit d (layers k m) := by
  induction d generalizing m with
  | zero =>
    have all : layers k m = fun _ => True := by
      funext c
      apply propext
      simp only [layers, iff_true]
      cases c () with
      | none => simp [level]
      | some a => rcases a with ⟨i,b⟩; simp only [level]; omega
    rw [all]
    exact .start
  | succ d ih =>
    have a := Depth.step (ih (m+1) (by omega)) (legal k (m+1)) ()
    have eq : cut (layers k (m+1)) (swapTop (m+1)) () = layers k m := by
      funext c
      apply propext
      simp only [cut,layers,swapTop]
      split
      · have h := moved (c ()) (by omega)
        exact ⟨fun z => (h z.2).elim, fun _ => by omega⟩
      · exact ⟨fun z => by omega, fun _ => ⟨by omega,rfl⟩⟩
    exact eq ▸ a

theorem upper_bound (k : Nat) (pos : 0 < k) :
    ∃ H f, Depth (rules k) Unit k H ∧ Pol (rules k) H f ∧ ¬Preserves H f (root k) := by
  let y : Node k := some (⟨0,pos⟩,true)
  refine ⟨layers k 0, fun _ => y, ladder_trace k k 0 (by omega), ?_, ?_⟩
  · intro n S h v hv rows
    cases h with
    | edge x =>
      have a : level (v 1 ()) ≤ 0 := hv 1
      have b : level (v 1 ()) = level x + 1 := (rows ()).2
      omega
  · intro pass
    have bad : y = none := pass (fun _ _ => none) (fun _ => Nat.le_refl 0) (fun _ => rfl)
    contradiction

theorem impossible (k : Nat) (pos : 0 < k) : ¬UPP (rules k) (root k) := by
  obtain ⟨H,f,trace,good,fail⟩ := upper_bound k pos
  exact fun h => fail (sound h Unit ⟨[()],fun _ => by simp⟩ H f trace.reach good)

end Ladder

namespace Three
open Quipu.Reference

/-- The book's ordinary hide of a common intermediary. -/
def star : Cord (Fin 3) :=
  .hide (.join (.switchAt (some 0) none)
    (.join (.switchAt (some 1) none) (.switchAt (some 2) none)))

abbrev D3 := Fin 3
def target : Rel D3 3 := fun x => reads star x
theorem ordinary (x : Fin 3 → D3) :
    target x ↔ ∃ y : D3, x 0 ≠ y ∧ x 1 ≠ y ∧ x 2 ≠ y := Iff.rfl

inductive switches : Language D3 where
  | ne : switches 2 (fun x => x 0 ≠ x 1)

def flip (x : D3) : D3 := if x = 0 then 0 else if x = 1 then 2 else 1
def first (c : Fin 3 → D3) := flip (c 0)
def leftOver := cut (fun _ => True) first 0
def lastRead (c : Fin 3 → D3) : D3 := if c 1 = 1 then 2 else if c 2 = 1 then 1 else 0
def sample (j i : Fin 3) : D3 :=
  if j = 1 ∧ i = 2 then 1 else if j = 2 ∧ i = 1 then 1 else 0

theorem conflict : ¬UPP switches target := by
  intro h
  have a : Pol switches (fun _ => True) first := by
    intro k S base v _ rows
    cases base
    have inj : ∀ x y : D3, x ≠ y → flip x ≠ flip y := by decide
    exact inj _ _ (rows 0)
  have b : Pol switches leftOver lastRead := by
    intro k S base v hv rows
    cases base
    have fixed : ∀ x : D3, flip x = x → x = 0 := by decide
    exact False.elim ((rows 0) ((fixed _ (hv 0).2).trans (fixed _ (hv 1).2).symm))
  have input (i : Fin 3) : target (fun j => sample j i) := by
    apply (ordinary _).mpr
    have small : ∀ j i : Fin 3, sample j i ≠ 2 := by decide
    exact ⟨2, small 0 i, small 1 i, small 2 i⟩
  have keep : ∀ j, leftOver (sample j) := by
    have zero : ∀ j, first (sample j) = sample j 0 := by decide
    exact fun j => ⟨trivial,zero j⟩
  have bad := sound h (Fin 3) ⟨List.finRange 3, fun _ => by simp⟩ leftOver
    lastRead (.step .start a 0) b sample keep input
  obtain ⟨y,hy⟩ := (ordinary _).mp bad
  exact (show ∀ z : D3, ¬(0 ≠ z ∧ 1 ≠ z ∧ 2 ≠ z) by decide) y hy
end Three

end Quipu.Peeling
