import Quipu.Peeling

/-!
Finite certificates on arbitrary alphabets. A test evaluates one matrix of
columns. A trace may use arbitrary maps; the tests specify which atoms must
survive. All tests use the same maps and the same selected rows.
-/
namespace Quipu.TraceLogic
open Quipu.Peeling Quipu.Ancestors

variable {D I V : Type} {n : Nat} {Γ : Language D} {R : Rel D n}

structure Probe (I D : Type) where
  {arity : Nat}
  rel : Rel D arity
  col : Fin arity → I → D

def TrueRows (a : Probe I D) : Prop := ∀ i, a.rel (fun j => a.col j i)
def Basic (Γ : Language D) (a : Probe I D) := Γ _ a.rel ∧ TrueRows a
def aim (R : Rel D n) : Probe (Rows R) D := ⟨R, ports R⟩

abbrev Op (I D : Type) := (I → D) → D
def Hit (f : Op I D) (a : Probe I D) := a.rel (f ∘ a.col)
def Stays (f : Op I D) (i : I) (a : Probe I D) := ∀ j, f (a.col j) = a.col j i

inductive Trace (I D : Type) where
  | stop (f : Op I D)
  | step (f : Op I D) (i : I) (rest : Trace I D)

def Pass : Trace I D → Probe I D → Prop
  | .stop f, a => Hit f a
  | .step f i t, a => Hit f a ∧ (Stays f i a → Pass t a)

def Forces (qs : List (Probe I D)) (a : Probe I D) :=
  ∀ t, (∀ q ∈ qs, Pass t q) → Pass t a

/-- A finite set of basic facts generates the desired test by trace implication. -/
def Cert (Γ : Language D) (a : Probe I D) :=
  ∃ qs, (∀ q ∈ qs, Basic Γ q) ∧ Forces qs a

private theorem gather {ok : (V → D) → Prop} (syn : Diagram Γ V ok)
    (t : I → V → D) (sat : ∀ i, ok (t i)) :
    ∃ qs : List (Probe I D), (∀ q ∈ qs, Basic Γ q) ∧
      (∀ f, (∀ q ∈ qs, Hit f q) → ok (fun w => f (fun i => t i w))) ∧
      (∀ f i, (∀ w, f (fun j => t j w) = t i w) → ∀ q ∈ qs, Stays f i q) := by
  induction syn with
  | empty => exact ⟨[], by simp, fun _ _ => trivial, by simp⟩
  | eq v w => exact ⟨[], by simp, fun f _ => congrArg f (funext sat), by simp⟩
  | @fact k S base w =>
    let a : Probe I D := ⟨S, fun j i => t i (w j)⟩
    refine ⟨[a], ?_, fun _ h => h a (by simp), ?_⟩
    · intro q h
      have e : q = a := by simpa using h
      exact e.symm ▸ (show Basic Γ a from ⟨base,sat⟩)
    · intro f i r q h
      have e : q = a := by simpa using h
      subst q
      exact fun j => r (w j)
  | both _ _ ih ik =>
    obtain ⟨xs,b,h,s⟩ := ih (fun i => (sat i).1)
    obtain ⟨ys,c,k,u⟩ := ik (fun i => (sat i).2)
    refine ⟨xs ++ ys, ?_, ?_, ?_⟩
    · exact fun q m => (List.mem_append.mp m).elim (b q) (c q)
    · exact fun f a => ⟨h f (fun q m => a q (List.mem_append_left _ m)),
        k f (fun q m => a q (List.mem_append_right _ m))⟩
    · exact fun f i a q m => (List.mem_append.mp m).elim (s f i a q) (u f i a q)

theorem local_sound (defn : UPP Γ R) (v : Fin n → I → D)
    (rows : ∀ i, R (fun j => v j i)) : Cert Γ (⟨R,v⟩ : Probe I D) := by
  obtain ⟨V,_,port,ok,syn,out,lift,uniq⟩ := defn
  let t := fun i => Classical.choose (lift _ (rows i))
  have sat : ∀ i, ok (t i) := fun i => (Classical.choose_spec (lift _ (rows i))).1
  have col (j) : (fun i => t i (port j)) = v j :=
    funext fun i => congrFun (Classical.choose_spec (lift _ (rows i))).2 j
  obtain ⟨qs,base,applyMap,agree⟩ := gather syn t sat
  refine ⟨qs,base,?_⟩
  have read (f : Op I D) :
      (fun w => f (fun i => t i w)) ∘ port = f ∘ v :=
    funext fun j => congrArg f (col j)
  intro tr
  induction tr with
  | stop f =>
    intro h
    change R (f ∘ v)
    exact read f ▸ out _ (applyMap f h)
  | step f i _ ih =>
    intro h
    have good := applyMap f (fun q m => (h q m).1)
    refine ⟨?_, fun survive => ih ?_⟩
    · change R (f ∘ v)
      exact read f ▸ out _ good
    · have eq := uniq _ _ good (sat i) ((read f).trans
        ((funext survive).trans (Classical.choose_spec (lift _ (rows i))).2.symm))
      exact fun q m => (h q m).2 (agree f i (congrFun eq) q m)

private def Pinned (qs : List (Probe I D)) (a : Probe I D) :=
  ∀ f i, (∀ q ∈ qs, Hit f q) → Stays f i a → ∀ q ∈ qs, Stays f i q

/-- A minimum-length forcing list cannot shed a fact when the output ports stay. -/
private theorem minimize {a : Probe I D} (cert : Cert Γ a) :
    ∃ qs, (∀ q ∈ qs, Basic Γ q) ∧ Forces qs a ∧ Pinned qs a := by
  classical
  obtain ⟨qs,base,force⟩ := cert
  suffices ∀ m (xs : List (Probe I D)), xs.length = m → (∀ q ∈ xs, Basic Γ q) →
      Forces xs a → ∃ ys, (∀ q ∈ ys, Basic Γ q) ∧ Forces ys a ∧ Pinned ys a from
    this _ qs rfl base force
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro xs len b h
    by_cases p : Pinned xs a
    · exact ⟨xs,b,h,p⟩
    apply Classical.byContradiction
    intro none
    apply p
    intro f i hit stay q mem
    let keep := fun x => decide (Stays f i x)
    let ys := xs.filter keep
    by_cases sub : Stays f i q
    · exact sub
    have lt : ys.length < m := by
      rw [← len]
      apply Nat.lt_of_not_ge
      intro ge
      have eq : ys = xs := (List.filter_sublist (p := keep) (l := xs)).eq_of_length_le ge
      have m' : q ∈ ys := eq.symm ▸ mem
      exact sub (of_decide_eq_true (List.mem_filter.mp m').2)
    apply False.elim
    apply none
    apply ih _ lt ys rfl (fun x hx => b x (List.mem_filter.mp hx).1)
    intro t pass
    exact (h (.step f i t) (fun x hx =>
      ⟨hit x hx, fun e => pass x (List.mem_filter.mpr ⟨hx,decide_eq_true e⟩)⟩)).2 stay


private theorem smallActive (xs : List (I → D)) : Small {c // c ∈ xs} := by
  exact ⟨xs.attach, fun c => by simp⟩

private theorem conjunction {qs : List (Probe I D)}
    (b : ∀ q ∈ qs, Basic Γ q) (H : Scope I D) [Nonempty D]
    (keep : ∀ q ∈ qs, ∀ j, H (q.col j)) :
    Diagram Γ {c // H c} (fun t => ∀ q ∈ qs, Hit (extend H t) q) := by
  induction qs with
  | nil => simpa using (Diagram.empty (Γ := Γ) (V := {c // H c}))
  | cons a tail ih =>
    let w : Fin a.arity → {c // H c} := fun j => ⟨a.col j,keep a (by simp) j⟩
    have piece : Diagram Γ {c // H c} (fun t => Hit (extend H t) a) := by
      have eq : (fun t => Hit (extend H t) a) = (fun t => a.rel (t ∘ w)) := by
        funext t
        exact congrArg a.rel (funext fun j => onScope t (keep a (by simp) j))
      rw [eq]
      exact .fact (b a (by simp)).1 w
    have rest := ih (fun q h => b q (by simp [h])) (fun q h => keep q (by simp [h]))
    simpa only [List.forall_mem_cons] using Diagram.both piece rest

private def columns (q : Probe I D) := (List.finRange q.arity).map q.col

private theorem listed (q : Probe I D) (j) : q.col j ∈ columns q :=
  List.mem_map.mpr ⟨j, by simp, rfl⟩

/-- Finite syntax, even if both the dictionary and set of rows are infinite. -/
theorem local_complete [Nonempty D] (cert : Cert Γ (aim R)) : UPP Γ R := by
  obtain ⟨qs,b,force,pin⟩ := minimize cert
  let xs := columns (aim R) ++ qs.flatMap columns
  let H : Scope (Rows R) D := fun c => c ∈ xs
  let V := {c // H c}
  have visible (j) : H (ports R j) := List.mem_append_left _ (listed (aim R) j)
  have hidden (q) (m : q ∈ qs) (j) : H (q.col j) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,m,listed q j⟩)
  let port : Fin n → V := fun j => ⟨ports R j, visible j⟩
  let ok := fun t => ∀ q ∈ qs, Hit (extend H t) q
  have read (t : V → D) : extend H t ∘ ports R = t ∘ port :=
    funext fun j => onScope t (visible j)
  have out (t) (ht : ok t) : R (t ∘ port) := by
    rw [← read t]
    exact force (.stop (extend H t)) ht
  have rigid (t) (ht : ok t) (i : Rows R) (eq : t ∘ port = i.val) (c : V) :
      t c = c.val i := by
    have stays : Stays (extend H t) i (aim R) :=
      fun j => congrFun ((read t).trans eq) j
    have all := pin _ i ht stays
    rw [← onScope t c.property]
    have e : c.val ∈ xs := c.property
    rcases List.mem_append.mp e with m | m
    · obtain ⟨j,_,e⟩ := List.mem_map.mp m
      rw [← e]
      exact stays j
    · obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp m
      obtain ⟨j,_,e⟩ := List.mem_map.mp mem
      rw [← e]
      exact all q hq j
  refine ⟨V,smallActive xs,port,ok,conjunction b H hidden,out,?_,?_⟩
  · intro x hx
    let i : Rows R := ⟨x,hx⟩
    let t : V → D := fun c => c.val i
    refine ⟨t,?_,rfl⟩
    intro q m
    have eq : extend H t ∘ q.col = fun j => q.col j i :=
      funext fun j => onScope t (hidden q m j)
    unfold Hit
    rw [eq]
    exact (b q m).2 i
  · intro t u ht hu eq
    let i : Rows R := ⟨t ∘ port,out t ht⟩
    exact funext fun c => (rigid t ht i rfl c).trans (rigid u hu i eq.symm c).symm

theorem finite_certificate [Nonempty D] : UPP Γ R ↔ Cert Γ (aim R) :=
  ⟨fun d => local_sound d (ports R) (fun r => r.property), local_complete⟩

#print axioms finite_certificate

end Quipu.TraceLogic
