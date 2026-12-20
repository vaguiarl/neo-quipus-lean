import Quipu.Peeling

/-!
Variable-arity Boolean rules. A proper upset table excludes just the top
among upsets. Its positions can be arbitrarily numerous. We work against
UPP itself, not a bound on the number of auxiliary variables.
-/
namespace Quipu.Uniform
open Quipu.Ancestors Quipu.Peeling

variable {V : Type} {k n : Nat}

def Below (x y : V → Bool) := ∀ i, x i = true → y i = true

structure Compatible (ok : (V → Bool) → Prop) : Prop where
  zero : ok (fun _ => false)
  meet : ∀ x y, ok x → ok y → ok (fun i => x i && y i)
  glue : ∀ x y z, ok x → ok y → ok z → Below x z → Below y z →
    ok (fun i => x i || y i)

theorem inherit_diagram {Γ : Language Bool} {ok : (V → Bool) → Prop}
    (base : ∀ s S, Γ s S → Compatible S) (d : Diagram Γ V ok) :
    Compatible ok := by
  induction d with
  | empty => exact ⟨trivial, by intros; trivial, by intros; trivial⟩
  | fact h w =>
    have a := base _ _ h
    exact ⟨a.zero, fun x y => a.meet (x ∘ w) (y ∘ w),
      fun x y z hx hy hz xz yz => a.glue (x ∘ w) (y ∘ w) (z ∘ w) hx hy hz
        (fun i => xz (w i)) (fun i => yz (w i))⟩
  | eq v w =>
    exact ⟨rfl, fun _ _ hx hy => by simp only [hx,hy],
      fun _ _ _ hx hy _ _ _ => by simp only [hx,hy]⟩
  | both _ _ a b =>
    exact ⟨⟨a.zero, b.zero⟩,
      fun x y hx hy => ⟨a.meet x y hx.1 hy.1, b.meet x y hx.2 hy.2⟩,
      fun x y z hx hy hz xz yz =>
        ⟨a.glue x y z hx.1 hy.1 hz.1 xz yz, b.glue x y z hx.2 hy.2 hz.2 xz yz⟩⟩

variable {ok : (V → Bool) → Prop}

private theorem least_on (c : Compatible ok) (v : V) (w : V → Bool)
    (hw : ok w) (hv : w v = true) (xs : List (V → Bool)) :
    ∃ z, ok z ∧ z v = true ∧ ∀ x ∈ xs, ok x → x v = true → Below z x := by
  induction xs with
  | nil => exact ⟨w, hw, hv, by simp⟩
  | cons a xs ih =>
    obtain ⟨z,hz,hv',le⟩ := ih
    by_cases ha : ok a ∧ a v = true
    · refine ⟨_, c.meet a z ha.1 hz, Bool.and_eq_true_iff.mpr ⟨ha.2,hv'⟩, ?_⟩
      intro x h hx xv i hi
      rcases List.mem_cons.mp h with rfl | h
      · exact (Bool.and_eq_true_iff.mp hi).1
      · exact le x h hx xv i (Bool.and_eq_true_iff.mp hi).2
    · refine ⟨z,hz,hv',?_⟩
      intro x h hx xv
      rcases List.mem_cons.mp h with rfl | h
      · exact (ha ⟨hx,xv⟩).elim
      · exact le x h hx xv

private theorem cover_off (c : Compatible ok) (v : V) (z : V → Bool) (hz : ok z)
    (port : Fin n → V)
    (miss : ∀ j, z (port j) = true → ∃ x, ok x ∧ x (port j) = true ∧ x v ≠ true)
    (js : List (Fin n)) :
    ∃ y, ok y ∧ y v ≠ true ∧ Below y z ∧
      ∀ j ∈ js, z (port j) = true → y (port j) = true := by
  induction js with
  | nil => exact ⟨_, c.zero, by simp, by intro i; simp, by simp⟩
  | cons j js ih =>
    obtain ⟨y,hy,vy,yz,all⟩ := ih
    by_cases hj : z (port j) = true
    · obtain ⟨x,hx,xj,vx⟩ := miss j hj
      have xz : Below (fun i => x i && z i) z :=
        fun _ h => (Bool.and_eq_true_iff.mp h).2
      refine ⟨_, c.glue _ _ _ (c.meet _ _ hx hz) hy hz xz yz, ?_, ?_, ?_⟩
      · simp [vx,vy]
      · intro i h
        exact (Bool.or_eq_true_iff.mp h).elim (xz i) (yz i)
      · intro i hi zi
        rcases List.mem_cons.mp hi with rfl | hi
        · simp [xj,hj]
        · exact Bool.or_eq_true_iff.mpr (.inr (all i hi zi))
    · refine ⟨y,hy,vy,yz,?_⟩
      intro i hi zi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (hj zi).elim
      · exact all i hi zi

/-- No live hidden cord can implement a new Boolean function. -/
theorem port_copy (fin : Small V) (c : Compatible ok) (port : Fin n → V)
    (uniq : ∀ x y, ok x → ok y → x ∘ port = y ∘ port → x = y)
    (v : V) (live : ∃ w, ok w ∧ w v = true) :
    ∃ j, ∀ x, ok x → x v = x (port j) := by
  classical
  obtain ⟨xs,hxs⟩ := smallMaps fin
    (show Small Bool from ⟨[false,true],fun b => by cases b <;> simp⟩)
  obtain ⟨w,hw,vw⟩ := live
  obtain ⟨z,hz,vz,le⟩ := least_on c v w hw vw xs
  apply Classical.byContradiction
  intro no
  have miss (j) (hj : z (port j) = true) :
      ∃ x, ok x ∧ x (port j) = true ∧ x v ≠ true := by
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨j, fun x hx => ?_⟩
    exact Bool.eq_iff_iff.mpr ⟨fun h => le x (hxs x) hx h _ hj,
      fun h => Classical.byContradiction fun hv => bad ⟨x,hx,h,hv⟩⟩
  obtain ⟨y,hy,vy,yz,all⟩ := cover_off c v z hz port miss (List.finRange n)
  have e := uniq y z hy hz (funext fun j =>
    Bool.eq_iff_iff.mpr ⟨yz (port j), all j (by simp)⟩)
  exact vy (e.symm ▸ vz)

abbrev OrderOn (n : Nat) := Fin n → Fin n → Prop
def Upward (P : OrderOn k) (x : Fin k → Bool) :=
  ∀ i j, P i j → x i = true → x j = true
def Proper (P : OrderOn k) (x : Fin k → Bool) :=
  Upward P x ∧ ¬ ∀ i, x i = true

inductive Basis (P : OrderOn k) (Q : OrderOn n) : Language Bool where
  | source : Basis P Q k (Proper P)
  | order : Basis P Q n (Upward Q)

variable {P : OrderOn k} {Q : OrderOn n}

def Covers (P : OrderOn k) (Q : OrderOn n) :=
  ∃ g : Fin k → Fin n, (∀ i j, P i j → Q (g i) (g j)) ∧ ∀ y, ∃ i, Q (g i) y

private theorem upwards (P : OrderOn k) : Compatible (Upward P) where
  zero := by intro i j _; simp
  meet x y hx hy i j e h := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨hx i j e a,hy i j e b⟩
  glue x y _ hx hy _ _ _ i j e h :=
    Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp (hx i j e) (hy i j e))

theorem proper_compatible (a : Fin k) (P : OrderOn k) : Compatible (Proper P) where
  zero := ⟨(upwards P).zero, fun h => by simpa using h a⟩
  meet x y hx hy := ⟨(upwards P).meet x y hx.1 hy.1,
    fun h => hx.2 fun i => (Bool.and_eq_true_iff.mp (h i)).1⟩
  glue x y z hx hy hz xz yz := ⟨(upwards P).glue x y z hx.1 hy.1 hz.1 xz yz,
    fun h => hz.2 fun i => (Bool.or_eq_true_iff.mp (h i)).elim (xz i) (yz i)⟩

private theorem union_up {t : V → Bool} (ht : ∀ v, t v = true ↔ ∃ x, ok x ∧ x v = true)
    (w : Fin k → V) (sat : ∀ x, ok x → Upward P (x ∘ w)) :
    Upward P (t ∘ w) := by
  intro i j p h
  obtain ⟨x,hx,ix⟩ := (ht _).mp h
  exact (ht _).mpr ⟨x,hx,sat _ hx i j p ix⟩

/-- If the union of all solutions fails, one source atom has every input live. -/
private theorem bad_atom {t : V → Bool} (ht : ∀ v, t v = true ↔ ∃ x, ok x ∧ x v = true)
    {localOk : (V → Bool) → Prop} (d : Diagram (Basis P Q) V localOk)
    (sat : ∀ x, ok x → localOk x) (bad : ¬ localOk t) :
    ∃ w : Fin k → V, (∀ x, ok x → Proper P (x ∘ w)) ∧ ∀ i, t (w i) = true := by
  classical
  induction d with
  | empty => exact (bad trivial).elim
  | fact h w =>
    cases h with
    | order => exact (bad (union_up ht w sat)).elim
    | source =>
      exact ⟨w,sat,Classical.byContradiction fun no =>
        bad ⟨union_up ht w (fun x h => (sat x h).1),no⟩⟩
  | eq v w =>
    apply False.elim
    apply bad
    apply Bool.eq_iff_iff.mpr
    rw [ht,ht]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,(sat x hx).symm.trans h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,(sat x hx).trans h⟩
  | @both left _ _ _ a b =>
    by_cases h : left t
    · exact b (fun x hx => (sat x hx).2) fun hn => bad ⟨h,hn⟩
    · exact a (fun x hx => (sat x hx).1) h

structure Target (Q : OrderOn n) : Prop where
  refl : ∀ i, Q i i
  trans : ∀ i j l, Q i j → Q j l → Q i l
  noLeast : ∀ i, ¬ ∀ j, Q i j

private theorem to_cover (q : Target Q) (g : Fin k → Fin n)
    (maps : ∀ x, Proper Q x → Proper P (x ∘ g)) : Covers P Q := by
  classical
  refine ⟨g,?_,?_⟩
  · intro i j e
    let x := fun y => decide (Q (g i) y)
    have h : Proper Q x :=
      ⟨fun u v uv hu => decide_eq_true (q.trans _ _ _ (of_decide_eq_true hu) uv),
       fun all => q.noLeast (g i) fun y => of_decide_eq_true (all y)⟩
    exact of_decide_eq_true ((maps x h).1 i j e (decide_eq_true (q.refl _)))
  · intro y
    apply Classical.byContradiction
    intro no
    let x := fun j => decide (¬ Q j y)
    have h : Proper Q x :=
      ⟨fun u v uv hu => decide_eq_true fun vy =>
        of_decide_eq_true hu (q.trans _ _ _ uv vy),
       fun all => of_decide_eq_true (all y) (q.refl _)⟩
    exact (maps x h).2 fun i => decide_eq_true fun hi => no ⟨i,hi⟩

/-- The exact variable-arity placement test, even allowing unrestricted hidden
variables and repeated ports. Q has at least two minimal classes. -/
theorem upp_iff_cover (a : Fin k) (q : Target Q) :
    UPP (Basis P Q) (Proper Q) ↔ Covers P Q := by
  classical
  constructor
  · rintro ⟨V,fin,port,ok,d,out,lift,uniq⟩
    have c : Compatible ok := by
      apply inherit_diagram _ d
      intro s S h
      cases h with
      | order => exact upwards _
      | source => exact proper_compatible a _
    let t := fun v => decide (∃ x, ok x ∧ x v = true)
    have ht (v) : t v = true ↔ ∃ x, ok x ∧ x v = true := by simp [t]
    have bad : ¬ ok t := by
      intro h
      apply (out t h).2
      intro j
      let x := fun i => decide (Q j i)
      have hx : Proper Q x :=
        ⟨fun u v uv hu => decide_eq_true (q.trans _ _ _ (of_decide_eq_true hu) uv),
          fun all => q.noLeast j fun y => of_decide_eq_true (all y)⟩
      obtain ⟨w,hw,e⟩ := lift x hx
      exact (ht _).mpr ⟨w,hw,(congrFun e j).trans (decide_eq_true (q.refl j))⟩
    obtain ⟨w,sat,live⟩ := bad_atom ht d (fun _ h => h) bad
    have copies (i) := port_copy fin c port uniq (w i) ((ht _).mp (live i))
    let g := fun i => Classical.choose (copies i)
    apply to_cover q g
    intro x hx
    obtain ⟨y,hy,rfl⟩ := lift x hx
    have e : y ∘ w = (y ∘ port) ∘ g :=
      funext fun i => Classical.choose_spec (copies i) y hy
    exact e ▸ sat y hy
  · rintro ⟨g,mono,hit⟩
    refine ⟨Fin n,⟨List.finRange n,fun i => by simp⟩,id,_,
      .both (.fact .order id) (.fact .source g),?_,?_,fun _ _ _ _ h => h⟩
    · intro x hx
      exact ⟨hx.1,fun all => hx.2.2 fun i => all (g i)⟩
    · intro x hx
      refine ⟨x,⟨hx.1,fun i j ij => hx.1 _ _ (mono i j ij),?_⟩,rfl⟩
      intro all
      apply hx.2
      intro y
      obtain ⟨i,hi⟩ := hit y
      exact hx.1 _ _ hi (all i)

end Quipu.Uniform
