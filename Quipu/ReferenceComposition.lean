import Quipu.Ancestors
import Quipu.Reference

/-! Reference composition with source provenance. Each entry is a family of
bundles. Surviving a withdrawal means at least one whole bundle remains. -/
namespace Quipu.ReferenceComposition
open Ancestors Reference

abbrev Table (G X Y : Type) := X → Y → Family G
variable {G X Y Z W : Type}

def readAt (e : Bundle G) (r : Table G X Y) : Link X Y :=
  fun x y => Up (r x y) e

def reduce (r : Table G X Y) : Table G X Y := fun x y => Min (r x y)
def Reduced (r : Table G X Y) := reduce r = r

def routes (r : Table G X Y) (s : Table G Y Z) : Table G X Z :=
  fun x z c => ∃ y a b, r x y a ∧ s y z b ∧ c = merge a b

def compose (r : Table G X Y) (s : Table G Y Z) : Table G X Z := reduce (routes r s)
def alt (r s : Table G X Y) : Table G X Y :=
  reduce fun x y c => r x y c ∨ s x y c
def unitTable : Table G X X := fun x y c => x = y ∧ ∀ g, ¬c g
def voidTable : Table G X Y := fun _ _ _ => False
def flip (r : Table G X Y) : Table G Y X := fun y x => r x y

theorem reduced (r : Table G X Y) : Reduced (reduce r) := by
  funext x y; exact min_twice _

theorem read_reduce (fin : Small G) (e : Bundle G) (r : Table G X Y) :
    readAt e (reduce r) = readAt e r := by
  funext x y; exact congrFun (up_min fin _) e

theorem table_iff (fin : Small G) (r s : Table G X Y) :
    reduce r = reduce s ↔ ∀ e, readAt e r = readAt e s := by
  constructor
  · intro eq e
    rw [← read_reduce fin e r, eq, read_reduce fin]
  · intro h
    funext x y
    exact (canonical fin _ _).mpr (funext fun e => congrFun (congrFun (h e) x) y)

theorem ext (fin : Small G) {r s : Table G X Y} (hr : Reduced r) (hs : Reduced s)
    (h : ∀ e, readAt e r = readAt e s) : r = s :=
  hr.symm.trans (((table_iff fin r s).mpr h).trans hs)

theorem read_routes (e : Bundle G) (r : Table G X Y) (s : Table G Y Z) :
    readAt e (routes r s) = chain (readAt e r) (readAt e s) := by
  funext x z; apply propext
  constructor
  · rintro ⟨_,⟨y,a,b,ha,hb,rfl⟩,sub⟩
    obtain ⟨h,k⟩ := (merge_sub a b e).mp sub
    exact ⟨y,⟨a,ha,h⟩,b,hb,k⟩
  · rintro ⟨y,⟨a,ha,h⟩,b,hb,k⟩
    exact ⟨_,⟨y,a,b,ha,hb,rfl⟩,(merge_sub a b e).mpr ⟨h,k⟩⟩

/-- Withdraw once at the root, or re-evaluate both fragments on the same
survivors and join at the actual intermediate reference. -/
theorem replay (fin : Small G) (e : Bundle G) (r : Table G X Y) (s : Table G Y Z) :
    readAt e (compose r s) = chain (readAt e r) (readAt e s) := by
  rw [compose,read_reduce fin,read_routes]

/-- Every positive endpoint assertion has a canonical ancestor family;
the ancestors of the composite are obtained from those of its fragments. -/
theorem ancestor_chain (fin : Small G) (p : Table G X Y) (q : Table G Y Z)
    (hp : ∀ x y, Positive (p x y)) (hq : ∀ y z, Positive (q y z)) :
    compose (reduce p) (reduce q) =
      reduce (fun x z e => ∃ y, p x y e ∧ q y z e) := by
  let t : Table G X Z := fun x z e => ∃ y, p x y e ∧ q y z e
  have ht (x z) : Positive (t x z) := by
    rintro a b sub ⟨y,h,k⟩
    exact ⟨y,hp _ _ a b sub h,hq _ _ a b sub k⟩
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e
  rw [replay fin]
  funext x z
  change (∃ y, Up (Min (p x y)) e ∧ Up (Min (q y z)) e) = Up (Min (t x z)) e
  simp only [recover fin (hp _ _), recover fin (hq _ _), recover fin (ht _ _)]
  rfl

/-- Equality of actual minimal bundles, not just agreement on today's output. -/
theorem assoc (fin : Small G) (r : Table G X Y) (s : Table G Y Z) (t : Table G Z W) :
    compose (compose r s) t = compose r (compose s t) := by
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; simp only [replay fin,chain_assoc]

theorem read_alt (fin : Small G) (e : Bundle G) (r s : Table G X Y) :
    readAt e (alt r s) = either (readAt e r) (readAt e s) := by
  rw [alt,read_reduce fin]
  funext x y; apply propext
  constructor
  · rintro ⟨a,h,sub⟩
    exact h.elim (fun i => .inl ⟨a,i,sub⟩) (fun j => .inr ⟨a,j,sub⟩)
  · rintro (⟨a,h,sub⟩ | ⟨a,h,sub⟩)
    · exact ⟨a,.inl h,sub⟩
    · exact ⟨a,.inr h,sub⟩

theorem idempotent_alt (fin : Small G) {r : Table G X Y} (h : Reduced r) :
    alt r r = r := by
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact h
  intro e; rw [read_alt fin]; funext x y; simp [either]

theorem distribute_left (fin : Small G) (r : Table G X Y) (s t : Table G Y Z) :
    compose r (alt s t) = alt (compose r s) (compose r t) := by
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; simp only [replay fin,read_alt fin,chain_either]

theorem distribute_right (fin : Small G) (r s : Table G X Y) (t : Table G Y Z) :
    compose (alt r s) t = alt (compose r t) (compose s t) := by
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; simp only [replay fin,read_alt fin,either_chain]

theorem read_unit (e : Bundle G) :
    readAt e (unitTable : Table G X X) = same := by
  funext x y; apply propext
  exact ⟨fun ⟨_,⟨eq,_⟩,_⟩ => eq,
    fun h => ⟨fun _ => False,⟨h,fun _ => id⟩,fun _ => False.elim⟩⟩

theorem unit_left (fin : Small G) (r : Table G X Y) :
    compose unitTable r = reduce r := by
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; rw [replay fin,read_unit,same_left,read_reduce fin]

theorem unit_right (fin : Small G) (r : Table G X Y) :
    compose r unitTable = reduce r := by
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; rw [replay fin,read_unit,same_right,read_reduce fin]

theorem zero_left (r : Table G X Y) : compose (voidTable : Table G W X) r = voidTable := by
  funext x y c; apply propext
  exact ⟨fun h => by obtain ⟨_,_,_,bad,_⟩ := h.1; exact bad,False.elim⟩

theorem zero_right (r : Table G X Y) : compose r (voidTable : Table G Y W) = voidTable := by
  funext x y c; apply propext
  exact ⟨fun h => by obtain ⟨_,_,_,_,bad,_⟩ := h.1; exact bad,False.elim⟩

theorem flip_compose (fin : Small G) (r : Table G X Y) (s : Table G Y Z) :
    flip (compose r s) = compose (flip s) (flip r) := by
  have swap {U V : Type} (e : Bundle G) (a : Table G U V) :
      readAt e (flip a) = reverse (readAt e a) := rfl
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; rw [swap, replay fin, replay fin, reverse_chain, swap, swap]

/-- Forget which intermediate supported each side before composing. -/
def detachedRoutes (r : Table G X Y) (s : Table G Y Z) : Table G X Z :=
  fun x z c => ∃ i j a b, r x i a ∧ s j z b ∧ c = merge a b

def detached (r : Table G X Y) (s : Table G Y Z) :=
  reduce (detachedRoutes r s)

theorem detached_read (fin : Small G) (e : Bundle G)
    (r : Table G X Y) (s : Table G Y Z) (x : X) (z : Z) :
    readAt e (detached r s) x z ↔ (∃ i, readAt e r x i) ∧ (∃ j, readAt e s j z) := by
  rw [detached,read_reduce fin]
  constructor
  · rintro ⟨_,⟨i,j,a,b,l,k,rfl⟩,sub⟩
    obtain ⟨u,v⟩ := (merge_sub a b e).mp sub
    exact ⟨⟨i,a,l,u⟩,j,b,k,v⟩
  · rintro ⟨⟨i,a,l,u⟩,j,b,k,v⟩
    exact ⟨_,⟨i,j,a,b,l,k,rfl⟩,(merge_sub a b e).mpr ⟨u,v⟩⟩

/-- A mixed pair can be discarded only if its own evidence pays for some
matched route, possibly through a third intermediate. No new sources. -/
def Repairable (r : Table G X Y) (s : Table G Y Z) :=
  ∀ x z i j a b, r x i a → s j z b →
    ∃ y u v, r x y u ∧ s y z v ∧ Sub (merge u v) (merge a b)

theorem early_iff (fin : Small G) (r : Table G X Y) (s : Table G Y Z) :
    detached r s = compose r s ↔ Repairable r s := by
  constructor
  · intro eq x z i j a b left right
    have h : readAt (merge a b) (detached r s) x z :=
      (detached_read fin _ r s x z).mpr
        ⟨⟨i,a,left,fun _ k => .inl k⟩,j,b,right,fun _ k => .inr k⟩
    rw [eq,compose,read_reduce fin] at h
    obtain ⟨_,⟨y,u,v,l,k,rfl⟩,sub⟩ := h
    exact ⟨y,u,v,l,k,sub⟩
  · intro repair
    apply (table_iff fin (detachedRoutes r s) (routes r s)).mpr
    intro e
    funext x z; apply propext
    constructor
    · rintro ⟨_,⟨i,j,a,b,left,right,rfl⟩,sub⟩
      obtain ⟨y,u,v,l,k,h⟩ := repair x z i j a b left right
      exact ⟨_,⟨y,u,v,l,k,rfl⟩,h.trans sub⟩
    · rintro ⟨_,⟨i,a,b,left,right,rfl⟩,sub⟩
      exact ⟨_,⟨i,i,a,b,left,right,rfl⟩,sub⟩

/-- A failed test gives a concrete withdrawal: keep exactly the offending
union. The detached reader says yes; no shared reference works. -/
theorem failure_witness (fin : Small G) (r : Table G X Y) (s : Table G Y Z)
    (bad : detached r s ≠ compose r s) :
    ∃ x z i j a b, r x i a ∧ s j z b ∧
      readAt (merge a b) (detached r s) x z ∧ ¬ readAt (merge a b) (compose r s) x z := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply (early_iff fin r s).mpr
  intro x z i j a b left right
  have yes : readAt (merge a b) (detached r s) x z :=
    (detached_read fin _ r s x z).mpr
      ⟨⟨i,a,left,fun _ k => .inl k⟩,j,b,right,fun _ k => .inr k⟩
  have ok : readAt (merge a b) (compose r s) x z :=
    Classical.byContradiction fun n => no ⟨x,z,i,j,a,b,left,right,yes,n⟩
  rw [compose,read_reduce fin] at ok
  obtain ⟨_,⟨y,u,v,l,k,rfl⟩,sub⟩ := ok
  exact ⟨y,u,v,l,k,sub⟩

/-- Even a two-value shared reference cannot be detached before joining. -/
theorem premature :
    ∃ r : Link Unit Bool, ∃ s : Link Bool Unit,
      (∃ i, r () i) ∧ (∃ j, s j ()) ∧ ¬chain r s () () := by
  refine ⟨fun _ i => i = false, fun j _ => j = true, ⟨false,rfl⟩,⟨true,rfl⟩,?_⟩
  rintro ⟨_,rfl,h⟩
  cases h

/-- All future terminal tests discriminate exactly the reduced table.
A test may name a particular endpoint pair. -/
def passes (e : Bundle G) (r : Table G X Y) (t : Link X Y) :=
  ∃ x y, readAt e r x y ∧ t x y

theorem future (fin : Small G) (r s : Table G X Y) :
    reduce r = reduce s ↔ ∀ e t, (passes e r t ↔ passes e s t) := by
  rw [table_iff fin]
  constructor
  · intro h e t; unfold passes; rw [h]
  · intro all e
    funext x y
    have probe (a : Table G X Y) :
        passes e a (fun i j => i = x ∧ j = y) ↔ readAt e a x y := by
      exact ⟨fun ⟨_,_,h,rfl,rfl⟩ => h,fun h => ⟨x,y,h,rfl,rfl⟩⟩
    exact propext ((probe r).symm.trans ((all _ _).trans (probe s)))

/- Dual reading: an entry is now evidence AGAINST a possible pairing.
   To exclude a route every possible intermediate must fail on some side. -/
def complement (r : Link X Y) : Link X Y := fun x y => ¬r x y

def refute (r : Table G X Y) (s : Table G Y Z) : Table G X Z :=
  reduce fun x z e => ∀ y, readAt e r x y ∨ readAt e s y z

theorem refute_replay (fin : Small G) (e : Bundle G) (r : Table G X Y) (s : Table G Y Z) :
    complement (readAt e (refute r s)) =
    chain (complement (readAt e r)) (complement (readAt e s)) := by
  funext x z; apply propext
  let p := fun f => ∀ y, readAt f r x y ∨ readAt f s y z
  have pos : Positive p := fun _ _ h ok y =>
    (ok y).imp (up_positive _ _ _ h) (up_positive _ _ _ h)
  change ¬ Up (Min p) e ↔ _
  rw [recover fin pos]
  constructor
  · intro h
    obtain ⟨y,bad⟩ := Classical.not_forall.mp h
    exact ⟨y,fun l => bad (.inl l),fun k => bad (.inr k)⟩
  · rintro ⟨y,l,k⟩ all
    exact (all y).elim l k

theorem refute_assoc (fin : Small G) (r : Table G X Y) (s : Table G Y Z)
    (t : Table G Z W) :
    refute (refute r s) t = refute r (refute s t) := by
  have cancel (a b : Link X W) (eq : complement a = complement b) : a = b := by
    funext x w
    have h : (¬ a x w) ↔ (¬ b x w) := Iff.of_eq (congrFun (congrFun eq x) w)
    exact propext ⟨fun u => Classical.byContradiction fun n => h.mpr n u,
      fun u => Classical.byContradiction fun n => h.mp n u⟩
  refine ext fin ?_ ?_ ?_
  · exact reduced _
  · exact reduced _
  intro e; apply cancel
  simp only [refute_replay fin, chain_assoc]

/- One reference shared by any number of switches. A source may own many arms.
   The question is whether the surviving constraints EXCLUDE every identity. -/
variable {I : Type}

def openStar (x : I → Y) (owner : I → G) (e : Bundle G) :=
  ∃ h : Y, ∀ i, e (owner i) → h ≠ x i

def covers (x : I → Y) (owner : I → G) (e : Bundle G) :=
  ∀ h, ∃ i, e (owner i) ∧ x i = h

theorem star_blocked (x : I → Y) (owner : I → G) (e : Bundle G) :
    ¬ openStar x owner e ↔ covers x owner e := by
  constructor
  · intro closed h
    exact Classical.byContradiction fun no =>
      closed ⟨h,fun i a b => no ⟨i,a,b.symm⟩⟩
  · rintro all ⟨h,ok⟩
    obtain ⟨i,hi,eq⟩ := all h
    exact ok i hi eq.symm

theorem star_ancestors (fin : Small G) (x : I → Y) (owner : I → G) (e : Bundle G) :
    ¬ openStar x owner e ↔
      ∃ s, covers x owner s ∧ Sub s e ∧ ∀ t, covers x owner t → Sub t s → Sub s t := by
  rw [star_blocked]
  have pos : Positive (covers x owner) := by
    intro _ _ sub ok h
    obtain ⟨i,hv,eq⟩ := ok h
    exact ⟨i,sub _ hv,eq⟩
  rw [← congrFun (recover fin pos) e]
  exact ⟨fun ⟨s,⟨ok,min⟩,sub⟩ => ⟨s,ok,sub,min⟩,
    fun ⟨s,ok,sub,min⟩ => ⟨s,⟨ok,min⟩,sub⟩⟩

theorem distinct_owners (e : Bundle G) :
    ¬ openStar (fun i : G => i) (fun i => i) e ↔ ∀ i, e i := by
  rw [star_blocked]
  exact ⟨fun h i => by obtain ⟨_,ok,rfl⟩ := h i; exact ok,
    fun h i => ⟨i,h i,rfl⟩⟩

theorem one_owner (g : G) (e : Bundle G) (sample : Y) :
    ¬ openStar (fun i : Y => i) (fun _ => g) e ↔ e g := by
  rw [star_blocked]
  exact ⟨fun h => by obtain ⟨_,ok,_⟩ := h sample; exact ok,
    fun h i => ⟨i,h,rfl⟩⟩

end Quipu.ReferenceComposition
