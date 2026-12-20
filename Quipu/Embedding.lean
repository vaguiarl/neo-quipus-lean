import Quipu.Uniform

/-!
A size-sensitive reduction from spanning subgraph isomorphism.
Each graph vertex gets a three-point block, a marker above its complement,
and a neighborhood above 3/2/1 points of its own/adjacent/other blocks.
The extensional encoding is single exponential, NOT polynomial, in n.
-/
namespace Quipu.Embedding
open Quipu.Peeling Quipu.Uniform Function

variable {n m : Nat}

private theorem mapped {f : Fin n → Fin m} (inj : Injective f) :
    ((List.finRange n).map f).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h e => h (inj e))

private theorem fit {f : Fin n → Fin m} (inj : Injective f) : n ≤ m := by
  have h := (mapped inj).length_le_of_subset
    (l₂ := List.finRange m) (by intro i _; simp)
  simpa using h

theorem onto {f : Fin n → Fin n} (inj : Injective f) : Surjective f := by
  intro i
  apply Classical.byContradiction
  intro miss
  have nodup : (i :: (List.finRange n).map f).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨j,_,hj⟩ := List.mem_map.mp h
      exact miss ⟨j,hj⟩, mapped inj⟩
  have h := nodup.length_le_of_subset (l₂ := List.finRange n) (by intro j _; simp)
  simp at h
  omega

inductive Point (n : Nat) where
  | pin (i : Fin n) (c : Fin 3)
  | marker (i : Fin n)
  | row (i : Fin n)
open Point

abbrev Graph (n : Nat) := Fin n → Fin n → Prop
variable {G H : Graph n}

def Embeds (G H : Graph n) :=
  ∃ σ : Fin n → Fin n, Injective σ ∧ ∀ i j, G i j → H (σ i) (σ j)

def Near (G : Graph n) (i j : Fin n) (c : Fin 3) :=
  j = i ∨ c = 0 ∨ (c = 1 ∧ G i j)

def Le (G : Graph n) : Point n → Point n → Prop
  | pin i c, pin j d => i = j ∧ c = d
  | pin i _, marker j => i ≠ j
  | pin i c, row j => Near G j i c
  | marker i, marker j | row i, row j => i = j
  | _, _ => False

def Placement (G H : Graph n) :=
  ∃ g : Point n → Point n, (∀ x y, Le G x y → Le H (g x) (g y)) ∧
    ∀ y, ∃ x, Le H (g x) y

private theorem place (e : Embeds G H) : Placement G H := by
  obtain ⟨σ,inj,hom⟩ := e
  let g : Point n → Point n
    | pin i c => pin (σ i) c
    | marker i => marker (σ i)
    | row i => row (σ i)
  refine ⟨g,?_,?_⟩
  · intro x y
    cases x <;> cases y <;> simp only [g,Le,Near] <;> try exact False.elim
    · exact fun h => ⟨congrArg σ h.1,h.2⟩
    · exact fun h e => h (inj e)
    · exact fun h => h.imp (congrArg σ) (fun r => r.imp_right
        fun p => ⟨p.1,hom _ _ p.2⟩)
    · exact congrArg σ
    · exact congrArg σ
  · intro y
    cases y with
    | pin i c =>
      obtain ⟨j,rfl⟩ := onto inj i
      exact ⟨pin j c,⟨rfl,rfl⟩⟩
    | marker i =>
      obtain ⟨j,rfl⟩ := onto inj i
      exact ⟨marker j,rfl⟩
    | row i =>
      obtain ⟨j,rfl⟩ := onto inj i
      exact ⟨row j,rfl⟩

variable {g : Point n → Point n}

private theorem preimages (hit : ∀ y, ∃ x, Le H (g x) y)
    (mono : ∀ x y, Le G x y → Le H (g x) (g y)) (hn : 5 ≤ n) :
    ∃ f : Fin n → Fin 3 → Fin n × Fin 3,
      ∀ i c, g (pin (f i c).1 (f i c).2) = pin i c := by
  classical
  have witness (i : Fin n) (c : Fin 3) :
      ∃ p : Fin n × Fin 3, g (pin p.1 p.2) = pin i c := by
    obtain ⟨x,hx⟩ := hit (pin i c)
    have below : ∃ p : Fin n × Fin 3, Le G (pin p.1 p.2) x := by
      cases x with
      | pin j d => exact ⟨(j,d),⟨rfl,rfl⟩⟩
      | row j => exact ⟨(j,0),Or.inl rfl⟩
      | marker j =>
        let l : Fin n := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
        refine ⟨(l,0),show l ≠ j from ?_⟩
        intro e
        have he := congrArg Fin.val e
        unfold l at he
        split at he <;> simp at he <;> omega
    obtain ⟨p,hp⟩ := below
    refine ⟨p,?_⟩
    have h := mono _ _ hp
    cases e : g x <;> rw [e] at hx h <;> simp only [Le] at hx
    · cases e' : g (pin p.1 p.2) <;> rw [e'] at h <;> simp only [Le] at h
      rw [h.1,h.2,hx.1,hx.2]
  exact ⟨fun i c => Classical.choose (witness i c),
    fun i c => Classical.choose_spec (witness i c)⟩

variable {f : Fin n → Fin 3 → Fin n × Fin 3}

/-- A neighborhood omits a pin in every other block. It cannot contain
the image of a marker, which can miss pins only from one triple. -/
private theorem not_row (hn : 5 ≤ n)
    (back : ∀ i c, g (pin (f i c).1 (f i c).2) = pin i c)
    (i a : Fin n) (h : ∀ j c, (f j c).1 ≠ i → Near H a j c) : False := by
  have same (j) (ne : j ≠ a) : (f j 2).1 = i := by
    apply Classical.byContradiction
    intro bad
    have z := h j 2 bad
    simp [Near,ne] at z
  let code (j : Fin n) : Fin 4 :=
    if j = a then 3 else ⟨(f j 2).2.val,by omega⟩
  have inj : Injective code := by
    intro j k e
    by_cases hj : j = a
    · by_cases hk : k = a
      · exact hj.trans hk.symm
      · have he := congrArg Fin.val e
        simp [code,hj,hk] at he
        omega
    by_cases hk : k = a
    · have he := congrArg Fin.val e
      simp [code,hj,hk] at he
      omega
    simp only [code,if_neg hj,if_neg hk] at e
    have col : (f j 2).2 = (f k 2).2 := Fin.ext (congrArg (@Fin.val 4) e)
    have x := back j 2
    have y := back k 2
    rw [same j hj,col] at x
    rw [same k hk] at y
    exact (Point.pin.inj (x.symm.trans y)).1
  have := fit inj
  omega

private theorem marker_map (hn : 5 ≤ n)
    (mono : ∀ x y, Le G x y → Le H (g x) (g y))
    (back : ∀ i c, g (pin (f i c).1 (f i c).2) = pin i c) (i : Fin n) :
    ∃ j, ∀ c, (f j c).1 = i := by
  have h (j c) (ne : (f j c).1 ≠ i) : Le H (pin j c) (g (marker i)) := by
    rw [← back j c]
    exact mono _ _ ne
  cases e : g (marker i) with
  | marker j =>
    refine ⟨j, fun c => Classical.byContradiction fun bad => ?_⟩
    have hn' := h j c bad
    rw [e] at hn'
    exact hn' rfl
  | row a =>
    exact (not_row (H := H) hn back i a fun j c ne => by
      have hh := h j c ne
      rw [e] at hh
      exact hh).elim
  | pin a d =>
    apply False.elim
    apply not_row (H := H) hn back i a
    intro j c ne
    have hh := h j c ne
    rw [e] at hh
    exact Or.inl hh.1

private theorem row_map {σ : Fin n → Fin n} (sur : Surjective σ)
    (mono : ∀ x y, Le G x y → Le H (g x) (g y))
    (d : Fin n → Fin 3 → Fin 3) (dinj : ∀ i, Injective (d i))
    (gpin : ∀ i c, g (pin i c) = pin (σ i) (d i c)) (i : Fin n) :
    g (row i) = row (σ i) := by
  have below (j c) (h : Near G i j c) : Le H (pin (σ j) (d j c)) (g (row i)) := by
    rw [← gpin]
    exact mono _ _ h
  cases e : g (row i) with
  | marker a =>
    obtain ⟨j,rfl⟩ := sur a
    have h := below j 0 (.inr (.inl rfl))
    rw [e] at h
    exact (h rfl).elim
  | pin a c =>
    have h := below i 0 (.inl rfl)
    have h' := below i 1 (.inl rfl)
    rw [e] at h h'
    have bad := dinj i (h.2.trans h'.2.symm)
    contradiction
  | row a =>
    obtain ⟨c,hc⟩ := onto (dinj i) 2
    have h := below i c (.inl rfl)
    rw [e,hc] at h
    have he : σ i = a := by simpa [Le,Near] using h
    rw [he]

theorem placement_iff (hn : 5 ≤ n) (simple : ∀ i, ¬ G i i) :
    Placement G H ↔ Embeds G H := by
  classical
  refine ⟨?_,place⟩
  rintro ⟨g,mono,hit⟩
  obtain ⟨f,back⟩ := preimages hit mono hn
  have block := marker_map hn mono back
  let σ := fun i => Classical.choose (block i)
  have fst : ∀ i c, (f (σ i) c).1 = i := fun i => Classical.choose_spec (block i)
  have inj : Injective σ := by
    intro i j e
    have h := fst i 0
    rw [e,fst] at h
    exact h.symm
  let r := fun i c => (f (σ i) c).2
  have pre (i c) : g (pin i (r i c)) = pin (σ i) c := by
    have h := back (σ i) c
    rw [fst] at h
    exact h
  have rinj (i) : Injective (r i) := by
    intro a b e
    have h := pre i a
    rw [e,pre] at h
    exact (Point.pin.inj h).2.symm
  let d := fun i c => Classical.choose (onto (rinj i) c)
  have inv (i c) : r i (d i c) = c := Classical.choose_spec (onto (rinj i) c)
  have dinj (i) : Injective (d i) := by
    intro a b e
    have h := inv i a
    rw [e,inv] at h
    exact h.symm
  have gpin (i c) : g (pin i c) = pin (σ i) (d i c) := by
    have h := pre i (d i c)
    rw [inv] at h
    exact h
  refine ⟨σ,inj,?_⟩
  intro i j ij
  have diff : σ j ≠ σ i := fun h => simple i ((inj h) ▸ ij)
  have test (c) (h : Near G i j c) : d j c = 0 ∨ (d j c = 1 ∧ H (σ i) (σ j)) := by
    have a := mono (pin j c) (row i) h
    rw [gpin,row_map (onto inj) mono d dinj gpin] at a
    exact Or.resolve_left a diff
  rcases test 0 (.inr (.inl rfl)) with a | a
  · rcases test 1 (.inr (.inr ⟨rfl,ij⟩)) with b | b
    · have bad := dinj j (a.trans b.symm)
      contradiction
    · exact b.2
  · exact a.2

/- The index of a position is five times the vertex number plus its role. -/
def index : Point n → Fin (5 * n)
  | pin i c => ⟨5 * i.val + c.val,by omega⟩
  | marker i => ⟨5 * i.val + 3,by omega⟩
  | row i => ⟨5 * i.val + 4,by omega⟩

def read (x : Fin (5 * n)) : Point n :=
  let i : Fin n := ⟨x.val / 5,by omega⟩
  if h : x.val % 5 < 3 then pin i ⟨x.val % 5,h⟩
  else if x.val % 5 = 3 then marker i else row i

@[simp] theorem read_index (x : Point n) : read (index x) = x := by
  cases x with
  | pin i c =>
    have h : (index (pin i c)).val % 5 < 3 := by simp only [index]; omega
    simp only [read,dif_pos h,Point.pin.injEq,Fin.ext_iff]
    simp only [index]
    omega
  | marker i =>
    have h : (index (marker i)).val % 5 = 3 := by simp only [index]; omega
    simp [read,h,Fin.ext_iff]
    simp only [index]
    omega
  | row i =>
    have h : (index (row i)).val % 5 = 4 := by simp only [index]; omega
    simp [read,h,Fin.ext_iff]
    simp only [index]
    omega

def orderOf (G : Graph n) : OrderOn (5 * n) := fun x y => Le G (read x) (read y)

private theorem props (hn : 5 ≤ n) (G : Graph n) : Target (orderOf G) where
  refl i := by unfold orderOf; cases read i <;> simp [Le]
  trans i j l := by
    unfold orderOf
    cases read i <;> cases read j <;> cases read l <;> simp [Le] <;>
      intros <;> subst_vars <;> first | assumption | simp
  noLeast i := by
    intro h
    let a : Fin n := ⟨0,by omega⟩
    have h0 := h (index (pin a 0))
    have h1 := h (index (pin a 1))
    simp only [orderOf, read_index] at h0 h1
    cases e : read i <;> rw [e] at h0 h1 <;> simp only [Le] at h0 h1
    have bad := h0.2.symm.trans h1.2
    contradiction

theorem cover_iff : Covers (orderOf G) (orderOf H) ↔ Placement G H := by
  constructor
  · rintro ⟨g,mono,hit⟩
    refine ⟨fun x => read (g (index x)),?_,?_⟩
    · intro x y xy
      exact mono _ _ (by simpa only [orderOf, read_index] using xy :
        orderOf G (index x) (index y))
    · intro y
      obtain ⟨x,hx⟩ := hit (index y)
      have ei : index (read x) = x := by
        unfold read
        split
        · apply Fin.ext
          simp only [index]
          omega
        · split <;> apply Fin.ext <;> simp only [index] <;> omega
      refine ⟨read x,?_⟩
      simp only [ei]
      simpa only [orderOf,read_index] using hx
  · rintro ⟨g,mono,hit⟩
    refine ⟨fun x => index (g (read x)),?_,?_⟩
    · intro x y xy
      simpa only [orderOf,read_index] using mono _ _ xy
    · intro y
      obtain ⟨x,hx⟩ := hit (read y)
      exact ⟨index x,by simpa only [orderOf,read_index] using hx⟩

/-- A two-rule Boolean instance with 5n coordinates. The implication-only
table and the target differ by exactly the all-ones row. -/
theorem upp_iff_subgraph (hn : 5 ≤ n) (simple : ∀ i, ¬ G i i) :
    UPP (Basis (orderOf G) (orderOf H)) (Proper (orderOf H)) ↔ Embeds G H := by
  rw [upp_iff_cover ⟨0,by omega⟩ (props hn H), cover_iff, placement_iff hn simple]

end Quipu.Embedding
