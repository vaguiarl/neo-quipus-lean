import Std

/-! Canonical ancestors of a positive claim. Source labels need not have a
decidable equality or an order. A list covering the dictionary proves finiteness. -/
namespace Quipu.Ancestors

abbrev Bundle (G : Type) := G → Prop
abbrev Family (G : Type) := Bundle G → Prop
def Small (G : Type) := ∃ gs : List G, ∀ g, g ∈ gs

variable {G : Type}

def Sub (s t : Bundle G) := ∀ g, s g → t g
def merge (s t : Bundle G) : Bundle G := fun g => s g ∨ t g
def Positive (p : Family G) := ∀ s t, Sub s t → p s → p t
def Up (p : Family G) (e : Bundle G) := ∃ s, p s ∧ Sub s e
def Min (p : Family G) (s : Bundle G) :=
  p s ∧ ∀ t, p t → Sub t s → Sub s t

theorem Sub.refl (s : Bundle G) : Sub s s := fun _ h => h
theorem Sub.trans {s t u : Bundle G} (a : Sub s t) (b : Sub t u) : Sub s u :=
  fun g h => b g (a g h)
theorem Sub.eq {s t : Bundle G} (a : Sub s t) (b : Sub t s) : s = t :=
  funext fun g => propext ⟨a g,b g⟩

theorem merge_sub (s t e : Bundle G) :
    Sub (merge s t) e ↔ Sub s e ∧ Sub t e :=
  ⟨fun h => ⟨fun g a => h g (.inl a), fun g b => h g (.inr b)⟩,
   fun h g a => a.elim (h.1 g) (h.2 g)⟩

theorem up_positive (p : Family G) : Positive (Up p) :=
  fun _ _ sub ⟨s,hs,he⟩ => ⟨s,hs,he.trans sub⟩

/-- A family and the archives it can support have the same minimal generators. -/
theorem min_up (p : Family G) : Min (Up p) = Min p := by
  funext s; apply propext
  constructor
  · rintro ⟨⟨u,hu,us⟩,least⟩
    have su := least u ⟨u,hu,.refl u⟩ us
    exact ⟨us.eq su ▸ hu, fun t ht => least t ⟨t,ht,.refl t⟩⟩
  · rintro ⟨hs,least⟩
    refine ⟨⟨s,hs,.refl s⟩, ?_⟩
    rintro t ⟨u,hu,ut⟩ ts
    exact (least u hu (ut.trans ts)).trans ut

private theorem descending (p : Family G) (xs : List G) (all : ∀ g, g ∈ xs)
    (s : Bundle G) (hs : p s) : Up (Min p) s := by
  classical
  let row := fun t : Bundle G => xs.filter (fun g => decide (t g))
  have shorter (u v : Bundle G) (h : Sub u v) (n : ¬ Sub v u) :
      (row u).length < (row v).length := by
    have sub (l : List G) :
        (l.filter fun g => decide (u g)).Sublist (l.filter fun g => decide (v g)) := by
      induction l with
      | nil => exact .slnil
      | cons a l ih =>
        by_cases ha : u a
        · simpa [ha,h a ha] using ih.cons_cons a
        · by_cases hb : v a
          · simpa [ha,hb] using ih.cons a
          · simpa [ha,hb] using ih
    apply Nat.lt_of_not_ge
    intro ge
    have eq : row u = row v := (sub xs).eq_of_length_le ge
    apply n
    intro g hv
    have hg : g ∈ row v := by simp [row,all g,hv]
    rw [← eq] at hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  suffices ∀ m t, (row t).length = m → p t → Up (Min p) t from this _ s rfl hs
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro t size ht
    by_cases least : ∀ u, p u → Sub u t → Sub t u
    · exact ⟨t,⟨ht,least⟩,.refl t⟩
    · obtain ⟨u,bad⟩ := Classical.not_forall.mp least
      have hu := Classical.byContradiction (fun hn => bad (fun h => False.elim (hn h)))
      have sub := Classical.byContradiction (fun hn => bad (fun _ h => False.elim (hn h)))
      have lt := shorter u t sub (fun h => bad (fun _ _ => h))
      exact up_positive _ u t sub (ih _ (size ▸ lt) u rfl hu)

theorem up_min (fin : Small G) (p : Family G) : Up (Min p) = Up p := by
  obtain ⟨xs,all⟩ := fin
  funext e; apply propext
  constructor
  · rintro ⟨s,hs,h⟩; exact ⟨s,hs.1,h⟩
  · rintro ⟨s,hs,h⟩
    exact up_positive _ s e h (descending p xs all s hs)

/-- Ancestor theorem: test a positive assertion by its minimal source bundles. -/
theorem recover (fin : Small G) {p : Family G} (hp : Positive p) :
    Up (Min p) = p := by
  rw [up_min fin]
  funext e; apply propext
  exact ⟨fun ⟨s,h,sub⟩ => hp s e sub h, fun h => ⟨e,h,.refl e⟩⟩

theorem canonical (fin : Small G) (p q : Family G) :
    Min p = Min q ↔ Up p = Up q := by
  constructor
  · intro e; rw [← up_min fin p, e, up_min fin]
  · intro e; rw [← min_up p, e, min_up]

theorem min_twice (p : Family G) : Min (Min p) = Min p := by
  funext s; apply propext
  exact ⟨fun h => h.1, fun h => ⟨h,fun t ht => h.2 t ht.1⟩⟩

end Quipu.Ancestors
