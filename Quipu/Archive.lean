import Std

/-! Exact budget for evidence carried by named, removable sources. -/
namespace Quipu.Archive

variable {G U : Type}

/-- A fact has some surviving original witness. -/
def Reads (orig lost : List G) := ∃ g ∈ orig, g ∉ lost

def Faithful (f : Nat) (orig kept : List G) :=
  ∀ lost : List G, lost.length ≤ f → (Reads orig lost ↔ Reads kept lost)

def demand (f : Nat) (orig : List G) := min orig.length (f+1)

theorem threshold {orig kept : List G} (f : Nat)
    (distinct : orig.Nodup) (legal : kept.Sublist orig) :
    Faithful f orig kept ↔ demand f orig ≤ kept.length := by
  unfold demand
  constructor
  · intro ok
    by_cases small : kept.length ≤ f
    · have every : orig ⊆ kept := by
        intro g h
        apply Classical.byContradiction
        intro gone
        obtain ⟨_,hk,hn⟩ := (ok kept small).mp ⟨g,h,gone⟩
        exact hn hk
      exact Nat.le_trans (Nat.min_le_left _ _) (distinct.length_le_of_subset every)
    · omega
  · intro bound lost cap
    constructor
    · intro seen
      by_cases full : orig.length ≤ kept.length
      · rwa [legal.eq_of_length_le full]
      · apply Classical.byContradiction
        intro absent
        have erased : kept ⊆ lost := by
          intro g hk
          exact Classical.byContradiction (fun hn => absent ⟨g,hk,hn⟩)
        have := (distinct.sublist legal).length_le_of_subset erased
        omega
    · exact fun ⟨g,hk,hl⟩ => ⟨g,legal.subset hk,hl⟩

variable [DecidableEq G]

def available (s orig : List G) := orig.filter (fun g => decide (g ∈ s))

def total (us : List U) (cost : U → Nat) := (us.map cost).sum

private theorem total_le {us : List U} {p q : U → Nat}
    (h : ∀ u ∈ us, p u ≤ q u) : total us p ≤ total us q := by
  induction us with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    have first := h u (by simp)
    have rest := ih (fun v hv => h v (by simp [hv]))
    exact Nat.add_le_add first rest

/-- A paid source opens the corresponding row. Kept entries cost one each.
The equivalence is a feasibility statement for every budget, not an optimizer oracle. -/
theorem budget_iff (us : List U) (all : List G) (orig : U → List G)
    (distinct : ∀ u ∈ us, (orig u).Nodup)
    (f b : Nat) :
    (∃ (s : List G) (kept : U → List G), s.Sublist all ∧
       (∀ u ∈ us, (kept u).Sublist (available s (orig u)) ∧
         Faithful f (orig u) (kept u)) ∧
       s.length + total us (fun u => (kept u).length) ≤ b) ↔
    (∃ s : List G, s.Sublist all ∧
       (∀ u ∈ us, demand f (orig u) ≤ (available s (orig u)).length) ∧
       s.length + total us (fun u => demand f (orig u)) ≤ b) := by
  constructor
  · rintro ⟨s,t,legal,ok,cost⟩
    have bound : ∀ u ∈ us, demand f (orig u) ≤ (t u).length := by
      intro u hu
      obtain ⟨sub,faith⟩ := ok u hu
      exact (threshold f (distinct u hu) (sub.trans List.filter_sublist)).mp faith
    exact ⟨s,legal,fun u hu => Nat.le_trans (bound u hu) (ok u hu).1.length_le,
      Nat.le_trans (Nat.add_le_add_left (total_le bound) _) cost⟩
  · rintro ⟨s,legal,ok,cost⟩
    let t := fun u => (available s (orig u)).take (demand f (orig u))
    have size : ∀ u ∈ us, (t u).length = demand f (orig u) := by
      intro u hu
      exact List.length_take.trans (Nat.min_eq_left (ok u hu))
    refine ⟨s,t,legal,?_,Nat.le_trans (Nat.add_le_add_left
      (total_le (fun u hu => Nat.le_of_eq (size u hu))) _) cost⟩
    intro u hu
    have sub : (t u).Sublist (available s (orig u)) := List.take_sublist _ _
    exact ⟨sub,(threshold f (distinct u hu) (sub.trans List.filter_sublist)).mpr
      (Nat.le_of_eq (size u hu).symm)⟩

end Quipu.Archive
