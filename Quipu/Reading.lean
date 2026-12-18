import Std

/-! Typed readings. A predicate is interpreted on a common dictionary.
     An absent variable imposes no restriction on the valuation. -/
namespace Quipu.Reading
variable {X : Type} {D : X → Type}

abbrev Values (D : X → Type) := (x : X) → D x
abbrev Record (D : X → Type) := Values D → Prop

def agree (B : X → Prop) (u v : Values D) := ∀ x, B x → u x = v x
def join (q r : Record D) : Record D := fun v => q v ∧ r v
def keep (B : X → Prop) (q : Record D) : Record D :=
  fun v => ∃ w, q w ∧ agree B w v
def uses (B : X → Prop) (q : Record D) :=
  ∀ u v : Values D, agree B u v → q u → q v

theorem join_assoc (q r s : Record D) : join (join q r) s = join q (join r s) := by
  funext v
  exact propext and_assoc

theorem join_symm (q r : Record D) : join q r = join r q := by
  funext v
  exact propext and_comm

theorem join_twice (q : Record D) : join q q = q := by
  funext v
  exact propext ⟨And.left,fun h => ⟨h,h⟩⟩

theorem nested {A B : X → Prop} (sub : ∀ x, A x → B x) (q : Record D) :
    keep A (keep B q) = keep A q := by
  funext v
  apply propext
  constructor
  · rintro ⟨w,⟨u,ok,hu⟩,hw⟩
    exact ⟨u,ok,fun x hx => (hu x (sub x hx)).trans (hw x hx)⟩
  · rintro ⟨w,ok,hw⟩
    exact ⟨w,⟨w,ok,fun _ _ => rfl⟩,hw⟩

/-- Passing only the visible table is exact when the next reader uses only it. -/
theorem push {B : X → Prop} {q r : Record D} (locality : uses B r) :
    keep B (join q r) = join (keep B q) r := by
  funext v
  apply propext
  constructor
  · rintro ⟨w,⟨hw,hr⟩,e⟩
    exact ⟨⟨w,hw,e⟩,locality w v e hr⟩
  · rintro ⟨⟨w,hw,e⟩,hr⟩
    exact ⟨w,⟨hw,locality v w (fun x hx => (e x hx).symm) hr⟩,e⟩

theorem observer_iff (B : X → Prop) (q r : Record D) :
    keep B q = keep B r ↔
    ∀ test : Record D, uses B test →
        ((∃ v, join q test v) ↔ (∃ v, join r test v)) := by
  constructor
  · intro same test h
    have move {p t : Record D} (eq : keep B p = keep B t) :
        (∃ v, join p test v) → ∃ v, join t test v := by
      rintro ⟨v,hv,ht⟩
      have e : keep B p v := ⟨v,hv,fun _ _ => rfl⟩
      rw [eq] at e
      obtain ⟨w,hw,agree'⟩ := e
      exact ⟨w,hw,h v w (fun x hx => (agree' x hx).symm) ht⟩
    exact ⟨move same,move same.symm⟩
  · intro all
    funext v
    apply propext
    exact all (fun u => agree B u v) (fun _ _ e a x hx => (e x hx).symm.trans (a x hx))

end Quipu.Reading
