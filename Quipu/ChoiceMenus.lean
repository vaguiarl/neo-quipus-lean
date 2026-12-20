import Quipu.RevealedChoice

/-!
After recording choices the eligible menu may change. Even if we can
ask about excluded alternatives, precisely the pivotal pairs are required.
-/
namespace Quipu.RevealedChoice
open Quipu.Ancestors

variable {X T : Type} {h : History X T} {r s : Order X}
  {a b : X} {F : Bundle X}

def Best (r : Order X) (F : Bundle X) (a : X) :=
  F a ∧ ∀ x, F x → x ≠ a → r.beats a x

/-- The two rankings may disagree on many other comparisons.
Each remaining menu item must be below the runner-up in at least one. -/
def Live (h : History X T) (F : Bundle X) (a b : X) :=
  F a ∧ F b ∧ ∃ r s, Fits h r ∧ Fits h s ∧ r.beats a b ∧ s.beats b a ∧
    ∀ x, F x → x ≠ a → x ≠ b → r.beats b x ∨ s.beats a x

def Decides (h : History X T) (F : Bundle X) (ask : X → X → Prop) :=
  ∀ r s, Fits h r → Fits h s →
    (∀ i j, ask i j → (r.beats i j ↔ s.beats i j)) →
    ∀ a b, Best r F a → Best s F b → a = b

private def floorSet (r s : Order X) (a b : X) : Bundle X :=
  fun x => r.beats b x ∨ s.beats a x

private def middle (r s : Order X) (a b : X) : Bundle X :=
  fun x => floorSet r s a b x ∨ x = a ∨ x = b

/-- The only use of p is to order a,b. Everyone outside the middle
block stays in r order; the common floor is spliced once, identically. -/
private def arrange (r s : Order X) (a b : X) (p : Order X) :=
  splice (splice (splice s r (s.beats a)) p (floorSet r s a b)) r (middle r s a b)

private theorem arranged (fr : Fits h r) (fs : Fits h s)
    (a b : X) (p : Order X) : Fits h (arrange r s a b p) := by
  let L := floorSet r s a b
  let M := middle r s a b
  let u := splice s r (s.beats a)
  have fu : Fits h u := splice_fits fs fr _ (fun _ _ => s.trans)
  have down (x y) (hx : L x) (xy : u.beats x y) : L y := by
    rcases xy with ⟨_,ay,_⟩ | ⟨ax,ay | ⟨_,ry⟩⟩
    · exact .inr ay
    · exact .inr ay
    · exact .inl (r.trans (Or.resolve_right hx ax) ry)
  intro t
  let x := h.pick t
  by_cases mx : M x
  · by_cases lx : L x
    · apply up_positive _ _ _ _ (fu t)
      intro y xy
      have ly := down x y lx xy
      exact .inl ⟨mx,.inl ly,.inl ⟨lx,ly,xy⟩⟩
    have above (y) (ly : L y) : (arrange r s a b p).beats x y :=
      .inl ⟨mx,.inl ly,.inr ⟨lx,.inl ly⟩⟩
    rcases Or.resolve_left mx lx with xa | xb
    · apply up_positive _ _ _ _ (fs t)
      intro y xy
      exact above y (.inr (xa ▸ (show s.beats x y from xy)))
    · apply up_positive _ _ _ _ (fr t)
      intro y xy
      exact above y (.inl (xb ▸ (show r.beats x y from xy)))
  · apply up_positive _ _ _ _ (fr t)
    intro y xy
    by_cases my : M y
    · exact .inr ⟨mx,.inl my⟩
    · exact .inr ⟨mx,.inr ⟨my,xy⟩⟩

theorem isolated_swap (e : Live h F a b) :
    ∃ u v, Fits h u ∧ Fits h v ∧ Best u F a ∧ Best v F b ∧ a ≠ b ∧
      ∀ i j, ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) →
        (u.beats i j ↔ v.beats i j) := by
  obtain ⟨fa,fb,r,s,fr,fs,ab,ba,other⟩ := e
  have ne : a ≠ b := by rintro rfl; exact r.irr _ ab
  have la : ¬ floorSet r s a b a := fun p => p.elim (asymm ab) (s.irr _)
  have lb : ¬ floorSet r s a b b := fun p => p.elim (r.irr _) (asymm ba)
  have ma : middle r s a b a := .inr (.inl rfl)
  have mb : middle r s a b b := .inr (.inr rfl)
  refine ⟨_,_,arranged fr fs a b r,arranged fr fs a b s,⟨fa,?_⟩,⟨fb,?_⟩,ne,?_⟩
  · intro x fx xa
    by_cases xb : x = b
    · subst x
      exact .inl ⟨ma,mb,.inr ⟨la,.inr ⟨lb,ab⟩⟩⟩
    have lx := other _ fx xa xb
    exact .inl ⟨ma,.inl lx,.inr ⟨la,.inl lx⟩⟩
  · intro x fx xb
    by_cases xa : x = a
    · subst x
      exact .inl ⟨mb,ma,.inr ⟨lb,.inr ⟨la,ba⟩⟩⟩
    have lx := other _ fx xa xb
    exact .inl ⟨mb,.inl lx,.inr ⟨lb,.inl lx⟩⟩
  · intro i j outside
    by_cases ij : i = j
    · subst j
      simp [Order.irr]
    have out : ¬ middle r s a b i ∨ ¬ middle r s a b j ∨
        floorSet r s a b i ∨ floorSet r s a b j := by
      unfold middle
      grind
    rcases out with e | e | e | e <;> simp [arrange,splice,e]

theorem menu_disagreement (fin : Small X) (fr : Fits h r) (fs : Fits h s)
    (ra : Best r F a) (sb : Best s F b) (ne : a ≠ b) :
    ∃ z, Live h F z b ∧ r.beats z b ∧ s.beats b z := by
  obtain ⟨z,⟨fz,zb⟩,best⟩ := maximum fin s (fun x => F x ∧ r.beats x b)
    ⟨a,ra.1,ra.2 _ sb.1 ne.symm⟩
  have zn : z ≠ b := by rintro rfl; exact r.irr _ zb
  have bz := sb.2 _ fz zn
  refine ⟨z,⟨fz,sb.1,r,s,fr,fs,zb,bz,?_⟩,zb,bz⟩
  intro x fx xz xb
  exact (r.total xb.symm).imp_right fun h => best x ⟨fx,h⟩ xz

theorem exact_menu (fin : Small X) (ask : X → X → Prop) :
    Decides h F ask ↔ ∀ a b, Live h F a b → ask a b ∨ ask b a := by
  constructor
  · intro ok a b live
    obtain ⟨u,v,fu,fv,au,bv,ne,only⟩ := isolated_swap live
    apply Classical.byContradiction
    intro miss
    apply ne
    refine ok u v fu fv ?_ a b au bv
    intro i j q
    apply only
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact miss (.inl q)
    · exact miss (.inr q)
  · intro cover r s fr fs agree a b ra sb
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,e,zb,bz⟩ := menu_disagreement fin fr fs ra sb ne
    rcases cover z b e with q | q
    · exact asymm bz ((agree _ _ q).mp zb)
    · exact asymm zb ((agree _ _ q).mpr bz)

theorem menu_family (fin : Small X) (menus : Family X) (ask : X → X → Prop) :
    (∀ F, menus F → Decides h F ask) ↔
      ∀ a b, (∃ F, menus F ∧ Live h F a b) → ask a b ∨ ask b a := by
  constructor
  · rintro ok a b ⟨F,f,e⟩
    exact (exact_menu fin ask).mp (ok F f) a b e
  · intro hit F f
    exact (exact_menu fin ask).mpr fun a b e => hit _ _ ⟨F,f,e⟩

end Quipu.RevealedChoice
