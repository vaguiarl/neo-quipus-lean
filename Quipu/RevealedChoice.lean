import Quipu.Ancestors

/-!
Sharp identification of a favorite after choice from hidden menus.
The record stores alternative bundles of possible attended losers.
The questionnaire consists of ordinary binary comparisons, fixed in advance.
-/
namespace Quipu.RevealedChoice
open Quipu.Ancestors

variable {X T : Type}

structure Order (X : Type) where
  beats : X → X → Prop
  irr : ∀ x, ¬ beats x x
  trans : ∀ {x y z}, beats x y → beats y z → beats x z
  total : ∀ {x y}, x ≠ y → beats x y ∨ beats y x

variable {r s : Order X} {a b : X}

def Top (r : Order X) (a : X) := ∀ x, x ≠ a → r.beats a x

theorem asymm (h : r.beats a b) : ¬ r.beats b a :=
  fun e => r.irr a (r.trans h e)

/-- One cord per chosen option, one knot per episode. At a knot a
possible bundle consists of the other options considered alongside it.
Feasible bundles may vary arbitrarily by episode, but are selected separately. -/
structure History (X T : Type) where
  pick : T → X
  possible : T → Family X

variable {h : History X T}

def Fits (h : History X T) (r : Order X) :=
  ∀ t, Up (h.possible t) (r.beats (h.pick t))

theorem attention_iff :
    Fits h r ↔ ∃ attended : T → Bundle X, ∀ t,
      h.possible t (attended t) ∧ ∀ y, attended t y → r.beats (h.pick t) y := by
  constructor
  · intro f
    exact ⟨fun t => Classical.choose (f t),fun t => Classical.choose_spec (f t)⟩
  · rintro ⟨A,u⟩ t
    exact ⟨A t,u t⟩

theorem keep_minimal (fin : Small X) :
    Fits ⟨h.pick,fun t => Min (h.possible t)⟩ r ↔ Fits h r := by
  simp only [Fits, up_min fin]

/-- A three-option episode with at least two attended options. -/
def rival (y z : X) : Family X :=
  fun A => (A y ∨ A z) ∧ ∀ w, A w → w = y ∨ w = z

theorem triple (x y z : X) :
    Up (rival y z) (r.beats x) ↔ r.beats x y ∨ r.beats x z := by
  constructor
  · rintro ⟨A,⟨h,_⟩,sub⟩
    exact h.imp (sub y) (sub z)
  · rintro (h | h)
    · exact ⟨fun i => i = y,⟨.inl rfl,fun _ e => .inl e⟩,fun _ e => e.symm ▸ h⟩
    · exact ⟨fun i => i = z,⟨.inr rfl,fun _ e => .inr e⟩,fun _ e => e.symm ▸ h⟩

/- Place the low group at the bottom in s order; leave the rest in r order.
For each winner, the new lower contour contains one old lower contour. -/
def splice (s r : Order X) (L : Bundle X) : Order X where
  beats x y :=
    (L x ∧ L y ∧ s.beats x y) ∨ (¬ L x ∧ (L y ∨ (¬ L y ∧ r.beats x y)))
  irr x := by simp [s.irr,r.irr]
  trans := by
    intro x y z xy yz
    rcases xy with ⟨lx,ly,hxy⟩ | ⟨lx,ly | ⟨ly,hxy⟩⟩
    · rcases yz with ⟨_,lz,hyz⟩ | ⟨ny,_⟩
      · exact .inl ⟨lx,lz,s.trans hxy hyz⟩
      · exact (ny ly).elim
    · rcases yz with ⟨_,lz,_⟩ | ⟨ny,_⟩
      · exact .inr ⟨lx,.inl lz⟩
      · exact (ny ly).elim
    · rcases yz with ⟨yy,_⟩ | ⟨_,lz | ⟨lz,hyz⟩⟩
      · exact (ly yy).elim
      · exact .inr ⟨lx,.inl lz⟩
      · exact .inr ⟨lx,.inr ⟨lz,r.trans hxy hyz⟩⟩
  total := by
    intro x y ne
    by_cases lx : L x <;> by_cases ly : L y <;>
      simp only [lx,ly,not_true_eq_false,not_false_eq_true,true_and,
        false_and,false_or,or_false,or_true]
    · exact s.total ne
    · exact r.total ne

theorem splice_fits (fs : Fits h s) (fr : Fits h r) (L : Bundle X)
    (lower : ∀ x y, L x → s.beats x y → L y) : Fits h (splice s r L) := by
  intro t
  by_cases lx : L (h.pick t)
  · exact up_positive _ _ _ (fun y e => .inl ⟨lx,lower _ _ lx e,e⟩) (fs t)
  · apply up_positive _ _ _ _ (fr t)
    intro y e
    by_cases ly : L y
    · exact .inr ⟨lx,.inl ly⟩
    · exact .inr ⟨lx,.inr ⟨ly,e⟩⟩

theorem maximum (fin : Small X) (s : Order X) (P : Bundle X)
    (live : ∃ x, P x) : ∃ z, P z ∧ ∀ x, P x → x ≠ z → s.beats z x := by
  obtain ⟨xs,all⟩ := fin
  have aux (ys : List X) : ∃ z, P z ∧ ∀ x ∈ ys, P x → x ≠ z → s.beats z x := by
    induction ys with
    | nil =>
      obtain ⟨x,hx⟩ := live
      exact ⟨x,hx,by simp⟩
    | cons y ys ih =>
      obtain ⟨z,hz,best⟩ := ih
      by_cases h : P y ∧ s.beats y z
      · refine ⟨y,h.1,?_⟩
        intro x mem px ne
        rcases List.mem_cons.mp mem with he | he
        · exact (ne he).elim
        · by_cases e : x = z
          · exact e.symm ▸ h.2
          · exact s.trans h.2 (best _ he px e)
      · refine ⟨z,hz,?_⟩
        intro x mem px ne
        rcases List.mem_cons.mp mem with rfl | he
        · exact (s.total ne.symm).resolve_right fun e => h ⟨px,e⟩
        · exact best _ he px ne
  obtain ⟨z,pz,best⟩ := aux xs
  exact ⟨z,pz,fun x => best x (all x)⟩

/-- A live edge has a witness with a first and b second, and another
ranking in which b can win. The first two can then be swapped in isolation. -/
def Edge (h : History X T) (a b : X) :=
  (∃ r, Fits h r ∧ Top r a ∧ r.beats a b ∧ ∀ x, x ≠ a → x ≠ b → r.beats b x) ∧
  ∃ s, Fits h s ∧ Top s b

/-- Every disagreement about the favorite reverses some live edge. -/
theorem disagreement (fin : Small X) (fr : Fits h r) (fs : Fits h s)
    (ra : Top r a) (sb : Top s b) (ne : a ≠ b) :
    ∃ z, Edge h z b ∧ r.beats z b ∧ s.beats b z := by
  obtain ⟨z,zb,best⟩ := maximum fin s (fun x => r.beats x b) ⟨a,ra b ne.symm⟩
  have zn : z ≠ b := by rintro rfl; exact r.irr _ zb
  have bz := sb _ zn
  have mid (x) (xz : x ≠ z) (xb : x ≠ b) (high : ¬ s.beats z x) : r.beats b x :=
    (r.total xb.symm).resolve_right fun h => high (best x h xz)
  refine ⟨z,⟨⟨splice s r (s.beats z),splice_fits fs fr _ (fun _ _ => s.trans),?_,
    .inr ⟨s.irr z,.inr ⟨asymm bz,zb⟩⟩,?_⟩,s,fs,sb⟩,zb,bz⟩
  · intro x xz
    refine .inr ⟨s.irr z,?_⟩
    by_cases low : s.beats z x
    · exact .inl low
    · refine .inr ⟨low,?_⟩
      by_cases xb : x = b
      · exact xb.symm ▸ zb
      · exact r.trans zb (mid x xz xb low)
  · intro x xz xb
    by_cases low : s.beats z x
    · exact .inr ⟨asymm bz,.inl low⟩
    · exact .inr ⟨asymm bz,.inr ⟨low,mid x xz xb low⟩⟩

def Identifies (h : History X T) (ask : X → X → Prop) :=
  ∀ r s, Fits h r → Fits h s →
    (∀ i j, ask i j → (r.beats i j ↔ s.beats i j)) →
    ∀ a b, Top r a → Top s b → a = b

theorem exact_questionnaire (fin : Small X) (ask : X → X → Prop) :
    Identifies h ask ↔ ∀ a b, Edge h a b → ask a b ∨ ask b a := by
  classical
  constructor
  · rintro ok a b ⟨⟨r,fr,ra,ab,second⟩,s,fs,sb⟩
    apply Classical.byContradiction
    intro miss
    have ne : a ≠ b := by rintro rfl; exact r.irr _ ab
    let L := fun x => x ≠ a ∧ x ≠ b
    have lower : ∀ x y, L x → r.beats x y → L y := by
      intro x y hx xy
      constructor
      · rintro rfl
        exact asymm (ra _ hx.1) xy
      · rintro rfl
        exact asymm (second x hx.1 hx.2) xy
    have ft := splice_fits fr fs L lower
    apply ne
    refine ok r _ fr ft ?_ a b ra ?_
    · intro i j q
      change r.beats i j ↔ (L i ∧ L j ∧ r.beats i j) ∨
        (¬ L i ∧ (L j ∨ (¬ L j ∧ s.beats i j)))
      by_cases li : L i
      · simp only [li,true_and,not_true_eq_false,false_and,or_false]
        exact ⟨fun e => ⟨lower i j li e,e⟩,And.right⟩
      by_cases lj : L j
      · simp only [li,lj,not_false_eq_true,true_and,true_or,false_and,false_or,
          iff_true]
        by_cases ia : i = a
        · exact ia.symm ▸ ra _ lj.1
        · have ib := Classical.byContradiction fun ib => li ⟨ia,ib⟩
          exact ib.symm ▸ second j lj.1 lj.2
      have ij : i = j := by
        suffices (i = a ∨ i = b) ∧ (j = a ∨ j = b) by
          rcases this with ⟨rfl | rfl,rfl | rfl⟩
          · rfl
          · exact (miss (.inl q)).elim
          · exact (miss (.inr q)).elim
          · rfl
        unfold L at li lj
        grind
      subst j
      simp [r.irr,s.irr]
    · intro x xb
      refine .inr ⟨fun e => e.2 rfl,?_⟩
      by_cases xa : x = a
      · exact .inr ⟨fun e => e.1 xa,sb _ xb⟩
      · exact .inl ⟨xa,xb⟩
  · intro cover r s fr fs agree a b ra sb
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,e,zb,bz⟩ := disagreement fin fr fs ra sb ne
    rcases cover z b e with q | q
    · exact asymm bz ((agree _ _ q).mp zb)
    · exact asymm zb ((agree _ _ q).mpr bz)

end Quipu.RevealedChoice
