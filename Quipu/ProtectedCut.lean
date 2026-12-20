import Quipu.ChoiceMenus

/-!
One terminal set for a protected pair prices all future menus.
Each step uses the knots at one chosen alternative, never an order oracle.
-/
namespace Quipu.RevealedChoice
open Quipu.Ancestors
variable {X T : Type} {h : History X T} {a b x : X} {D E F : Bundle X}

def Ready (h : History X T) (x : X) (D : Bundle X) :=
  ∀ t, h.pick t = x → Up (h.possible t) D

theorem ready_mono (e : Ready h x D) (sub : Sub D E) : Ready h x E :=
  fun t eq => up_positive _ _ _ sub (e t eq)

def add (D : Bundle X) (x : X) : Bundle X := fun y => D y ∨ y = x

inductive Peel (h : History X T) (a b : X) : Bundle X → Prop where
  | start : Peel h a b (fun _ => False)
  | next {D : Bundle X} {x : X} : Peel h a b D → ¬ D x → x ≠ a → x ≠ b → Ready h x D →
      Peel h a b (add D x)

def Stopped (h : History X T) (a b : X) (D : Bundle X) :=
  ∀ x, x ≠ a → x ≠ b → Ready h x D → D x

theorem peel_avoids (p : Peel h a b D) : ¬ D a ∧ ¬ D b := by
  induction p with
  | start => exact ⟨id,id⟩
  | next _ _ xa xb _ ih =>
    exact ⟨fun ha => ha.elim ih.1 (Ne.symm xa),fun hb => hb.elim ih.2 (Ne.symm xb)⟩

theorem peel_sub (p : Peel h a b D) (stop : Stopped h a b E) : Sub D E := by
  induction p with
  | start => exact fun _ f => f.elim
  | next _ _ xa xb ready ih =>
    rintro y (hy | rfl)
    · exact ih y hy
    · exact stop _ xa xb (ready_mono ready ih)

theorem cut_unique (d : Peel h a b D) (sd : Stopped h a b D)
    (e : Peel h a b E) (se : Stopped h a b E) : D = E :=
  (peel_sub d se).eq (peel_sub e sd)

theorem terminal_exists (fin : Small X) (h : History X T) (a b : X) :
    ∃ D, Peel h a b D ∧ Stopped h a b D := by
  classical
  let p : Family X := fun rest => ∃ L, Peel h a b L ∧ rest = fun y => ¬ L y
  have hp : Up (Min p) (fun _ => True) := by
    rw [up_min fin]
    exact ⟨_,⟨_,.start,rfl⟩,fun _ _ => trivial⟩
  obtain ⟨_,⟨⟨L,run,rfl⟩,least⟩,_⟩ := hp
  refine ⟨L,run,?_⟩
  intro x xa xb rd
  apply Classical.byContradiction
  intro nx
  have sub := least (fun y => ¬ add L x y)
    ⟨_,.next run nx xa xb rd,rfl⟩ (fun _ hn hl => hn (.inl hl))
  exact sub x nx (.inr rfl)

def Lower (r : Order X) (D : Bundle X) :=
  ∀ x y, D x → r.beats x y → D y

private theorem raise_floor {r : Order X} (fr : Fits h r) (lo : Lower r D)
    (out : ¬ D x) (rd : Ready h x D) :
    ∃ s, Fits h s ∧ Lower s (add D x) ∧
      (∀ y, D y → s.beats x y) ∧ ∀ z, ¬ add D x z → s.beats z x := by
  let M := add D x
  have mx : M x := .inr rfl
  have above (y) (dy : D y) : (splice r r M).beats x y := by
    have ne : x ≠ y := fun e => out (e.symm ▸ dy)
    exact .inl ⟨mx,.inl dy,(r.total ne).resolve_right fun yx => out (lo y x dy yx)⟩
  refine ⟨splice r r M,?_,?_,above,fun _ n => .inr ⟨n,.inl mx⟩⟩
  · intro t
    by_cases tx : h.pick t = x
    · rw [tx]
      exact up_positive _ _ _ above (rd t tx)
    apply up_positive _ _ _ _ (fr t)
    intro y e
    by_cases mt : M (h.pick t)
    · exact .inl ⟨mt,.inl (lo _ _ (Or.resolve_right mt tx) e),e⟩
    by_cases my : M y
    · exact .inr ⟨mt,.inl my⟩
    · exact .inr ⟨mt,.inr ⟨my,e⟩⟩
  · intro i j mi ij
    exact ij.elim (fun h => h.2.1) fun h => (h.1 mi).elim

theorem peel_realized (ok : ∃ r, Fits h r) (run : Peel h a b D) :
    ∃ r, Fits h r ∧ Lower r D := by
  induction run with
  | start =>
    obtain ⟨r,fr⟩ := ok
    exact ⟨r,fr,fun _ _ f => f.elim⟩
  | next _ out _ _ rd ih =>
    obtain ⟨r,fr,lo⟩ := ih
    obtain ⟨s,fs,ls,_⟩ := raise_floor fr lo out rd
    exact ⟨s,fs,ls⟩

private theorem below_both (fin : Small X) (stop : Stopped h a b D)
    {r : Order X} (fr : Fits h r) : ∀ y, r.beats a y → r.beats b y → D y := by
  classical
  intro y ay by'
  apply Classical.byContradiction
  intro ny
  let rev : Order X := ⟨fun i j => r.beats j i,r.irr,
    fun ij jk => r.trans jk ij,fun ne => r.total ne.symm⟩
  obtain ⟨w,⟨aw,bw,nw⟩,least⟩ := maximum fin rev
    (fun z => r.beats a z ∧ r.beats b z ∧ ¬ D z) ⟨y,ay,by',ny⟩
  have sub : Sub (r.beats w) D := by
    intro z wz
    apply Classical.byContradiction
    intro nz
    have zw := least z ⟨r.trans aw wz,r.trans bw wz,nz⟩
      (by intro e; subst z; exact r.irr _ wz)
    exact asymm wz zw
  apply nw
  refine stop w (by rintro rfl; exact r.irr _ aw) (by rintro rfl; exact r.irr _ bw) ?_
  intro t e
  subst w
  exact up_positive _ _ _ sub (fr t)

/-- After one run for this pair, only a subset test varies with the menu.
The base history is assumed rationalizable, not the proposed extension. -/
theorem live_iff_cut (fin : Small X) (ok : ∃ r, Fits h r)
    (run : Peel h a b D) (stop : Stopped h a b D) :
    Live h F a b ↔ F a ∧ F b ∧ a ≠ b ∧ Ready h a D ∧ Ready h b D ∧
      ∀ x, F x → x ≠ a → x ≠ b → D x := by
  constructor
  · rintro ⟨fa,fb,r,s,fr,fs,ab,ba,other⟩
    have left : Sub (s.beats a) D :=
      fun _ ax => below_both fin stop fs _ ax (s.trans ba ax)
    have right : Sub (r.beats b) D :=
      fun _ bx => below_both fin stop fr _ (r.trans ab bx) bx
    refine ⟨fa,fb,by rintro rfl; exact r.irr _ ab,?_,?_,
      fun x fx xa xb => (other _ fx xa xb).elim (right x) (left x)⟩
    · intro t e
      exact up_positive _ _ _ left (e ▸ fs t)
    · intro t e
      exact up_positive _ _ _ right (e ▸ fr t)
  · rintro ⟨fa,fb,ne,ra,rb,other⟩
    obtain ⟨r,fr,lo⟩ := peel_realized ok run
    obtain ⟨na,nb⟩ := peel_avoids run
    obtain ⟨u,fu,_,above,rest⟩ := raise_floor fr lo nb rb
    obtain ⟨v,fv,_,_,rest'⟩ := raise_floor fr lo na ra
    exact ⟨fa,fb,u,v,fu,fv,rest a (fun e => e.elim na ne),
      rest' b (fun e => e.elim nb ne.symm),
      fun x fx xa xb => .inl (above x (other x fx xa xb))⟩

/-- If we keep the pair available, the other items outside the cut
are exactly the forced deletions. No enumeration of future menus. -/
def Barriers (D : Bundle X) (a b : X) : Bundle X :=
  fun x => x ≠ a ∧ x ≠ b ∧ ¬ D x

theorem deletion_signature (fin : Small X) (ok : ∃ r, Fits h r)
    (run : Peel h a b D) (stop : Stopped h a b D)
    (ne : a ≠ b) (gone : Bundle X) (na : ¬ gone a) (nb : ¬ gone b) :
    Live h (fun x => ¬ gone x) a b ↔
      Ready h a D ∧ Ready h b D ∧ Sub (Barriers D a b) gone := by
  classical
  rw [live_iff_cut fin ok run stop]
  constructor
  · rintro ⟨_,_,_,ra,rb,items⟩
    exact ⟨ra,rb,fun x hx => Classical.byContradiction fun present =>
      hx.2.2 (items x present hx.1 hx.2.1)⟩
  · rintro ⟨ra,rb,sub⟩
    exact ⟨na,nb,ne,ra,rb,fun x present xa xb =>
      Classical.byContradiction fun outside => present (sub x ⟨xa,xb,outside⟩)⟩

end Quipu.RevealedChoice
