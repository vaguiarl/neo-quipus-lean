import Quipu.Peeling

/-!
Compressed unique hiding. A list may overestimate the rigid core.
One sweep removes every column disputed by a port-fixing reading.
Only the length of the supplied list enters the iteration bound.
-/
namespace Quipu.Compression
open Quipu.Ancestors Quipu.Peeling

variable {D I : Type} {n k : Nat} {Γ : Language D} {R : Rel D n}
  {H K : Scope I D} {u : Fin n → I → D}

def sweep (Γ : Language D) (u : Fin n → I → D) (H : Scope I D) : Scope I D :=
  fun c => H c ∧ ∀ f, Pol Γ H f → ∀ i, (∀ j, f (u j) = u j i) → f c = c i

theorem keep (h : Rigid Γ u K) (sub : Sub K H) : Sub K (sweep Γ u H) := by
  intro c hc
  refine ⟨sub c hc, fun f hf i fix => h.2 f ?_ i fix c hc⟩
  exact fun ar s hs v hv => hf ar s hs v (fun j => sub _ (hv j))

def run (Γ : Language D) (u : Fin n → I → D) (H : Scope I D) : Nat → Scope I D
  | 0 => H
  | d+1 => run Γ u (sweep Γ u H) d

theorem stays (h : Rigid Γ u H) (d : Nat) : run Γ u H d = H := by
  have e : sweep Γ u H = H := Sub.eq (fun _ a => a.1) (keep h (.refl H))
  induction d with
  | zero => rfl
  | succ d ih => rw [run, e, ih]

theorem rounds (h : Rigid Γ u K) (sub : Sub K H) (xs : List (I → D))
    (covers : ∀ c, H c → c ∈ xs) (d : Nat) (budget : xs.length ≤ d) :
    Sub K (run Γ u H d) ∧ Rigid Γ u (run Γ u H d) := by
  classical
  induction d generalizing H xs with
  | zero =>
    have none : ∀ c, ¬H c := by
      intro c hc
      have m := covers c hc
      cases xs <;> simp_all
    exact ⟨sub,fun j => sub _ (h.1 j),fun _ _ _ _ c hc => (none c hc).elim⟩
  | succ d ih =>
    by_cases done : Sub H (sweep Γ u H)
    · have a : Rigid Γ u H :=
        ⟨fun j => sub _ (h.1 j),fun f hf i eq c hc => (done _ hc).2 f hf i eq⟩
      rw [stays a]
      exact ⟨sub,a⟩
    · let ys := xs.filter (fun c => decide (sweep Γ u H c))
      have cover : ∀ c, sweep Γ u H c → c ∈ ys := by
        intro c hc
        exact List.mem_filter.mpr ⟨covers c hc.1,decide_eq_true hc⟩
      have lt : ys.length < xs.length := by
        apply Nat.lt_of_not_ge
        intro ge
        have e : ys = xs := (List.filter_sublist).eq_of_length_le ge
        apply done
        intro c hc
        have m : c ∈ ys := e.symm ▸ covers c hc
        exact of_decide_eq_true (List.mem_filter.mp m).2
      exact ih (keep h sub) ys cover (by omega)

def scope (xs : List (I → D)) : Scope I D := fun c => c ∈ xs

def terminal (Γ : Language D) (u : Fin n → I → D) (xs : List (I → D)) :=
  run Γ u (scope xs) xs.length

/-- Every covering list gives the same record as a complete uncompressed trace. -/
theorem exact_core (tr : Reach Γ I K) (rig : Rigid Γ u K)
    (xs : List (I → D)) (covers : Sub K (scope xs)) : terminal Γ u xs = K := by
  obtain ⟨inc,fin⟩ := rounds rig covers xs (fun _ hc => hc) xs.length (Nat.le_refl _)
  exact Sub.eq (rigid_survives fin tr rig.1) inc

def Accept (Γ : Language D) (R : Rel D n) (xs : List (Rows R → D)) :=
  ∀ f, Pol Γ (terminal Γ (ports R) xs) f → R (fun j => f (ports R j))

theorem compressed_iff [Nonempty D] (fin : Small D) (xs : List (Rows R → D))
    (cover : ∀ K, Rigid Γ (ports R) K → Sub K (scope xs)) :
    UPP Γ R ↔ Accept Γ R xs := by
  obtain ⟨K,tr,rig⟩ := core Γ (ports R) (smallMaps (smallRows fin R) fin)
  unfold Accept
  rw [exact_core tr rig xs (cover K rig)]
  exact single_test fin tr rig

def Closed (t : (Fin k → D) → D) (R : Rel D n) :=
  ∀ a : Fin k → Rows R, R (fun j => t (fun b => (a b).val j))

def Acts (Γ : Language D) (t : (Fin k → D) → D) :=
  ∀ ar S, Γ ar S → Closed t S

variable {t : (Fin k → D) → D}

theorem acts_on_columns (ht : Acts Γ t) (a : Fin k → I) (H : Scope I D) :
    Pol Γ H (fun c => t (fun b => c (a b))) := by
  intro ar S hs v _ rows
  exact ht ar S hs (fun b => ⟨_,rows (a b)⟩)

theorem necessary [Nonempty D] (fin : Small D) (ht : Acts Γ t) (yes : UPP Γ R) :
    Closed t R := by
  intro a
  exact sound yes _ (smallRows fin R) _ _ .start (acts_on_columns ht a _)
    (ports R) (fun _ => trivial) (fun r => r.property)

def rowOp (hr : Closed t R) (a : Fin k → Rows R) : Rows R := ⟨_,hr a⟩

def Hom (t : (Fin k → D) → D) (R : Rel D n) (hr : Closed t R) :
    Scope (Rows R) D :=
  fun c => ∀ a, c (rowOp hr a) = t (fun b => c (a b))

theorem rigid_hom (ht : Acts Γ t) (hr : Closed t R) {K : Scope (Rows R) D}
    (rig : Rigid Γ (ports R) K) : Sub K (Hom t R hr) := by
  intro c hc a
  exact (rig.2 _ (acts_on_columns ht a K) (rowOp hr a) (fun _ => rfl) c hc).symm

theorem hom_test [Nonempty D] (fin : Small D) (ht : Acts Γ t) (hr : Closed t R)
    (xs : List (Rows R → D)) (enum : Sub (Hom t R hr) (scope xs)) :
    UPP Γ R ↔ Accept Γ R xs :=
  compressed_iff fin xs (fun _ rig => (rigid_hom ht hr rig).trans enum)

/-! Both universal tests reduce to feasibility with pinned variables. -/
def Dispute (Γ : Language D) (u : Fin n → I → D) (H : Scope I D)
    (c : I → D) (i : I) (b : D) :=
  ∃ f, Pol Γ H f ∧ (∀ j, f (u j) = u j i) ∧ f c = b

theorem sweep_iff {c : I → D} :
    sweep Γ u H c ↔ H c ∧ ∀ i b, b ≠ c i → ¬Dispute Γ u H c i b := by
  constructor
  · rintro ⟨hc,fix⟩
    refine ⟨hc,?_⟩
    rintro i b ne ⟨f,hf,pin,eq⟩
    exact ne (eq.symm.trans (fix f hf i pin))
  · rintro ⟨hc,test⟩
    exact ⟨hc,fun f hf i pin => Classical.byContradiction fun ne =>
      test i _ ne ⟨f,hf,pin,rfl⟩⟩

def Prefix (r : Rows R) (j : Fin n) (b : D) (y : Fin n → D) :=
  (∀ l : Fin n, l.val < j.val → y l = r.val l) ∧ y j = b

def PrefixTest (Γ : Language D) (R : Rel D n) (xs : List (Rows R → D)) :=
  ∀ (r : Rows R) (j : Fin n) (b : D),
    (∃ f, Pol Γ (terminal Γ (ports R) xs) f ∧ Prefix r j b (fun l => f (ports R l))) →
    ∃ s : Rows R, Prefix r j b s.val

/-- At most |R| * n * |D| pinned queries suffice, including duplicates. -/
theorem prefix_iff (start : Rows R) {xs : List (Rows R → D)} :
    Accept Γ R xs ↔ PrefixTest Γ R xs := by
  constructor
  · rintro ok r j b ⟨f,hf,pref⟩
    exact ⟨⟨_,ok f hf⟩,pref⟩
  · intro next f hf
    let y := fun j => f (ports R j)
    have grow (d : Nat) (hd : d ≤ n) : ∃ r : Rows R, ∀ l : Fin n, l.val < d → y l = r.val l := by
      induction d with
      | zero => exact ⟨start, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ d ih =>
        obtain ⟨r,pr⟩ := ih (by omega)
        let j : Fin n := ⟨d,hd⟩
        obtain ⟨s,ps,e⟩ := next r j (y j) ⟨f,hf,pr,rfl⟩
        refine ⟨s,?_⟩
        intro l hl
        by_cases lt : l.val < d
        · exact (pr l lt).trans (ps l lt).symm
        · have eq : l = j := Fin.ext (show l.val = d by omega)
          exact eq.symm ▸ e.symm
    obtain ⟨r,hr⟩ := grow n (Nat.le_refl _)
    have e : y = r.val := funext fun j => hr j j.isLt
    exact Eq.mpr (congrArg R e) r.property

section Boolean

variable {B : Rel Bool n} {L : Language Bool} {b : Bool} {op : (Fin 2 → Bool) → Bool}

/-- Take b=true for AND, b=false for OR. -/
def IsMeet (b : Bool) (op : (Fin 2 → Bool) → Bool) :=
  ∀ v, op v = b ↔ v 0 = b ∧ v 1 = b

theorem isAnd : IsMeet true (fun v => v 0 && v 1) := by
  intro v
  simp

theorem isOr : IsMeet false (fun v => v 0 || v 1) := by
  intro v
  simp

def Below (b : Bool) (x y : Rows B) := ∀ j, x.val j = b → y.val j = b

private theorem bit_ext {x y : Bool} (h : x = b ↔ y = b) : x = y := by
  cases b <;> cases x <;> cases y <;> simp_all

private def pair (x y : Rows B) (i : Fin 2) := if i = 0 then x else y

private theorem meet_val (hop : IsMeet b op) (hr : Closed op B) (x y : Rows B) (j) :
    (rowOp hr (pair x y)).val j = b ↔ x.val j = b ∧ y.val j = b := by
  exact hop (fun i => (pair x y i).val j)

private theorem meet_bit (hop : IsMeet b op) {hr : Closed op B} {c : Rows B → Bool}
    (hom : Hom op B hr c) (x y : Rows B) :
    c (rowOp hr (pair x y)) = b ↔ c x = b ∧ c y = b := by
  rw [hom]
  exact hop (fun i => c (pair x y i))

/-- The b-fiber, if nonempty, has a least row. -/
private theorem least (hop : IsMeet b op) {hr : Closed op B} {c : Rows B → Bool}
    (hom : Hom op B hr c) (rows : List (Rows B)) (w : Rows B) (hw : c w = b) :
    ∃ x, c x = b ∧ ∀ y ∈ rows, c y = b → Below b x y := by
  induction rows with
  | nil => exact ⟨w,hw,by simp⟩
  | cons z zs ih =>
    obtain ⟨a,ha,low⟩ := ih
    by_cases hz : c z = b
    · refine ⟨rowOp hr (pair a z),(meet_bit hop hom a z).mpr ⟨ha,hz⟩,?_⟩
      intro y mem hy j hj
      obtain ⟨a1,z1⟩ := (meet_val hop hr a z j).mp hj
      rcases List.mem_cons.mp mem with e | m
      · exact e.symm ▸ z1
      · exact low y m hy j a1
    · refine ⟨a,ha,?_⟩
      intro y mem hy
      rcases List.mem_cons.mp mem with e | m
      · exact (hz (e ▸ hy)).elim
      · exact low y m hy

open Classical in
noncomputable def threshold (b : Bool) (x y : Rows B) : Bool :=
  if Below b x y then b else !b

noncomputable def candidates (b : Bool) (rows : List (Rows B)) :=
  (fun _ : Rows B => !b) :: rows.map (threshold b)

theorem candidate_length (b : Bool) (rows : List (Rows B)) :
    (candidates b rows).length = rows.length + 1 := by simp [candidates]

theorem covers_homs (hop : IsMeet b op) (hr : Closed op B) (rows : List (Rows B))
    (all : ∀ x, x ∈ rows) : Sub (Hom op B hr) (scope (candidates b rows)) := by
  classical
  intro c hom
  apply List.mem_cons.mpr
  by_cases pos : ∃ w, c w = b
  · obtain ⟨w,hw⟩ := pos
    obtain ⟨x,hx,low⟩ := least hop hom rows w hw
    right
    refine List.mem_map.mpr ⟨x,all x,funext fun y => ?_⟩
    apply bit_ext (b := b)
    by_cases h : Below b x y
    · have same : rowOp hr (pair x y) = x := by
        apply Subtype.ext
        funext j
        exact bit_ext ((meet_val hop hr x y j).trans ⟨And.left,fun e => ⟨e,h j e⟩⟩)
      have cy := ((meet_bit hop hom x y).mp (same.symm ▸ hx)).2
      simp [threshold,h,cy]
    · have cy : c y ≠ b := fun eq => h (low y (all y) eq)
      simp [threshold,h,cy]
  · left
    funext y
    exact bit_ext (b := b) ⟨fun e => (pos ⟨y,e⟩).elim,by simp⟩

theorem boolean_test (hop : IsMeet b op) (ht : Acts L op) (rows : List (Rows B))
    (all : ∀ x, x ∈ rows) :
    UPP L B ↔ Closed op B ∧ Accept L B (candidates b rows) := by
  have fin : Small Bool := ⟨[false,true],fun z => by cases z <;> simp⟩
  have test := fun hr => hom_test fin ht hr _ (covers_homs hop hr rows all)
  exact ⟨fun h => ⟨necessary fin ht h,(test (necessary fin ht h)).mp h⟩,
    fun h => (test h.1).mpr h.2⟩

theorem boolean_pinned (hop : IsMeet b op) (ht : Acts L op) (start : Rows B)
    (rows : List (Rows B)) (all : ∀ x, x ∈ rows) :
    UPP L B ↔ Closed op B ∧ PrefixTest L B (candidates b rows) :=
  (boolean_test hop ht rows all).trans (and_congr_right fun _ => prefix_iff start)

end Boolean

/-! The local bridge to Barto--Mottet, Definition 11 and Corollary 39.
For distinct congruent values, strong abelianness would transport an
equality of term values to any common context in their congruence class.
Use only two values and permutations of a single basic operation.
-/
def spike (i : Fin k) (a b : D) (j : Fin k) := if j = i then b else a

def WNU (t : (Fin k → D) → D) :=
  2 ≤ k ∧ (∀ a, t (fun _ => a) = a) ∧
    ∀ a b i j, t (spike i a b) = t (spike j a b)

def OnPair (a b : D) (x : Fin k → D) := ∀ j, x j = a ∨ x j = b

def Transport (t : (Fin k → D) → D) (a b : D) :=
  ∀ i : Fin k, ∀ x y z w, OnPair a b x → OnPair a b y → OnPair a b z → OnPair a b w →
    t x = t y → x i = z i → y i = w i → (∀ j, j ≠ i → z j = w j) → t z = t w

theorem wnu_separates (h : WNU t) {a b : D} (same : Transport t a b) : a = b := by
  obtain ⟨two,idem,move⟩ := h
  let p := fun (d : Nat) (j : Fin k) => if j.val < d then a else b
  have hp : ∀ d, OnPair a b (p d) := by
    intro d j
    unfold p
    split <;> simp
  have hs : ∀ i : Fin k, OnPair a b (spike i a b) := by
    intro i j
    unfold spike
    split <;> simp
  have eq : ∀ d, d ≤ k → t (p d) = b := by
    intro d
    induction d with
    | zero => simpa [p] using idem b
    | succ d ih =>
      intro bound
      let i : Fin k := ⟨d, by omega⟩
      let l : Fin k := if d = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have diff : i ≠ l := by
        intro e
        have sameIndex := congrArg Fin.val e
        unfold l i at sameIndex
        split at sameIndex <;> simp only at sameIndex <;> omega
      rw [← ih (by omega)]
      apply same i _ _ _ _ (hs l) (hs i) (hp _) (hp _) (move a b l i)
      · rw [spike, if_neg diff]
        exact (if_pos (Nat.lt_succ_self d)).symm
      · simp [spike,p,i]
      · intro j hj
        have ne : j.val ≠ d := fun e => hj (Fin.ext e)
        simp only [p,show (j.val < d + 1) = (j.val < d) from propext (by omega)]
  have endp : p k = (fun _ => a) := funext fun j => if_pos j.isLt
  simpa only [endp,idem] using eq k (Nat.le_refl _)

end Quipu.Compression
