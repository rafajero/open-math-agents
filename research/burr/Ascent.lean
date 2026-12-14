import Chord
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

def High (f : V → ℕ) (r : ℕ) := univ.filter fun x => r<f x


def Leads (Y : Finset V) (x y : V) (b : ℕ) : Prop :=
  ∃ q : ℕ → V, q 0=y ∧ (∀ i, i<b → A (q (i+1)) (q i)) ∧
    (∀ i, i≤b → q i∈Y ∧ q i≠x) ∧ (∀ i j, i<j → j≤b → q i≠q j)

noncomputable def exits (Y : Finset V) (x : V) (b : ℕ) :=
  (out A Y x).filter fun y => Leads A Y x y b

noncomputable def charge (Y : Finset V) (x : V) (a : ℕ) :=
  (range (a+1)).inf' (nonempty_range_iff.mpr (by omega)) fun b => b+(exits A Y x b).card

omit [Fintype V] [DecidableEq V] in
theorem chargeAt (Y : Finset V) (x : V) (h : n≤a) :
    charge A Y x a ≤ n+(exits A Y x n).card :=
  Finset.inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le h))

omit [Fintype V] [DecidableEq V] in
theorem chargeUp {Y Z : Finset V} (sub : Y ⊆ Z) (x : V) (a : ℕ) :
    charge A Y x a ≤ charge A Z x a := by
  apply Finset.le_inf'
  intro b hb
  have h : exits A Y x b ⊆ exits A Z x b := by
    intro v hv
    obtain ⟨e,q,r,l,d,k⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨filter_subset_filter _ sub e,q,r,l,
      fun i hi => ⟨sub (d i hi).1,(d i hi).2⟩,k⟩
  exact (chargeAt A Y x (Nat.le_of_lt_succ (mem_range.mp hb))).trans (Nat.add_le_add_left (card_le_card h) _)

noncomputable def bill (f : V → ℕ) (r a t : ℕ) (x : V) :=
  t + if t=r then min (2*a+1) (min (out A (High f r) x).card (charge A (High f r) x a)) else 0

omit [DecidableEq V] in
theorem monotone {f g : V → ℕ} (up : Wide.Rise s f g) (_sr : s≤r) (t : ℕ) (x : V) :
    bill A f r a t x ≤ bill A g r a t x := by
  have sub : High f r ⊆ High g r := by
    intro y hy
    have := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,by have := up y;omega⟩
  have c := card_le_card (show out A (High f r) x ⊆ out A (High g r) x from filter_subset_filter _ sub)
  have := chargeUp A sub x a
  unfold bill;split <;> omega
def Safe (r a m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0<f x → ∃ t ≤ s, t < f x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+bill A f r a t x

structure Stage (r a m s : ℕ) (f : V → ℕ) : Prop where
  path : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f
  safe : Safe A r a m s f
  low : ∀ x y, A x y → 0 < f x → f x ≤ s → f x ≠ f y
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x y, f x = 0 → A x y → 0 < f y → f y < s →
    2*(inc A (pool f (f y)) x).card + (f y) ≤ 2*m

omit [DecidableEq V] in
theorem Stage.grow {f g : V → ℕ} (old : Stage A r a m s f) (up : Wide.Rise s f g)
    (path : Valid (Thirteen.flip A) univ (fun _ => 0) 0 g)
    (sr : s≤r)
    (fresh : ∀ x, f x=0 → 0 < g x → 2*m+1 ≤ 2*(inc A (pool f s) x).card+bill A f r a s x) :
    Stage A r a m s g := by
  refine ⟨path,?_,?_,?_,?_⟩
  · intro x px
    obtain ⟨t,ts,lt,cnt⟩ : ∃ t ≤ s, t < g x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+bill A f r a t x := by
      by_cases h : f x = 0
      · exact ⟨s,le_rfl,by have := up x;omega,fresh _ h px⟩
      obtain ⟨t,b,u,h0⟩ := old.safe x (by omega)
      exact ⟨t,b,by have := up x;omega,h0⟩
    have sub : inc A (pool f t) x ⊆ inc A (pool g t) x := filter_subset_filter _ (up.keep ts)
    exact ⟨t,ts,lt,by have := card_le_card sub;have := monotone A (a:=a) up sr t x;omega⟩
  · intro x y e a b eq
    have := up x
    have := up y
    exact old.low _ _ e (by omega) (by omega) (by omega)
  · intro x z
    exact old.small x (by have := up x;omega)
  intro x y z e a b
  have := up x
  have := up y

  have h : f y=g y := by have := up y;omega
  have eq := (Rich.freeze up (show f y ≤ s by omega)).2
  rw [← h,← eq]
  exact old.fee _ _ (by omega) e (by omega) (by omega)

def Peak (r a m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A r a m s f ∧ ∀ g, Stage A r a m s g → (∑ x, g x) ≤ ∑ x, f x

theorem enroll {f : V → ℕ} (peak : Peak A r a m s f) (sr : s≤r) {x : V} (z : f x=0)
    (arc : 0 < s → ∃ y, A x y ∧ f y=s) :
    2*(inc A (pool f s) x).card+s ≤ 2*m := by
  by_contra! big
  let g := fun v => if v=x then s+1 else f v
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    · subst v;omega
    exact .inl rfl
  have ok : Stage A r a m s g := by
    apply Stage.grow A peak.1 up
    · intro v a
      refine ⟨mem_univ _,by omega,fun b => ?_⟩
      by_cases e : v=x
      · subst v
        simp only [g,if_pos rfl] at b ⊢
        obtain ⟨y,xy,r⟩ := arc (by omega)
        exact ⟨y,xy,by rw [if_neg (show y ≠ x by rintro rfl;omega),r]⟩
      have q : g v=f v := if_neg e
      obtain ⟨y,xy,r⟩ := (peak.1.path v (by omega)).2.2 (by omega)
      have ne : y ≠ x := by rintro rfl;omega
      exact ⟨y,xy,by rw [q,show g y=f y from if_neg ne,r]⟩
    · exact sr
    intro v h a
    by_cases e : v=x
    · subst v;unfold bill;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)
theorem enrollAbove {f : V → ℕ} (peak : Peak A r a m s f) (sr : s≤r) {x : V} (z : f x=0)
    (y : V) (xy : A x y) (hi : s ≤ f y) (pos : 0 < f y) :
    2*(inc A (pool f s) x).card+bill A f r a s x ≤ 2*m := by
  by_contra! big
  let g := fun v => if v=x then f y+1 else f v
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    · subst v;omega
    exact .inl rfl
  have ok : Stage A r a m s g := by
    apply Stage.grow A peak.1 up
    · intro v a
      refine ⟨mem_univ _,by omega,fun b => ?_⟩
      by_cases e : v=x
      · subst v
        simp only [g,if_pos rfl] at b ⊢
        exact ⟨y,xy,by rw [if_neg (show y ≠ x by rintro rfl;omega)]⟩
      have q : g v=f v := if_neg e
      obtain ⟨y,xy,r⟩ := (peak.1.path v (by omega)).2.2 (by omega)
      have ne : y ≠ x := by rintro rfl;omega
      exact ⟨y,xy,by rw [q,show g y=f y from if_neg ne,r]⟩
    · exact sr
    intro v h a
    by_cases e : v=x
    · subst v;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)

def WalkUp (f : V → ℕ) (x y : V) :=
  Relation.ReflTransGen (fun a b => A b a ∧ 0<f a ∧ f a+1=f b) x y

theorem forceWalk {f : V → ℕ} (peak : Peak A r a m s f) (sr : s≤r) {x y : V}
    (xy : A x y) (_ne : x ≠ y) (rank : s < f x) (eq : f x≤f y) : WalkUp A f x y := by
  by_contra miss
  let step := fun a b => A b a ∧ 0 < f a ∧ f a + 1 = f b
  let R := Relation.ReflTransGen step x
  have rx : R x := .refl
  have grows (v) (a : R v) : v=x ∨ f x < f v := by
    induction a with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      have := st.2.2
      rcases ih with e|e
      · subst u;omega
      omega
  have ny : ¬R y := miss
  let g := fun v => if R v then f v+(f y+1-f x) else f v
  have above (v) (u : R v) : s < f v := by
    rcases grows v u with e|e
    · subst v;omega
    omega
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    next h => have := above v h;omega
    exact .inl rfl
  have ok : Stage A r a m s g := by
    apply Stage.grow A peak.1 up
    · intro v hv
      refine ⟨mem_univ _,by omega,fun b => ?_⟩
      by_cases e : v=x
      · subst v;exact ⟨y,xy,by simp only [g,if_pos rx,if_neg ny];omega⟩
      by_cases u : R v
      · obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
        have := st.2.2
        exact ⟨w,st.1,by simp only [g,if_pos u,if_pos (show R w from k)];omega⟩
      have val : g v = f v := if_neg u
      obtain ⟨w,p,q⟩ := (peak.1.path v (by omega)).2.2 (by omega)
      have nw : ¬R w := fun k => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,by omega,q⟩))
      exact ⟨w,p,by rw [val,show g w=f w from if_neg nw,q]⟩
    · exact sr
    intro v z a
    have nv : ¬ R v := fun k => by have := above v k;omega
    rw [show g v=f v from if_neg nv] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,rx];omega⟩
  exact strict.not_ge (peak.2 g ok)

theorem breakTie {f : V → ℕ} (peak : Peak A r a m s f) (sr : s≤r) {x y : V}
    (xy : A x y) (ne : x ≠ y) (rank : s < f x) (eq : f x=f y) : False := by
  have h := forceWalk A peak sr xy ne rank eq.le
  have grows (v) (u : WalkUp A f x v) : v=x ∨ f x<f v := by
    unfold WalkUp at u
    induction u with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      have := st.2.2
      rcases ih with e|e
      · subst u;omega
      omega
  exact ((grows _ h).resolve_left ne.symm).ne eq

theorem advance (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (peak : Peak A r a m s f) (sr : s≤r) : Stage A r a m (s+1) f := by
  have old := peak.1
  refine ⟨old.path,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨t,a,b,c⟩ := old.safe _ h
    exact ⟨t,by omega,b,c⟩
  · intro x y xy h l e
    by_cases a : f x ≤ s
    · exact old.low _ _ xy h a e
    exact breakTie A peak sr xy (by rintro rfl;exact ori _ _ xy xy) (by omega) e
  · intro x z _
    by_cases a : 0 < s
    · exact old.small x z a
    have all : pool f s = univ := by
      ext v
      simp only [pool,mem_filter,mem_univ,true_and,iff_true]
      omega
    have := enroll A peak sr z (fun p => (a p).elim)
    rw [all] at this;omega
  intro x y z xy pos l
  by_cases a : f y < s
  · exact old.fee _ _ z xy pos a
  have b := enroll A peak sr z (fun _ => ⟨y,xy,by omega⟩)

  rw [show f y=s by omega];exact b

theorem stages (ori : ∀ x y, A x y → ¬ A y x)
    (bd : ∀ s f, Stage A r a m s f → ∀ v, f v < c) (n : ℕ) (nr : n≤r) :
    ∃ f, Stage A r a m n f := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ a => by omega,fun _ a => by omega,
      fun _ _ _ a => by omega,fun _ _ a => by omega,fun _ _ _ _ a => by omega⟩
  | succ n ih =>
    obtain ⟨h,ha⟩ := ih (by omega)
    let R := (univ : Finset (V → Fin c)).filter fun g => Stage A r a m n (fun v => (g v).val)
    have nonempty : R.Nonempty :=
      ⟨fun v => ⟨h v,bd n h ha v⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
    refine ⟨fun v => (g v).val,advance A ori (s:=n) ⟨(mem_filter.mp hg).2,?_⟩ (by omega)⟩
    intro f ok
    exact top (fun v => ⟨f v,bd n f ok v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
theorem peakAt (ori : ∀ x y, A x y → ¬ A y x) (r a m s : ℕ) (sr : s≤r) : ∃ f, Peak A r a m s f := by
  let c := Fintype.card V+1
  have bd (j f) (ok : Stage A r a m j f) (x) : f x < c := by
    apply bounded _ _ _ _ (by unfold c;omega) _ ok.path x
    rintro ⟨p,pi,_⟩
    have := Fintype.card_le_of_injective p pi
    rw [Fintype.card_fin] at this
    unfold c at this;omega
  obtain ⟨h,ha⟩ := stages A ori bd s sr
  let R := (univ : Finset (V → Fin c)).filter fun g => Stage A r a m s (fun v => (g v).val)
  have nonempty : R.Nonempty :=
    ⟨fun v => ⟨h v,bd s h ha v⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
  refine ⟨fun v => (g v).val,(mem_filter.mp hg).2,?_⟩
  intro f ok
  exact top (fun v => ⟨f v,bd s f ok v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)

#print axioms Stage.grow
#print axioms enroll
#print axioms enrollAbove
#print axioms breakTie
#print axioms advance
#print axioms stages
#print axioms peakAt
#print axioms chargeAt
#print axioms chargeUp
#print axioms monotone
#print axioms forceWalk
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} (A : V → V → Prop) {c d k m n t s a r : ℕ}

structure Chain (f : V → ℕ) (n : ℕ) (x : V) (q : ℕ → V) : Prop where
  root : q 0=x
  link : ∀ i, i<n → A (q (i+1)) (q i)
  rise : ∀ i j, i<j → j≤n → f (q i)<f (q j)

def Forked (f : V → ℕ) (r a : ℕ) (x y w : V) : Prop :=
  Chord.HighPair A f r x y w ∧ 0<f x ∧
  ∃ q, Chain A f a x q ∧ ∀ i, i≤a → q i≠w

def Level (f : V → ℕ) (a : ℕ) (h : V → ℕ) : Prop :=
  ∀ x, h x ≤ a ∧ (∃ q, Chain A f (h x) x q) ∧
    ∀ n, n≤a → (∃ q, Chain A f n x q) → n≤h x

theorem levels (f : V → ℕ) (a : ℕ) : ∃ h, Level A f a h := by
  have ex (x) : ∃ n, n ≤ a ∧ (∃ q, Chain A f n x q) ∧
      ∀ l, l≤a → (∃ q, Chain A f l x q) → l≤n := by
    let S := (range (a+1)).filter fun l => ∃ q, Chain A f l x q
    have z : 0∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),fun _ => x,rfl,by intros;omega,by intros;omega⟩
    obtain ⟨n,g,top⟩ := S.exists_max_image id ⟨0,z⟩
    obtain ⟨b,c⟩ := mem_filter.mp g
    exact ⟨n,by have := mem_range.mp b;omega,c,fun i k h => top i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)⟩
  choose h hh using ex
  exact ⟨h,hh⟩

variable {f h : V → ℕ} {x y : V}
theorem ascend (lv : Level A f a h) (edge : A y x) (lt : f x<f y) :
    h x=a ∨ h y<h x := by
  have ly := (lv y).1
  have lx := (lv x).1
  by_cases z : h x=a
  · exact .inl z
  obtain ⟨q,hq⟩ := (lv y).2.1
  let p (i : ℕ) := if i=0 then x else q (i-1)
  right;by_contra sm
  have new : Chain A f (h x+1) x p := by
    refine ⟨if_pos rfl,?_,?_⟩
    · intro i hi
      by_cases a : i=0
      · subst i;simp [p,hq.root,edge]
      simp only [p,if_neg a,if_neg (show i+1≠0 by omega),Nat.add_sub_cancel]
      simpa only [show i-1+1=i by omega] using hq.link (i-1) (by omega)
    intro i j ij lim
    unfold p;rw [if_neg (show j≠0 by omega)]
    split
    · by_cases l : j=1
      · subst j;simpa [hq.root] using lt
      have u := hq.rise 0 (j-1) (by omega) (by omega)
      rw [hq.root] at u;omega
    exact hq.rise _ _ (by omega) (by omega)
  have := (lv x).2.2 _ (by omega : h x+1≤a) ⟨p,new⟩
  omega

theorem shallow (lv : Level A f a h) (w : WalkUp A f x y) (short : h x<a) (ne : x≠y) :
    h y<h x := by
  have down (v) (u : WalkUp A f x v) : v=x ∨ h v<h x := by
    unfold WalkUp at u
    induction u with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      have := st.2.2
      have k := ascend A lv st.1 (by omega)
      rcases ih with e|e
      · subst u;omega
      omega
  exact (down _ w).resolve_left ne.symm

#print axioms levels
#print axioms ascend
#print axioms shallow
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {f h : V → ℕ} {x y : V}
omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem two {w : V} {q : ℕ → V} (cx : Chain A f a x q) (ex : A x y) (ew : A x w)
    (ne : y≠w) (lo : r≤f y) (hi : r≤f w) (lt : f y<f x) (avoid : ∀ i,i≤a → q i ≠ w) :
    ∃ u v, Forked A f r a x u v ∧ f u ≤ f y := by
  rcases le_total (f y) (f w) with k|k
  · exact ⟨y,w,⟨⟨ex,ew,ne,lo,k,.inr lt⟩,by omega,q,cx,avoid⟩,le_rfl⟩
  refine ⟨w,y,⟨⟨ew,ex,ne.symm,hi,k,.inr (by omega)⟩,by omega,q,cx,?_⟩,k⟩
  intro i b e
  by_cases l : i=0
  · rw [l,cx.root] at e;rw [e] at lt;omega
  have t := cx.rise 0 i (by omega) b
  rw [cx.root,e] at t;omega

omit [DecidableEq V] in
theorem pin (ok : Stage A r a m r f) (pos : 1≤r)
    (no : ¬∃ x y w, Forked A f r a x y w) {q : ℕ → V} (cx : Chain A f a x q)
    (hx : r<f x) (hy : r<f y) (e : A x y) :
    f y+1=f x ∨ ∃ i≤a,q i=y := by
  by_cases k : f y+1=f x
  · exact .inl k
  right;by_contra! miss
  obtain ⟨v,g,l⟩ := (ok.path x (by omega)).2.2 (by omega)
  obtain ⟨u,w,h,_⟩ := two A (r:=r) cx g e (by rintro rfl;omega) (by omega) hy.le (by omega) miss
  exact no ⟨x,u,w,h⟩

omit [DecidableEq V] in
theorem step (ok : Stage A r a m r f) (pos : 1≤r)
    (no : ¬∃ x y w, Forked A f r a x y w) (lv : Level A f a h)
    (deep : h x=a) (hy : r<f y) (lt : f y<f x) (e : A x y) : f y+1=f x := by
  obtain ⟨q,cx⟩ := (lv x).2.1
  rw [deep] at cx
  rcases pin A ok pos no cx (by omega) hy e with l|⟨i,b,eq⟩
  · exact l
  by_cases l : i=0
  · rw [l,cx.root] at eq;rw [eq] at lt;omega
  have t := cx.rise 0 i (by omega) b
  rw [cx.root,eq] at t;omega

omit [DecidableEq V] in
theorem gap (ok : Stage A r a m r f) (pos : 1≤r)
    (no : ¬∃ x y w, Forked A f r a x y w) (lv : Level A f a h)
    (hx : r<f x) (dx : h x=a) (dy : h y=a) (ge : f x<f y) (e : A x y) : f y≤f x+a := by
  obtain ⟨q,cx⟩ := (lv x).2.1
  rw [dx] at cx
  have many (i) (b : i≤a) (d : h (q i)=a) : f (q i)=f x+i := by
    induction i with
    | zero => rw [cx.root,Nat.add_zero]
    | succ i ih =>
      have l := cx.rise i (i+1) (by omega) b
      have u := cx.link i (by omega)
      have j := ascend A lv u l
      have t := (lv (q i)).1
      have v := ih (by omega) (by omega)
      have l' := step A ok pos no lv d (by omega : r<f (q i)) l u
      omega
  rcases pin A ok pos no cx hx (by omega) e with l|⟨i,b,eq⟩
  · omega
  subst y;have := many i b dy;omega

theorem different {i j : ℕ} (l : i<j) (u : j ≤ i+a) : i % (a+1) ≠ j % (a+1) := by
  intro e
  have b := Nat.mod_add_div i (a+1)
  have c := Nat.mod_add_div j (a+1)
  rcases lt_or_ge (i/(a+1)) (j/(a+1)) with k|k
  · have f := Nat.mul_le_mul_left (a+1) (show i/(a+1)+1 ≤ j/(a+1) from k)
    rw [Nat.mul_succ] at f;omega
  have := Nat.mul_le_mul_left (a+1) k;omega

def tint (f h : V → ℕ) (r a : ℕ) (x : V) :=
  if r<f x then (if h x=a then r+a+f x % (a+1) else r+h x) else f x-1

theorem properTint (ori : ∀ x y,A x y → ¬A y x) (peak : Peak A r a m r f)
    (pos : 1≤r) (arm : 1≤a) (lv : Level A f a h) (no : ¬∃ x y w, Forked A f r a x y w)
    (e : A x y) (px : 0<f x) (py : 0<f y) : tint f h r a x ≠ tint f h r a y := by
  have ne : x≠y := by rintro rfl;exact ori _ _ e e
  have lx := (lv x).1
  have ly := (lv y).1
  have diff : f x≠f y := by
    by_cases l : f x≤r
    · exact peak.1.low _ _ e px l
    exact breakTie A peak le_rfl e ne (by omega)
  intro eq
  by_cases both : r<f x ∧ r<f y
  · unfold tint at eq;rw [if_pos both.1,if_pos both.2] at eq
    by_cases d : h x=a
    · rw [if_pos d] at eq
      have d' : h y=a := by split at eq <;> omega
      rw [if_pos d'] at eq
      rcases lt_or_ge (f x) (f y) with l|l
      · have := different l (gap A peak.1 pos no lv both.1 d d' l e);omega
      have u := step A peak.1 pos no lv d both.2 (by omega) e
      have := different (a:=a) (show f y<f x by omega) (by omega);omega
    rw [if_neg d] at eq
    have u : h x=h y := by split at eq <;> omega
    rcases lt_or_ge (f y) (f x) with l|l
    · have := ascend A lv e l;omega
    have := shallow A lv (forceWalk A peak le_rfl e ne both.1 l) (by omega) ne;omega
  unfold tint at eq;split_ifs at eq <;> omega
#print axioms two
#print axioms pin
#print axioms step
#print axioms gap
#print axioms different
#print axioms properTint
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

set_option maxHeartbeats 5500000 in
theorem branch (ori : ∀ x y, A x y → ¬ A y x) (pos : 4≤r) (arm : 1≤a)
    (budget : r+2*a≤2*m)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, Stage A r a m r f ∧ ∃ x y w, Forked A f r a x y w := by
  obtain ⟨f,peak⟩ := peakAt A ori r a m r le_rfl
  have ok := peak.1
  refine ⟨f,ok,?_⟩
  by_contra no
  let M := Mark f
  let B := univ \ M
  obtain ⟨h,lv⟩ := levels A f a
  let p (x : V) : Fin (2*m+1) :=
    ⟨tint f h r a x,by
      have := (lv x).1
      have := Nat.mod_lt (f x) (show 0<a+1 by omega)
      unfold tint;split_ifs <;> omega⟩
  have proper : ∀ x∈M, ∀ y∈M, (fromRel A).Adj x y → p x≠p y := by
    intro x hx y hy e eq
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    have t := congrArg Fin.val eq
    rcases ((fromRel_adj _ _ _).mp e).2 with l|l
    · exact properTint A ori peak (by omega) arm lv no l u v t
    exact properTint A ori peak (by omega) arm lv no l v u t.symm
  let O := out A M
  let top := fun x => (O x).sup f
  let q := fun x => min r (top x)
  let spill := fun x => inc A (M ∩ pool f (q x)) x
  let exc := fun x => O x ∪ inc A (Rich.Low f (q x)) x
  have cost (x) (hx : x∈B) : 2*(inc A B x).card + (spill x).card + ((exc x).image p).card ≤ 2*m := by
    have z : f x=0 := Nat.eq_zero_of_not_pos fun a => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
    have calc1 : 2*(inc A (pool f (q x)) x).card+bill A f r a (q x) x ≤ 2*m := by
      by_cases emp : (O x).Nonempty
      · obtain ⟨y,hy,h⟩ := (O x).exists_max_image f emp
        have hi := (mem_filter.mp (mem_filter.mp hy).1).2
        have xy := (mem_filter.mp hy).2
        have eq : top x=f y := le_antisymm (Finset.sup_le h) (le_sup hy)
        unfold q;rw [eq]
        rcases lt_or_ge (f y) r with small|big
        · rw [min_eq_right small.le]
          simp only [bill,if_neg small.ne,add_zero];exact ok.fee x y z xy hi small
        rw [min_eq_left big]
        exact enrollAbove A peak le_rfl z y xy big hi
      have total := ok.small x z (by omega)
      have := card_le_card (show inc A (pool f (q x)) x ⊆ inc A univ x from filter_subset_filter _ (subset_univ _))
      have eq : q x=0 := by simp [q,top,not_nonempty_iff_eq_empty.mp emp]
      have h : bill A f r a (q x) x=0 := by simp [bill,eq,show 0≠r by omega]
      omega
    have dis : Disjoint (inc A B x) (spill x) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp a).1).2
        (mem_inter.mp (mem_filter.mp b).1).1
    have sub : inc A B x ∪ spill x ⊆ inc A (pool f (q x)) x := by
      apply union_subset
      · apply filter_subset_filter
        intro v hv
        have u : ¬0<f v := fun a => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
        exact mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩
      exact filter_subset_filter _ inter_subset_right
    have tot := card_le_card sub
    rw [card_union_of_disjoint dis] at tot
    have small (v) (hv : v∈exc x) : 0<f v ∧ f v ≤ top x := by
      rcases mem_union.mp hv with a|a
      · exact ⟨(mem_filter.mp (mem_filter.mp a).1).2,le_sup a⟩
      have b := (mem_filter.mp (mem_filter.mp a).1).2
      dsimp only [q] at b
      omega

    suffices fee : ((exc x).image p).card ≤ bill A f r a (q x) x by omega
    by_cases sm : top x<r
    · have low : top x ≤ bill A f r a (q x) x := by unfold bill q;split <;> omega
      apply le_trans _ low
      apply smallImage
      intro v k
      have := small v k
      dsimp [p,tint];split_ifs <;> omega
    let Y := (exc x).filter fun v => r<f v
    have subY : Y ⊆ out A (High f r) x := by
      intro v hv
      obtain ⟨u,b⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,?_⟩
      rcases mem_union.mp u with e|e
      · exact (mem_filter.mp e).2
      have := (mem_filter.mp (mem_filter.mp e).1).2
      dsimp only [q] at this
      omega
    have size : (Y.image p).card ≤ 2*a+1 := by
      have sub' : (Y.image p).image Fin.val ⊆ Ico r (r+2*a+1) := by
        intro i hi
        obtain ⟨u,k,rfl⟩ := mem_image.mp hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp k
        have b := (mem_filter.mp hv).2
        have := (lv v).1
        have := Nat.mod_lt (f v) (show 0<a+1 by omega)
        apply mem_Ico.mpr
        dsimp [p,tint];split_ifs <;> omega
      have t := card_le_card sub'
      rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at t
      omega
    have part : (exc x).image p ⊆ (Y.image p) ∪ (((exc x) \ Y).image p) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      by_cases h : v∈Y
      · exact mem_union_left _ (mem_image_of_mem _ h)
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hv,h⟩))
    have l : (((exc x) \ Y).image p).card ≤ r := by
      apply smallImage
      intro v hv
      obtain ⟨hv,nv⟩ := mem_sdiff.mp hv
      have : f v ≤ r := le_of_not_gt fun u => nv (mem_filter.mpr ⟨hv,u⟩)
      have := small v hv;dsimp [p,tint];split_ifs <;> omega
    have := (card_le_card part).trans (card_union_le _ _)
    have yl := card_image_le (f:=p) (s:=Y) |>.trans (card_le_card subY)

    have price : (Y.image p).card ≤ charge A (High f r) x a := by
      apply Finset.le_inf'
      intro b hb
      have ba : b≤a := Nat.le_of_lt_succ (mem_range.mp hb)
      let Z := Y.filter fun v => h v<b
      have few : (Z.image p).card ≤ b := by
        have subz : (Z.image p).image Fin.val ⊆ Ico r (r+b) := by
          intro i hi
          obtain ⟨u,k,rfl⟩ := mem_image.mp hi
          obtain ⟨v,hv,rfl⟩ := mem_image.mp k
          obtain ⟨vY,l⟩ := mem_filter.mp hv
          have big := (mem_filter.mp vY).2
          apply mem_Ico.mpr
          dsimp [p,tint];split_ifs <;> omega
        have t := card_le_card subz
        rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at t
        omega
      have join : Y.image p ⊆ Z.image p ∪ (exits A (High f r) x b).image p := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        by_cases l : h v<b
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hv,l⟩))
        apply mem_union_right;apply mem_image_of_mem
        obtain ⟨q,cq⟩ := (lv v).2.1
        refine mem_filter.mpr ⟨subY hv,q,cq.root,fun i hi => cq.link i (by omega),?_,?_⟩
        · intro i hi
          have big := (mem_filter.mp hv).2
          have high : r<f (q i) := by
            by_cases g : i=0
            · rw [g,cq.root];exact big
            have := cq.rise 0 i (by omega) (by omega)
            rw [cq.root] at this;omega
          exact ⟨mem_filter.mpr ⟨mem_univ _,high⟩,by intro e;rw [e] at high;omega⟩
        exact fun i j ij hj eq => (cq.rise i j ij (by omega)).ne (congrArg f eq)
      have h1 := (card_le_card join).trans (card_union_le _ _)
      have h2 := card_image_le (f:=p) (s:=exits A (High f r) x b)
      omega
    rw [show q x=r by unfold q;omega]
    simp only [bill,if_true];omega
  obtain ⟨g,_,pg⟩ := biPaint (fromRel A) (m:=m) (B:=B) (F:=M)
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) (inc A B) spill exc p cost
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact .inr (.inl (mem_filter.mpr ⟨hx,a⟩))
      exact .inl (mem_filter.mpr ⟨hy,a⟩))
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact .inr (.inr (mem_union_left _ (mem_filter.mpr ⟨hy,a⟩)))
      by_cases b : q x < f y
      · exact .inr (.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,.inr b⟩⟩,a⟩))
      exact .inr (.inr (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hy).2,by omega⟩,a⟩))))
    proper
  have all (x) : x ∈ B ∪ M := by by_cases h : x∈M <;> simp [B,h]
  have col : (fromRel A).Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have : 2*m+2 ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega
#print axioms branch
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
-- Descend through the least positive rank leaving enough vertices to finish.
omit [DecidableEq V] in
theorem least {f : V → ℕ} (ok : Stage A r a m s f) (n : ℕ) (y : V) (enough : n<f y) :
    ∃ q : ℕ → V, q n=y ∧ (∀ i, i≤n → 0<f (q i)) ∧
      (∀ i j, i<j → j≤n → f (q i)<f (q j)) ∧ (∀ i, i<n → A (q (i+1)) (q i)) ∧
      ∀ i j, i+1<j → j≤n → A (q j) (q i) → f (q i)<j := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => y,rfl,fun _ _ => enough,by intros;omega,by intros;omega,by intros;omega⟩
  | succ n ih =>
    obtain ⟨v,e,rank⟩ := (ok.path y (by omega)).2.2 (by omega)
    let S := univ.filter fun z => A y z ∧ n<f z
    obtain ⟨w,hw,mn⟩ := S.exists_min_image f ⟨v,mem_filter.mpr ⟨mem_univ _,e,by omega⟩⟩
    have h := mn v (mem_filter.mpr ⟨mem_univ _,e,by omega⟩)
    obtain ⟨a,b⟩ := (mem_filter.mp hw).2
    obtain ⟨p,eq,po,st,ed,sk⟩ := ih w b
    refine ⟨fun j => if j=n+1 then y else p j,if_pos rfl,?_,?_,?_,?_⟩
    · intro i hi;dsimp only; split
      · omega
      exact po _ (by omega)
    · intro i j ij jn
      dsimp only
      rw [if_neg (show i≠n+1 by omega)]
      split
      · by_cases k : i=n
        · rw [k,eq];omega
        have t := st i n (by omega) le_rfl
        rw [eq] at t;omega
      exact st i j ij (by omega)
    · intro i hi
      dsimp only
      rw [if_neg (show i≠n+1 by omega)]
      split
      · rw [show i=n by omega,eq];exact a
      exact ed i (by omega)
    intro i j gap lim
    dsimp only
    rw [if_neg (show i≠n+1 by omega)]
    split
    next l =>
      intro g
      have t := st i n (by omega) le_rfl
      rw [eq] at t
      by_contra! big
      exact t.not_ge (mn _ (mem_filter.mpr ⟨mem_univ _,g,by omega⟩))
    exact sk _ _ gap (by omega)


structure Frame (f : V → ℕ) (r : Fin c) (a : ℕ) (p : Fin c → V) (w : V) : Prop where
  inj : Function.Injective p
  sep : ∀ i, p i ≠ w
  path : ∀ i j, i.val+1=j.val → A (p j) (p i)
  br : A (p r) w
  wp : r.val ≤ f w
  positive : ∀ i, 0 < f (p i)
  strict : ∀ i j, i.val < j.val → f (p i) < f (p j)
  limit : ∀ i, i.val<r.val → A (p i) w → f (p i) ≤ r.val
  back : ∀ i j, i.val<r.val → i.val+a<j.val → A (p i) (p j) → f (p i) ≤ r.val
  cap : ∀ i, i.val<r.val → r.val<f (p i) → (out A (High f r.val) (p i)).card≤a
  skip : ∀ i j, i.val+1<j.val → j.val<r.val → A (p j) (p i) → f (p i)<j.val
  wall : ∀ i, i.val+1<r.val → A (p r) (p i) → f (p i)<r.val

set_option maxHeartbeats 4300000 in
omit [DecidableEq V] in
theorem select (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (r : Fin c) (ok : Stage A r.val a m r.val f) (size : r.val+a+1=c) (pos : 4≤r.val) (arm : 1≤a)
    (ex : ∃ x y w, Forked A f r.val a x y w) :
    ∃ p w, Frame A f r a p w := by
  let S := univ.filter fun y => ∃ x w, Forked A f r.val a x y w
  obtain ⟨x₀,y₀,w₀,h₀⟩ := ex
  obtain ⟨y,hy,mn⟩ := S.exists_min_image f ⟨y₀,mem_filter.mpr ⟨mem_univ _,x₀,w₀,h₀⟩⟩
  obtain ⟨x,w,⟨xy,xw,yw,ry,fw,fx⟩,px,b,cb,miss⟩ := (mem_filter.mp hy).2
  have min' (u v z) (g : Forked A f r.val a u v z) : f y≤f v :=
    mn v (mem_filter.mpr ⟨mem_univ _,u,z,g⟩)
  let n := r.val-1
  have N : n+1=r.val := by unfold n;omega
  obtain ⟨q,qy,qr,st,qe,sk⟩ := least A ok n y (by omega)
  let p (i : Fin c) := if i.val<r.val then q i.val else b (i.val-r.val)
  have er : p r=x := by simp [p,cb.root]
  have low (i : Fin c) (l : i.val<r.val) : p i=q i.val := if_pos l
  have high (i : Fin c) (l : r.val ≤ i.val) : p i=b (i.val-r.val) := if_neg (by omega)
  have diff (i : Fin c) (l : i.val<n) : f (p i)<f y := by
    rw [low i (by omega),← qy]
    exact st i.val n l le_rfl
  have up (i : Fin c) (l : i.val<r.val) : 0 < f (p i) ∧ f (p i) ≤ f y := by
    by_cases h : i.val=n
    · rw [low i l,h,qy];omega
    exact ⟨by rw [low i l];exact qr _ (by omega),(diff i (by omega)).le⟩
  have upper (i : Fin c) (l : r.val ≤ i.val) : f x≤f (p i) := by
    by_cases h : i=r
    · rw [h,er]
    have t := cb.rise 0 (i.val-r.val) (by omega) (by omega)
    rw [cb.root,← high i l] at t;omega
  have sep (i : Fin c) : p i ≠ w := by
    by_cases l : i.val<r.val
    · by_cases g : i.val=n
      · rw [low i l,g,qy];exact yw
      have := diff i (by omega)
      intro e;rw [e] at this;omega
    rw [high i (by omega)];exact miss _ (by omega)
  have path (i j : Fin c) (l : i.val+1=j.val) : A (p j) (p i) := by
    by_cases g : j=r
    · subst j;rw [er,low i (by omega),show i.val=n by omega,qy];exact xy
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u,← l]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega),show j.val-r.val=i.val-r.val+1 by omega]
    exact cb.link _ (by omega)
  have strict (i j : Fin c) (lt : i.val<j.val) : f (p i)<f (p j) := by
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u];exact st _ _ lt (by omega)
    by_cases v : i.val<r.val
    · have := up i v;have := upper j (by omega);omega
    rw [high i (by omega),high j (by omega)]
    exact cb.rise _ _ (by omega) (by omega)
  have inj : Function.Injective p := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((strict _ _ h).ne (congrArg f eq))
    · exact Fin.ext h
    exact False.elim ((strict _ _ h).ne (congrArg f eq.symm))
  let d (i : Fin c) (l : ℕ) : Fin c := ⟨min (i.val+l) (c-1),by omega⟩
  have dv (i : Fin c) (u : i.val<r.val) (l) (b : l≤a) : (d i l).val=i.val+l := by dsimp [d];omega
  have short (i : Fin c) (u : i.val<r.val) (big : r.val<f (p i)) :
      ∃ v, f v+1=f (p i) ∧ ∀ z, A (p i) z → r.val<f z →
        z=v ∨ ∃ j∈Icc 2 a, p (d i j)=z := by
    obtain ⟨v,g,k⟩ := (ok.path (p i) (by omega)).2.2 (by omega)
    have cy : Chain A f a (p i) (p ∘ d i) := by
      refine ⟨congrArg p (Fin.ext (by rw [dv i u 0 (by omega),Nat.add_zero])),?_,?_⟩
      · intro l hl;apply path;rw [dv i u l hl.le,dv i u _ hl];omega
      intro l j lj hj;apply strict;rw [dv i u l (by omega),dv i u _ hj];omega
    refine ⟨v,k,?_⟩
    intro z e hz
    by_cases h : z=v
    · exact .inl h
    right;by_contra no
    have avoids (j) (hj : j≤a) : (p ∘ d i) j≠z := by
      intro eq
      by_cases h : 2≤j
      · exact no ⟨j,mem_Icc.mpr ⟨h,hj⟩,eq⟩
      have st : A z (p i) := by
        rw [← eq] at e ⊢
        by_cases l : j=0
        · rw [l,cy.root] at e ⊢;exact e
        exact path _ _ (by rw [dv i u _ hj];omega)
      exact ori _ _ e st
    obtain ⟨l,j,t,lt⟩ := two A (r:=r.val) cy g e (Ne.symm h) (by omega) hz.le (by omega) avoids
    have := min' _ _ _ t;have := up i u;omega
  refine ⟨p,w,inj,sep,path,by rw [er];exact xw,by omega,?_,strict,?_,?_,?_,?_,?_⟩
  · intro i
    rcases lt_or_ge i.val r.val with h|h
    · exact (up i h).1
    have := upper i h;omega
  · intro i u e
    by_contra! big
    obtain ⟨v,l,t⟩ := short i u big
    have := up i u
    rcases t w e (by omega) with k|⟨j,_,g⟩
    · rw [← k] at l;omega
    exact sep _ g
  · intro i j u far e
    by_contra! big
    obtain ⟨v,l,t⟩ := short i u big
    have := strict i j (by omega)
    rcases t _ e (by omega) with k|⟨j',h,g⟩
    · rw [← k] at l;omega
    have z := dv i u _ (mem_Icc.mp h).2
    rw [inj g] at z;have := mem_Icc.mp h;omega
  · intro i u big
    obtain ⟨v,l,t⟩ := short i u big
    have sub : out A (High f r.val) (p i) ⊆ insert v ((Icc 2 a).image (p ∘ d i)) := by
      intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      rcases t _ b (mem_filter.mp a).2 with g|⟨j,h,k⟩
      · exact mem_insert.mpr (.inl g)
      exact mem_insert_of_mem (mem_image.mpr ⟨j,h,k⟩)
    have h := (card_le_card sub).trans (card_insert_le _ _)
    have k := card_image_le (s:=Icc 2 a) (f:=p ∘ d i)
    rw [Nat.card_Icc] at k;omega
  · intro i j gap l e
    rw [low i (by omega)] at e ⊢
    rw [low j l] at e
    exact sk _ _ gap (by omega) e
  intro i gap e
  by_contra! big
  have h := diff i (by omega)
  rw [er] at e
  exact h.not_ge (min' x (p i) w ⟨⟨e,xw,sep i,big,by omega,.inr (by omega)⟩,px,b,cb,miss⟩)
#print axioms least
#print axioms select
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A r.val a m r.val f)
  (size : r.val+a+1=c) (tr : Frame A f r a p w) (budget : c+d=m+1)
  (arm : 2≤a) (big : 4≤r.val)

theorem external (v : V) (B : Finset V) (cost : ℕ)
    (cnt : 2*m+1 ≤ 2*(inc A (pool f t) v).card+cost)
    (bd : 2*(inc A (pool f t) v ∩ B).card+cost ≤ 2*c+2*n)
    (bud : c+d=m+1) : d ≤ (inc A univ v \ B).card+n := by
  have := card_le_card (show inc A (pool f t) v \ B ⊆ inc A univ v \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have := card_sdiff_add_card_inter (inc A (pool f t) v) B
  omega

include tr in
omit [DecidableEq V] in
theorem rankInj : Function.Injective (f ∘ p) := by
  intro i j eq
  rcases lt_trichotomy i.val j.val with b|b|b
  · exact False.elim ((tr.strict i j b).ne eq)
  · exact Fin.ext b
  exact False.elim ((tr.strict j i b).ne eq.symm)

theorem width (D : Finset (Fin c)) (l h : ℕ) (bd : ∀ i∈D, l ≤ i.val ∧ i.val<h) :
    D.card ≤ h-l := by
  have sub : D.image Fin.val ⊆ Ico l h := by
    intro v hv
    obtain ⟨i,u,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr (bd i u)
  have := card_le_card sub
  rwa [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at this

include tr in
omit [DecidableEq V] in
theorem splitRank (D : Finset (Fin c)) (s t l h : ℕ) (bound : ∀ i∈D, t<f (p i))
    (hi : ∀ i∈D, s<f (p i) → l ≤ i.val ∧ i.val<h) : D.card ≤ (s-t)+(h-l) := by
  let L := D.filter fun i => f (p i) ≤ s
  have lc : L.card ≤ s-t := by
    have sub : L.image (f ∘ p) ⊆ Ioc t s := by
      intro v hv
      obtain ⟨i,u,rfl⟩ := mem_image.mp hv
      have b := mem_filter.mp u
      exact mem_Ioc.mpr ⟨bound i b.1,b.2⟩
    have := card_le_card sub
    rwa [card_image_of_injective _ (rankInj A tr),Nat.card_Ioc] at this
  have hc : (D \ L).card ≤ h-l := by
    apply width
    intro i u
    obtain ⟨g,b⟩ := mem_sdiff.mp u
    exact hi i g (lt_of_not_ge fun z => b (mem_filter.mpr ⟨g,z⟩))
  have := card_sdiff_add_card_eq_card (show L ⊆ D from filter_subset _ _);omega

include ori ok tr size budget big in
theorem tip (loss : 2*a+1 ≤ r.val+2*n) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+n := by
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe w (by have := tr.wp;omega)
  let B := insert w (univ.image p)
  let J := inc A (pool f t) w ∩ B
  let D := univ.filter fun i => p i∈J
  have sub : J ⊆ D.image p := by
    intro v hv
    obtain ⟨u,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · subst v;have g := (mem_filter.mp u).2;exact False.elim (ori _ _ g g)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have dc : D.card ≤ (r.val-t)+(c-r.val) := by
    apply splitRank A tr
    · intro i hi
      have pl := (mem_filter.mp (mem_inter.mp (mem_filter.mp hi).2).1).1
      exact (mem_filter.mp pl).2.resolve_left (tr.positive i).ne'
    intro i hi big
    have e := (mem_filter.mp (mem_inter.mp (mem_filter.mp hi).2).1).2
    exact ⟨le_of_not_gt fun z => big.not_ge (tr.limit i z e),i.isLt⟩
  have bound : J.card ≤ D.card := (card_le_card sub).trans card_image_le
  apply external A _ B _ cnt _ budget
  change 2*J.card+bill A f r.val a t w ≤ 2*c+2*n
  unfold bill;split <;> omega
#print axioms external
#print axioms rankInj
#print axioms width
#print axioms splitRank
#print axioms tip
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A r.val a m r.val f)
  (size : r.val+a+1=c) (tr : Frame A f r a p w) (budget : c+d=m+1)
  (arm : 2≤a) (big : 4≤r.val)

def Lower (i r a n : ℕ) : Prop :=
  (i-1)+min (i-1) (a-1)+2 ≤ r+2*n ∧ 2*min (i-1) (a-1)+a+2 ≤ r+2*n

set_option maxHeartbeats 4000000 in
include ori ok size tr budget arm in
theorem regular (i : Fin c) (ir : i.val<r.val) (loss : Lower i.val r.val a n) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+n := by
  let H := f (p i)
  have hi : 0<H := tr.positive i
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe _ hi
  change t<H at lt
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => H<j.val ∧ j.val<r.val
  let U := univ.filter fun j : Fin c => r.val<j.val
  let P := if H<r.val then insert (p r) (K.image p) else ∅
  let b : Fin c := ⟨i.val+1,by omega⟩
  have bv : b.val=i.val+1 := rfl

  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) ∧ f (p j)<H ∧
      (r.val<f (p j) → i.val-a ≤ j.val) := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    refine ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j).ne',tr.strict _ _ ji,?_⟩
    intro h;by_contra! small
    exact h.not_ge (tr.back j i (by omega) (by omega) e)
  have di : D.card ≤ i.val-1 := by
    have := width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have dc : D.card ≤ (r.val-t)+min (i.val-1) (a-1) := by
    have b := splitRank A tr D r.val t (i.val-a) (i.val-1)
      (fun j h => (what j h).2.1) (fun j h g => ⟨(what j h).2.2.2 g,(what j h).1⟩)
    omega
  have uc : U.card ≤ a := by
    have := width U (r.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
    omega
  have kc : K.card ≤ r.val-H-1 := by
    have sub : K.image Fin.val ⊆ Ioo H r.val := by
      intro v hv
      obtain ⟨j,a,rfl⟩ := mem_image.mp hv
      exact mem_Ioo.mpr (mem_filter.mp a).2
    have := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ioo] at this
    omega
  have sub : J ⊆ insert w (insert (p b) (D.image p ∪ P ∪ U.image p)) := by
    intro v hv
    obtain ⟨a,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · exact mem_insert.mpr (.inl e)
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    apply mem_insert_of_mem
    have g := (mem_filter.mp a).2
    by_cases jb : j=b
    · exact mem_insert.mpr (.inl (congrArg p jb))
    apply mem_insert_of_mem
    by_cases upper : r.val<j.val
    · exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,upper⟩))
    apply mem_union_left
    by_cases ji : j.val < i.val
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,ji,hv⟩))
    have gap : i.val+1<j.val := by
      have h : i≠j := by rintro rfl;exact ori _ _ g g
      omega
    apply mem_union_right
    by_cases jr : j=r
    · subst j
      have hr : H<r.val := tr.wall _ gap g
      unfold P;rw [if_pos hr];exact mem_insert_self _ _
    have hj : H<j.val := tr.skip _ _ gap (by omega) g
    unfold P;rw [if_pos (show H<r.val by omega)]
    exact mem_insert_of_mem (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hj,by omega⟩))
  have total : J.card ≤ D.card+P.card+U.card+2 := by
    have e := (card_le_card sub).trans (card_insert_le _ _)
    have h := card_insert_le (p b) (D.image p ∪ P ∪ U.image p)
    have hu := card_union_le (D.image p ∪ P) (U.image p)
    have ku := card_image_le (f:=p) (s:=U)
    have j := card_union_le (D.image p) P
    have k := card_image_le (f:=p) (s:=D)
    omega

  apply external A _ B _ cnt _ budget
  change 2*J.card+bill A f r.val a t (p i) ≤ 2*c+2*n
  by_cases low : H<r.val
  · have pc : P.card ≤ K.card+1 := by
      unfold P;rw [if_pos low]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have lc := splitRank A tr D (H-1) t 0 0 (fun j h => (what j h).2.1)
      (by intro j h high;have := (what j h).2.2.1;omega)
    unfold bill;split <;> omega
  have pc : P.card=0 := by simp [P,low]
  unfold Lower at loss
  unfold bill;split
  · have cap := tr.cap i ir (by change r.val<H;omega)
    omega
  omega
#print axioms regular
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A r.val a m r.val f)
  (size : r.val+a+1=c) (tr : Frame A f r a p w) (budget : c+d=m+1)
  (arm : 2≤a) (big : 4≤r.val)
def Upper (i r a n : ℕ) : Prop :=
  let e := if i=r then 0 else 1
  r+a+2*e ≤ i+4+2*n ∧ r+4*a+2*e ≤ 2*i+3+2*n

set_option maxHeartbeats 3500000 in
include ori ok size tr budget arm big in
theorem upperBound (i : Fin c) (ir : r.val ≤ i.val)
    (plain : r.val+a+2*(if i.val=r.val then 0 else 1) ≤ i.val+4+2*n)
    (high : r.val+2*a+2*(if i.val=r.val then 0 else 1)+
      min (2*a+1) (charge A (High f r.val) (p i) a) ≤ 2*i.val+4+2*n) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+n := by
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe _ (tr.positive i)
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => i.val < j.val
  let W := if i.val=r.val then (∅ : Finset V) else {w}
  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) ∧
      (r.val<f (p j) → i.val-a ≤ j.val) := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    refine ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j).ne',?_⟩
    intro h;by_contra! small
    exact h.not_ge (tr.back j i (by omega) (by omega) e)
  have di : D.card ≤ i.val-1 := by
    have := width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have dc : D.card ≤ (r.val-t)+(a-1) := by
    have b := splitRank A tr D r.val t (i.val-a) (i.val-1)
      (fun j h => (what j h).2.1) (fun j h g => ⟨(what j h).2.2 g,(what j h).1⟩)
    omega
  have kc : K.card ≤ c-(i.val+1) :=
    width K (i.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
  have sub : J ⊆ W ∪ (D.image p ∪ K.image p) := by
    intro v hv
    obtain ⟨l,b⟩ := mem_inter.mp hv
    have e := (mem_filter.mp l).2
    rcases mem_insert.mp b with ew|k
    · subst v;apply mem_union_left;unfold W;split
      next eq =>
        rw [Fin.ext eq] at e
        exact False.elim (ori _ _ tr.br e)
      exact mem_singleton_self _
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    apply mem_union_right
    rcases lt_trichotomy j.val i.val with h|h|h
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h,hv⟩))
    · rw [Fin.ext h] at e;exact False.elim (ori _ _ e e)
    exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h⟩))
  have bound : J.card ≤ W.card+D.card+K.card := by
    have u := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le (D.image p) (K.image p)
    have := card_image_le (f:=p) (s:=D)
    have := card_image_le (f:=p) (s:=K)
    omega
  apply external A _ B _ cnt _ budget
  change 2*J.card+bill A f r.val a t (p i) ≤ 2*c+2*n
  have wc : W.card=(if i.val=r.val then 0 else 1) := by unfold W;split <;> simp
  unfold bill;split <;> omega

include ori ok size tr budget arm big in
theorem above (i : Fin c) (ir : r.val ≤ i.val) (loss : Upper i.val r.val a n) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+n := by
  unfold Upper at loss;dsimp only at loss
  exact upperBound A ori ok size tr budget arm big i ir loss.1 (by omega)

include ori ok size tr budget arm big in
theorem missing (i : Fin c) (ir : r.val ≤ i.val)
    (plain : r.val+a+2*(if i.val=r.val then 0 else 1) ≤ i.val+4+2*n)
    (bad : (inc A univ (p i) \ insert w (univ.image p)).card+n<d)
    (b : ℕ) (ba : b≤a) :
    2*i.val+5+2*n ≤ r.val+2*a+2*(if i.val=r.val then 0 else 1)+b+
      (exits A (High f r.val) (p i) b).card := by
  have hh := chargeAt A (High f r.val) (p i) ba
  by_contra! sm
  exact bad.not_ge (upperBound A ori ok size tr budget arm big i ir plain (by omega))

include ori ok size tr budget arm big in
theorem missingSource (i : Fin c) (top : i.val+1=c)
    (bad : (inc A univ (p i) \ insert w (univ.image p)).card+n<d)
    (b : ℕ) (ba : b≤a) :
    r.val+3+2*n ≤ b+(exits A (High f r.val) (p i) b).card := by
  have := missing A ori ok size tr budget arm big i (by omega) (by split <;> omega) bad b ba
  split at this <;> omega
#print axioms upperBound
#print axioms above
#print axioms missing
#print axioms missingSource
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

def Permit (r : Fin c) (a : ℕ) (v : Wide.Base c) (n : ℕ) : Prop :=
  match v with
  | .inl i => if i.val<r.val then Lower i.val r.val a n else Upper i.val r.val a n
  | .inr _ => 2*a+1 ≤ r.val+2*n

def Schedule (r : Fin c) (a g : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  ∃ L : Fin d → ℕ, (∀ z, Permit r a (u z) (g+L z)) ∧
    ∀ z, L z ≤ (univ.filter fun j => L j<L z).card

omit [Fintype V] [DecidableEq V] in
theorem matchLists (F : Fin d → Finset V) (L : Fin d → ℕ)
    (avail : ∀ z, d ≤ (F z).card+L z)
    (enough : ∀ z, L z ≤ (univ.filter fun j => L j<L z).card) :
    ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ F z := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro J
  by_cases a : J.Nonempty
  · obtain ⟨z,hz,mn⟩ := J.exists_min_image L a
    have sub : (univ.filter fun j => L j<L z) ⊆ univ \ J := by
      intro j h
      exact mem_sdiff.mpr ⟨mem_univ _,fun t => (mem_filter.mp h).2.not_ge (mn j t)⟩
    have h := (enough z).trans (card_le_card sub)
    have p : (F z).card ≤ (J.biUnion F).card := card_le_card (subset_biUnion_of_mem F hz)
    have := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at this
    have := avail z;omega
  simp [not_nonempty_iff_eq_empty.mp a]

set_option maxHeartbeats 2000000 in
theorem fit (ori : ∀ x y, A x y → ¬ A y x) (r : Fin c) (big : 4≤r.val)
    (arm : 2≤a) (size : r.val+a+1=c) (g : ℕ) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (good : Schedule r a g u) : Trio.FitsHere A r u := by
  let m := c+(d+g)-1
  have budget : c+(d+g)=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+d+g) by omega]
  obtain ⟨f,ok,ex⟩ := branch A ori big (by omega : 1≤a) (by omega) ch
  obtain ⟨p,w,tr⟩ := select A ori r ok size big (by omega) ex
  let F (z) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  obtain ⟨L,win,cert⟩ := good
  have avail (z) : d ≤ (F z).card+L z := by
    have h := win z
    suffices l : d+g ≤ (F z).card+(g+L z) by omega
    unfold F
    cases eq : u z with
    | inl i =>
      rw [eq] at h
      simp only [Permit] at h
      simp only [Sum.elim_inl]
      split at h
      next ir => exact regular A ori ok size tr budget arm i ir h
      next ir => exact above A ori ok size tr budget arm big i (by omega) h
    | inr j =>
      rw [eq] at h
      exact tip A ori ok size tr budget big h
  obtain ⟨l,li,le⟩ := matchLists F L avail cert
  exact ⟨p,w,l,tr.inj,tr.sep,tr.path,tr.br,li,fun z => by simpa only [F,mem_sdiff,mem_insert,mem_image,mem_filter] using (le z)⟩

theorem uniform (r : Fin c) (_big : 4≤r.val) (arm : 2≤a) (size : r.val+a+1=c)
    (b : a≤2*n+1) (l : 3*a≤r.val+2*n) (h : 4*a≤r.val+3+2*n) (v : Wide.Base c) :
    Permit r a v n := by
  rcases v with i|j
  · simp only [Permit,Lower,Upper];split_ifs <;> omega
  simp only [Permit];omega

theorem slack (ori : ∀ x y, A x y → ¬ A y x) (r : Fin c) (big : 4≤r.val)
    (arm : 2≤a) (size : r.val+a+1=c)
    (b : a≤2*n+1) (l : 3*a≤r.val+2*n) (h : 4*a≤r.val+3+2*n)
    (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d+n) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Trio.FitsHere A r u := by
  apply fit A ori r big arm size n u chi
  exact ⟨fun _ => 0,fun z => uniform r big arm size b l h _,fun _ => Nat.zero_le _⟩

theorem supported (ori : ∀ x y, A x y → ¬ A y x) (r : Fin c) (big : 4≤r.val)
    (arm : 2≤a) (size : r.val+a+1=c)
    (b : a≤2*n+1) (l : 3*a≤r.val+2*n) (h : 4*a≤r.val+3+2*n)
    (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (enough : ∃ S : Finset (Fin d), n≤S.card ∧ ∀ z∈S, Permit r a (u z) 0) :
    Trio.FitsHere A r u := by
  obtain ⟨S,sz,good⟩ := enough
  apply fit A ori r big arm size 0 u chi
  let L (z) := if z∈S then 0 else n
  refine ⟨L,?_,?_⟩
  · intro z
    simp only [L,zero_add];split
    next hz => exact good z hz
    exact uniform r big arm size b l h _
  intro z
  by_cases k : L z=0
  · omega
  have eq : L z=n := by unfold L at k ⊢;split_ifs at * <;> omega
  rw [eq]
  apply sz.trans
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,by unfold L;rw [if_pos hj];omega⟩
#print axioms matchLists
#print axioms fit
#print axioms uniform
#print axioms slack
#print axioms supported
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}


theorem occupied (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+3=c ∨ (r.val+4=c ∧ 7≤r.val))
    (hit : ∃ z j, u z=Sum.inl j ∧ j.val+1=c) : Trio.FitsHere A r u := by
  obtain ⟨z,j,eq,h⟩ := hit
  let a := c-r.val-1
  have sz : r.val+a+1=c := by unfold a;omega
  apply supported A ori r rr (by omega : 2≤a) sz (n:=1) (by omega) (by omega) (by omega) u chi
  refine ⟨{z},by simp,?_⟩
  intro i hi
  rw [mem_singleton.mp hi,eq]
  simp only [Permit,Upper];split_ifs <;> omega

-- Reinterpret the old source as the first attached leaf.
set_option maxHeartbeats 2000000 in
theorem trim (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+1<c)
    (solve : ∀ (n : ℕ), c=n+1 → ∀ (R : Fin n), R.val=r.val → ∀ (v : Fin (d+1) → Wide.Base n),
      ((2*(n+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber → Trio.FitsHere A R v)
    (empty : ∀ z j, u z=Sum.inl j → j.val+1≠c) : Trio.FitsHere A r u := by
  let n := c-1
  have eq : c=n+1 := by unfold n;omega
  let top : Fin n := ⟨n-1,by omega⟩
  let R : Fin n := ⟨r.val,by omega⟩
  let crop (x : Wide.Base c) : Wide.Base n := Sum.elim
    (fun i => Sum.inl (if a : i.val<n then (⟨i.val,a⟩ : Fin n) else top)) Sum.inr x
  let v : Fin (d+1) → Wide.Base n := Fin.cons (Sum.inl top) (crop ∘ u)
  have ch : ((2*(n+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show n+(d+1)=c+d by omega]
  obtain ⟨p,w,l,pi,sep,path,br,li,le⟩ := solve n eq R rfl v ch
  let q (i : Fin c) : V := if a : i.val<n then p ⟨i.val,a⟩ else l 0
  have dis (j i) : l j ≠ p i := by
    intro e
    exact (mem_sdiff.mp (le j)).2 (e.symm ▸ mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))
  have dw (j) : l j ≠ w := by
    intro e
    exact (mem_sdiff.mp (le j)).2 (e.symm ▸ mem_insert_self _ _)
  have qi : Function.Injective q := by
    intro i j e
    unfold q at e
    split_ifs at e
    · exact Fin.ext (congrArg (@Fin.val n) (pi e))
    · exact False.elim (dis _ _ e.symm)
    · exact False.elim (dis _ _ e)
    apply Fin.ext;omega
  refine ⟨q,w,fun z => l z.succ,qi,?_,?_,?_,li.comp (Fin.succ_injective d),?_⟩
  · intro i;unfold q;split
    · exact sep _
    exact dw _
  · intro i j ij
    unfold q;rw [dif_pos (show i.val<n by omega)]
    split
    · exact path _ _ ij
    have a := (mem_filter.mp (mem_sdiff.mp (le 0)).1).2
    simp only [v,Fin.cons_zero,Sum.elim_inl] at a
    rw [show (⟨i.val,by omega⟩ : Fin n)=top by apply Fin.ext;dsimp [top];omega]
    exact a
  · unfold q;rw [dif_pos (show r.val<n by omega)];exact br
  intro z
  obtain ⟨a,na⟩ := mem_sdiff.mp (le z.succ)
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · have ge : Sum.elim p (fun _ => w) (v z.succ)=Sum.elim q (fun _ => w) (u z) := by
      simp only [v,Fin.cons_succ,Function.comp_apply]
      cases e : u z with
      | inl j =>
        have h := empty z j e
        simp [crop,q,show j.val<n by omega]
      | inr y => rfl
    rw [← ge];exact a
  intro bad
  rcases mem_insert.mp bad with e|e
  · exact dw _ e
  obtain ⟨i,_,e⟩ := mem_image.mp e
  unfold q at e
  split at e
  · exact dis _ _ e.symm
  exact (Fin.succ_ne_zero z) (li e.symm)
#print axioms trim

theorem shortArm (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+3=c) : Trio.FitsHere A r u := by
  by_cases hit : ∃ z j, u z=Sum.inl j ∧ j.val+1=c
  · exact occupied A ori r rr u chi (.inl more) hit
  exact Chord.again A ori r rr u chi more (fun z j eq h => hit ⟨z,j,eq,h⟩)
theorem nextArm (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+4=c) (mode : 7≤r.val ∨ ∀ z j, u z=Sum.inl j → j.val+1≠c) :
    Trio.FitsHere A r u := by
  by_cases hit : ∃ z j, u z=Sum.inl j ∧ j.val+1=c
  · apply occupied A ori r rr u chi _ hit
    right;refine ⟨more,?_⟩
    rcases mode with b|b
    · exact b
    obtain ⟨z,j,eq,h⟩ := hit
    exact False.elim (b z j eq h)
  exact trim A r u chi (by omega)
    (fun n hn R he v h => shortArm A ori R (by omega) v h (by omega))
    (fun z j eq h => hit ⟨z,j,eq,h⟩)
#print axioms occupied
#print axioms shortArm
#print axioms nextArm
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
variable {c d : ℕ}

def eligible (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  r.val=3 ∨ c≤r.val+3 ∨
  (r.val+4=c ∧ (7≤r.val ∨ ∀ z j, u z=Sum.inl j → j.val+1≠c)) ∨
  (r.val+5=c ∧ 7≤r.val ∧ ∀ z j, u z=Sum.inl j → j.val+1≠c) ∨
  (∃ a, 2≤a ∧ r.val+a+1=c ∧ Schedule r a 0 u)

theorem exactFit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : eligible r u) : Trio.FitsHere A r u := by
  by_cases old : Chord.eligible r u
  · exact Chord.fit A ori r big u chi old
  have hi : 4≤r.val ∧ r.val+3≤c := by unfold Chord.eligible at old;omega
  rcases covered with h|h|⟨e,h⟩|⟨e,h,emp⟩|⟨a,arm,sz,h⟩
  · omega
  · exact shortArm A ori r hi.1 u chi (by omega)
  · exact nextArm A ori r hi.1 u chi e h
  · exact trim A r u chi (by omega)
      (fun n hn R he v ch => nextArm A ori R (by omega) v ch (by omega) (.inl (by omega))) emp
  exact fit A ori r hi.1 arm sz 0 u chi h
#print axioms exactFit
def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    3≤r.val ∧ eligible r u ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,rr,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(c+d)=2*k-2 by omega];exact chi
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := exactFit E.Adj ori r rr u ch covered
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ insert w (univ.image p) := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embed
#print axioms embedDual

theorem reduce (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Arm.Shape 0 T → ¬ Arm.Shape 0 (rev T) →
      ¬ Arm.Mixed T → ¬ Arm.Mixed (rev T) →
      ¬ Relay.Mixed T → ¬ Relay.Mixed (rev T) →
      ¬ Drift.Covered T → ¬ Drift.Covered (rev T) →
      ¬ Crook.Covered T → ¬ Crook.Covered (rev T) →
      ¬ Bridge.Covered T → ¬ Bridge.Covered (rev T) →
      ¬ Sieve.Shape 0 T → ¬ Sieve.Shape 0 (rev T) →
      ¬ Trio.Shape T → ¬ Trio.Shape (rev T) →
      ¬ Chord.Shape T → ¬ Chord.Shape (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Chord.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt x y


#print axioms reduce
end BurrP1.Twin.Spine.Ascent
