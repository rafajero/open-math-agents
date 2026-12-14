import Trio
namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
def feeAt (t : ℕ) := if t<3 then t else t+1
def Safe (m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0<f x → ∃ t ≤ s, t < f x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+feeAt t

structure Stage (m s : ℕ) (f : V → ℕ) : Prop where
  path : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f
  safe : Safe A m s f
  low : ∀ x y, A x y → 0 < f x → f x ≤ s → f x ≠ f y
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x y, f x = 0 → A x y → 0 < f y → f y < s →
    2*(inc A (pool f (f y)) x).card + feeAt (f y) ≤ 2*m

omit [DecidableEq V] in
theorem Stage.grow {f g : V → ℕ} (old : Stage A m s f) (up : Wide.Rise s f g)
    (path : Valid (Thirteen.flip A) univ (fun _ => 0) 0 g)
    (fresh : ∀ x, f x=0 → 0 < g x → 2*m+1 ≤ 2*(inc A (pool f s) x).card+feeAt s) :
    Stage A m s g := by
  refine ⟨path,?_,?_,?_,?_⟩
  · intro x px
    obtain ⟨t,ts,lt,cnt⟩ : ∃ t ≤ s, t < g x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+feeAt t := by
      by_cases h : f x = 0
      · exact ⟨s,le_rfl,by have := up x;omega,fresh _ h px⟩
      obtain ⟨t,b,u,a⟩ := old.safe x (by omega)
      exact ⟨t,b,by have := up x;omega,a⟩
    have sub : inc A (pool f t) x ⊆ inc A (pool g t) x := filter_subset_filter _ (up.keep ts)
    exact ⟨t,ts,lt,by have := card_le_card sub;omega⟩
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

def Peak (m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A m s f ∧ ∀ g, Stage A m s g → (∑ x, g x) ≤ ∑ x, f x

theorem enroll {f : V → ℕ} (peak : Peak A m s f) {x : V} (z : f x=0)
    (arc : 0 < s → ∃ y, A x y ∧ f y=s) :
    2*(inc A (pool f s) x).card+feeAt s ≤ 2*m := by
  by_contra! big
  let g := fun v => if v=x then s+1 else f v
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    · subst v;omega
    exact .inl rfl
  have ok : Stage A m s g := by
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
    intro v h a
    by_cases e : v=x
    · subst v;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)
theorem enrollAbove {f : V → ℕ} (peak : Peak A m s f) {x : V} (z : f x=0)
    (y : V) (xy : A x y) (hi : s ≤ f y) (pos : 0 < f y) :
    2*(inc A (pool f s) x).card+feeAt s ≤ 2*m := by
  by_contra! big
  let g := fun v => if v=x then f y+1 else f v
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    · subst v;omega
    exact .inl rfl
  have ok : Stage A m s g := by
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
    intro v h a
    by_cases e : v=x
    · subst v;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)

theorem breakTie {f : V → ℕ} (peak : Peak A m s f) {x y : V}
    (xy : A x y) (ne : x ≠ y) (rank : s < f x) (eq : f x=f y) : False := by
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
  have ny : ¬R y := fun u => ((grows y u).resolve_left ne.symm).ne eq
  let g := fun v => if R v then f v+1 else f v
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
  have ok : Stage A m s g := by
    apply Stage.grow A peak.1 up
    · intro v hv
      refine ⟨mem_univ _,by omega,fun b => ?_⟩
      by_cases e : v=x
      · subst v;exact ⟨y,xy,by simp [g,rx,ny,eq]⟩
      by_cases u : R v
      · obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
        have := st.2.2
        exact ⟨w,st.1,by simp only [g,if_pos u,if_pos (show R w from k)];omega⟩
      have val : g v = f v := if_neg u
      obtain ⟨w,p,q⟩ := (peak.1.path v (by omega)).2.2 (by omega)
      have nw : ¬R w := fun k => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,by omega,q⟩))
      exact ⟨w,p,by rw [val,show g w=f w from if_neg nw,q]⟩
    intro v z a
    have nv : ¬ R v := fun k => by have := above v k;omega
    rw [show g v=f v from if_neg nv] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,rx]⟩
  exact strict.not_ge (peak.2 g ok)

theorem advance (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (peak : Peak A m s f) : Stage A m (s+1) f := by
  have old := peak.1
  refine ⟨old.path,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨t,a,b,c⟩ := old.safe _ h
    exact ⟨t,by omega,b,c⟩
  · intro x y xy h l e
    by_cases a : f x ≤ s
    · exact old.low _ _ xy h a e
    exact breakTie A peak xy (by rintro rfl;exact ori _ _ xy xy) (by omega) e
  · intro x z _
    by_cases a : 0 < s
    · exact old.small x z a
    have all : pool f s = univ := by
      ext v
      simp only [pool,mem_filter,mem_univ,true_and,iff_true]
      omega
    have := enroll A peak z (fun p => (a p).elim)
    rw [all] at this;unfold feeAt at this;split at this <;> omega
  intro x y z xy pos l
  by_cases a : f y < s
  · exact old.fee _ _ z xy pos a
  have b := enroll A peak z (fun _ => ⟨y,xy,by omega⟩)

  rw [show f y=s by omega];exact b

theorem stages (ori : ∀ x y, A x y → ¬ A y x)
    (bd : ∀ s f, Stage A m s f → ∀ v, f v < c) (n : ℕ) :
    ∃ f, Stage A m n f := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ a => by omega,fun _ a => by omega,
      fun _ _ _ a => by omega,fun _ _ a => by omega,fun _ _ _ _ a => by omega⟩
  | succ n ih =>
    obtain ⟨h,a⟩ := ih
    let R := (univ : Finset (V → Fin c)).filter fun g => Stage A m n (fun v => (g v).val)
    have nonempty : R.Nonempty :=
      ⟨fun v => ⟨h v,bd n h a v⟩,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
    refine ⟨fun v => (g v).val,advance A ori (s:=n) ⟨(mem_filter.mp hg).2,?_⟩⟩
    intro f ok
    exact top (fun v => ⟨f v,bd n f ok v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
theorem peakAt (ori : ∀ x y, A x y → ¬ A y x) (m s : ℕ) : ∃ f, Peak A m s f := by
  let c := Fintype.card V+1
  have bd (j f) (ok : Stage A m j f) (x) : f x < c := by
    apply bounded _ _ _ _ (by unfold c;omega) _ ok.path x
    rintro ⟨p,pi,_⟩
    have := Fintype.card_le_of_injective p pi
    rw [Fintype.card_fin] at this
    unfold c at this;omega
  obtain ⟨h,a⟩ := stages A ori bd s
  let R := (univ : Finset (V → Fin c)).filter fun g => Stage A m s (fun v => (g v).val)
  have nonempty : R.Nonempty :=
    ⟨fun v => ⟨h v,bd s h a v⟩,mem_filter.mpr ⟨mem_univ _,a⟩⟩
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
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
variable {r : ℕ}
def HighPair (f : V → ℕ) (r : ℕ) (x y w : V) :=
  A x y ∧ A x w ∧ y ≠ w ∧ r ≤ f y ∧ f y ≤ f w ∧ (f x=0 ∨ f y < f x)

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem orderPair {f : V → ℕ} {x y w : V} (a : A x y) (b : A x w) (ne : y ≠ w)
    (lo : r ≤ f y) (hi : r ≤ f w) (e : f x=0 ∨ f y < f x) :
    ∃ z v, HighPair A f r x z v := by
  rcases le_total (f y) (f w) with h|h
  · exact ⟨y,w,a,b,ne,lo,h,e⟩
  exact ⟨w,y,b,a,ne.symm,hi,h,by omega⟩

set_option maxHeartbeats 3200000 in
theorem pair (ori : ∀ x y, A x y → ¬ A y x) (pos : 3≤r) (mode : s=r ∨ s=r+1)
    (budget : r+3≤2*m+1)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, Stage A m s f ∧ ∃ x y w, HighPair A f r x y w ∧ (f x=0 → s=r) := by
  obtain ⟨f,peak⟩ := peakAt A ori m s
  have ok := peak.1
  refine ⟨f,ok,?_⟩
  by_contra no
  let M := Mark f
  let B := univ \ M
  have step (x y) (e : A x y) (a : r<f x) (b : r<f y) : f y+1=f x := by
    obtain ⟨v,g,eq⟩ := (ok.path x (by omega)).2.2 (by omega)
    by_cases h : v=y
    · rwa [h] at eq
    obtain ⟨k,l,hit⟩ := orderPair A (f:=f) (r:=r) g e h (by omega) (by omega) (.inr (by omega))
    exact False.elim (no ⟨x,k,l,hit,by intro;omega⟩)
  let p (x : V) : Fin (2*m+1) :=
    ⟨if r < f x then r+(f x % 2) else f x-1, by split <;> omega⟩
  have proper : ∀ x∈M, ∀ y∈M, (fromRel A).Adj x y → p x≠p y := by
    intro x hx y hy e eq
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have t := congrArg Fin.val eq
    dsimp [p] at t
    split_ifs at t with i j j
    · rcases ((fromRel_adj _ _ _).mp e).2 with l|l
      · have := step x y l i j;omega
      have := step y x l j i;omega
    · omega
    · omega
    have h : f x=f y := by omega
    have tied (u v) (uv : A u v) (hu : 0<f u) (same : f u=f v) : False := by
      by_cases small : f u≤s
      · exact ok.low u v uv hu small same
      exact breakTie A peak uv (by rintro rfl;exact ori _ _ uv uv) (by omega) same
    exact ((fromRel_adj _ _ _).mp e).2.elim (fun z => tied _ _ z a h) (fun z => tied _ _ z b h.symm)
  let O := out A M
  let top := fun x => (O x).sup f
  let q := fun x => min s (top x)
  let spill := fun x => inc A (M ∩ pool f (q x)) x
  let exc := fun x => O x ∪ inc A (Rich.Low f (q x)) x
  have cost (x) (hx : x∈B) : 2*(inc A B x).card + (spill x).card + ((exc x).image p).card ≤ 2*m := by
    have z : f x=0 := Nat.eq_zero_of_not_pos fun a => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
    have calc1 : 2*(inc A (pool f (q x)) x).card+feeAt (q x) ≤ 2*m := by
      by_cases emp : (O x).Nonempty
      · obtain ⟨y,hy,h⟩ := (O x).exists_max_image f emp
        have hi := (mem_filter.mp (mem_filter.mp hy).1).2
        have xy := (mem_filter.mp hy).2
        have eq : top x=f y := le_antisymm (Finset.sup_le h) (le_sup hy)
        unfold q;rw [eq]
        rcases lt_or_ge (f y) s with small|big
        · rw [min_eq_right small.le]
          exact ok.fee x y z xy hi small
        rw [min_eq_left big]
        exact enrollAbove A peak z y xy big hi
      have total := ok.small x z (by omega)
      have := card_le_card (show inc A (pool f (q x)) x ⊆ inc A univ x from filter_subset_filter _ (subset_univ _))
      have eq : q x=0 := by simp [q,top,not_nonempty_iff_eq_empty.mp emp]
      have h : feeAt (q x)=0 := by simp [feeAt,eq]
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
    let Y := (exc x).filter fun v => r < f v
    have small (v) (hv : v∈exc x) : 0<f v ∧ f v ≤ top x := by
      rcases mem_union.mp hv with a|a
      · exact ⟨(mem_filter.mp (mem_filter.mp a).1).2,le_sup a⟩
      have b := (mem_filter.mp (mem_filter.mp a).1).2
      dsimp only [q] at b
      omega
    suffices fee : ((exc x).image p).card ≤ feeAt (q x) by omega
    by_cases sm : top x<r
    · have low : top x ≤ feeAt (q x) := by unfold feeAt q;split <;> omega
      apply le_trans _ low
      apply smallImage
      intro v h
      have := small v h
      dsimp [p];split <;> omega
    by_cases eq : s=r
    · have fact : feeAt (q x)=r+1 := by unfold feeAt q;split <;> omega
      rw [fact]
      have topEdge (v) (hv : v∈Y) : A x v := by
        obtain ⟨a,b⟩ := mem_filter.mp hv
        rcases mem_union.mp a with e|e
        · exact (mem_filter.mp e).2
        have := (mem_filter.mp (mem_filter.mp e).1).2
        dsimp only [q] at this
        omega
      have size : Y.card≤1 := by
        by_contra! bad
        obtain ⟨y,a,v,b,ne⟩ := one_lt_card.mp bad
        obtain ⟨j,k,h⟩ := orderPair A (topEdge y a) (topEdge v b) ne
          (mem_filter.mp a).2.le (mem_filter.mp b).2.le (.inl z)
        exact no ⟨x,j,k,h,fun _ => eq⟩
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
        dsimp [p];split <;> omega
      have := (card_le_card part).trans (card_union_le _ _)
      have := show (Y.image p).card ≤ 1 from card_image_le.trans size
      omega
    apply smallImage
    intro v hv
    have b := small v hv
    have a : q x=min s (top x) := rfl
    unfold feeAt;dsimp [p];split_ifs <;> omega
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
#print axioms orderPair
#print axioms pair
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
-- Descend through the least positive rank leaving enough vertices to finish.
omit [DecidableEq V] in
theorem least {f : V → ℕ} (ok : Stage A m s f) (n : ℕ) (y : V) (enough : n<f y) :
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

structure Track (f : V → ℕ) (s : ℕ) (r : Fin c) (p : Fin c → V) (w : V) : Prop where
  inj : Function.Injective p
  sep : ∀ i, p i ≠ w
  path : ∀ i j, i.val+1=j.val → A (p j) (p i)
  br : A (p r) w
  wp : r.val ≤ f w
  pivot : f (p r)=0 → s=r.val
  positive : ∀ i, i ≠ r → 0 < f (p i)
  strict : ∀ i j, i.val < j.val → j≠r → f (p i) < f (p j)
  limit : ∀ i, i≠r → A (p i) w → f (p i) ≤ r.val
  back : ∀ i j, i.val<j.val → 0<f (p j) → A (p i) (p j) → f (p i) ≤ r.val
  skip : ∀ i j, i.val+1<j.val → j≠r → A (p j) (p i) → f (p i)<j.val
  wall : ∀ i, i.val+1<r.val → A (p r) (p i) → f (p i)<r.val

set_option maxHeartbeats 2400000 in
omit [DecidableEq V] in
theorem chooseTrack (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ} (ok : Stage A m s f)
    (r : Fin c) (last : r.val+1=c) (pos : 3≤r.val)
    (guard : V → Prop) (allow : ∀ x, guard x → f x=0 → s=r.val)
    (step : ∀ u v, A v u → r.val<f u → guard v ∨ 0<f v → (f u<f v ∨ f v=0) → guard u)
    (ex : ∃ x y w, HighPair A f r.val x y w ∧ guard x) :
    ∃ p w, guard (p r) ∧
      (∀ i, i≠r → 0<f (p r) → f (p i)<f (p r)) ∧
      (∀ i, i≠r → ∀ z, A (p i) z → f (p i) ≤ f z → f (p i) ≤ r.val) ∧
      Track A f s r p w := by
  let S := univ.filter fun y => ∃ x w, HighPair A f r.val x y w ∧ guard x
  obtain ⟨x₀,y₀,w₀,h₀⟩ := ex
  obtain ⟨y,hy,mn⟩ := S.exists_min_image f ⟨y₀,mem_filter.mpr ⟨mem_univ _,x₀,w₀,h₀⟩⟩
  obtain ⟨x,w,⟨xy,xw,yw,ry,fw,fx⟩,extra⟩ := (mem_filter.mp hy).2
  have min' (u v z) (a : HighPair A f r.val u v z) (b : guard u) : f y≤f v :=
    mn v (mem_filter.mpr ⟨mem_univ _,u,z,a,b⟩)
  let n := r.val-1
  have N : n+1=r.val := by unfold n;omega
  obtain ⟨q,qy,qr,st,qe,sk⟩ := least A ok n y (by omega)
  let p (i : Fin c) := if i=r then x else q i.val
  have er : p r=x := if_pos rfl
  have early (i : Fin c) (a : i≠r) : i.val ≤ n := by
    have : i.val≠r.val := fun e => a (Fin.ext e)
    omega
  have low (i) (a : i≠r) : p i=q i.val := if_neg a
  have diff (i : Fin c) (a : i.val<n) : f (p i)<f y := by
    rw [low i (by rintro rfl;omega),← qy]
    exact st i.val n a le_rfl
  have up (i) (a : i≠r) : 0 < f (p i) ∧ f (p i) ≤ f y := by
    by_cases h : i.val=n
    · rw [low i a,h,qy];omega
    exact ⟨by rw [low i a];exact qr _ (early i a),(diff i (by have := early i a;omega)).le⟩
  have nx (i) (a : i≠r) : p i ≠ x := by
    intro e
    have := up i a;rw [e] at this;omega
  have sep (i : Fin c) : p i ≠ w := by
    by_cases a : i=r
    · rw [a,er];intro e;rw [e] at xw;exact ori _ _ xw xw
    by_cases b : i.val=n
    · rw [low i a,b,qy];exact yw
    have := diff i (by have := early i a;omega)
    intro e;rw [e] at this;omega
  have path (i j : Fin c) (a : i.val+1=j.val) : A (p j) (p i) := by
    have u : i≠r := by rintro rfl;omega
    by_cases b : j=r
    · subst j;rw [er,low i u,show i.val=n by omega,qy];exact xy
    rw [low i u,low j b,← a]
    exact qe _ (by have := early j b;omega)
  have strict (i j : Fin c) (lt : i.val<j.val) (a : j≠r) : f (p i)<f (p j) := by
    rw [low i (by rintro rfl;omega),low j a]
    exact st _ _ lt (early j a)
  have highPivot (i) (a : i≠r) (h : 0<f (p r)) : f (p i)<f (p r) := by
    rw [er] at h ⊢;have := up i a;omega
  have ban (i : Fin c) (a : i≠r) (z : V) (e : A (p i) z)
      (higher : f (p i) ≤ f z) : f (p i) ≤ r.val := by
    by_contra! big
    obtain ⟨v,g,k⟩ := (ok.path (p i) (by omega)).2.2 (by omega)
    have h := up i a
    have allowed : guard (p i) := by
      let j : Fin c := ⟨i.val+1,by omega⟩
      have jj : i.val+1=j.val := rfl
      apply step _ _ (path _ _ jj) big
      · by_cases jr : j=r
        · rw [jr,er];exact .inl extra
        exact .inr (up j jr).1
      by_cases jr : j=r
      · rw [jr]
        by_cases k : f (p r)=0
        · exact .inr k
        exact .inl (highPivot i a (by omega))
      exact .inl (strict i j (by omega) jr)
    have := min' (p i) v z ⟨g,e,by rintro rfl;omega,by omega,by omega,.inr (by omega)⟩ allowed
    omega
  refine ⟨p,w,by rw [er];exact extra,highPivot,ban,?_,sep,path,by rw [er];exact xw,by omega,by rw [er];exact allow x extra,fun i a => (up i a).1,strict,?_,?_,?_,?_⟩
  · intro i j eq
    by_cases a : i=r
    · rw [a,er] at eq
      exact a.trans (Classical.byContradiction fun k => nx j (Ne.symm k) eq.symm)
    by_cases b : j=r
    · rw [b,er] at eq;exact False.elim (nx i a eq)
    rcases lt_trichotomy i.val j.val with b'|b'|b'
    · exact False.elim ((strict _ _ b' b).ne (congrArg f eq))
    · exact Fin.ext b'
    exact False.elim ((strict _ _ b' a).ne (congrArg f eq.symm))
  · exact fun i a e => ban i a w e ((up i a).2.trans fw)
  · intro i j lt pj e
    have a : i≠r := by rintro rfl;omega
    apply ban i a (p j) e
    by_cases b : j=r
    · subst j;rw [er] at pj ⊢;have := up i a;omega
    exact (strict i j lt b).le
  · intro i j gap a e
    rw [low i (by rintro rfl;omega)] at e ⊢
    rw [low j a] at e
    exact sk _ _ gap (early j a) e
  intro i gap e
  by_contra! high
  have h := diff i (by omega)
  rw [er] at e
  exact h.not_ge (min' x (p i) w ⟨e,xw,sep i,high,by omega,fx.imp_right (fun t => h.trans t)⟩ extra)
#print axioms least
#print axioms chooseTrack
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A m s f) (last : r.val+1=c)
  (tr : Track A f s r p w) (budget : c+d=m+1) (cap : s≤r.val+2) (big : 3≤r.val)

theorem external (v : V) (B : Finset V) (cnt : 2*m+1 ≤ 2*(inc A (pool f t) v).card+feeAt t)
    (bd : 2*(inc A (pool f t) v ∩ B).card+feeAt t ≤ 2*c+2*n)
    (cost : c+d=m+1) : d ≤ (inc A univ v \ B).card+n := by
  have := card_le_card (show inc A (pool f t) v \ B ⊆ inc A univ v \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have := card_sdiff_add_card_inter (inc A (pool f t) v) B
  omega
set_option maxHeartbeats 1700000 in
include ori ok last tr budget cap big in
theorem special (v : V) (mode : v=w ∨ v=p r) (pos : 0<f v) :
    d ≤ (inc A univ v \ insert w (univ.image p)).card := by
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe v pos
  let B := insert w (univ.image p)
  let I := inc A (pool f t) v
  let J := (I ∩ B).erase (p r)
  have which (u) (h : u∈J) : ∃ i, i≠r ∧ p i=u ∧ t<f (p i) ∧ f (p i) ≤ r.val := by
    obtain ⟨ne,k⟩ := mem_erase.mp h
    obtain ⟨a,b⟩ := mem_inter.mp k
    obtain ⟨lo,e⟩ := mem_filter.mp a
    have nw : u≠w := by
      rintro rfl
      rcases mode with rfl|rfl
      · exact ori _ _ e e
      exact ori _ _ tr.br e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp b).resolve_left nw)
    have n : i≠r := by rintro rfl;exact ne rfl
    refine ⟨i,n,rfl,(mem_filter.mp lo).2.resolve_left (tr.positive i n).ne',?_⟩
    rcases mode with rfl|rfl
    · exact tr.limit _ n e
    exact tr.back i r (by omega) pos e
  have inj : Set.InjOn f J := by
    intro v a u b eq
    obtain ⟨i,hi,rfl,_⟩ := which v a
    obtain ⟨j,hj,rfl,_⟩ := which u b
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact False.elim ((tr.strict _ _ l hj).ne eq)
    · rw [Fin.ext l]
    exact False.elim ((tr.strict _ _ l hi).ne eq.symm)
  have sub : J.image f ⊆ Ioc t r.val := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl,a,b⟩ := which v hv
    exact mem_Ioc.mpr ⟨a,b⟩
  have sz := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioc] at sz
  have bnd : (I ∩ B).card ≤ J.card+1 := by
    have u : I ∩ B ⊆ insert (p r) J := by
      intro v a
      by_cases e : v=p r
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨e,a⟩)
    exact (card_le_card u).trans (card_insert_le _ _)
  apply external A v B cnt (n:=0) _ budget
  change 2*(I ∩ B).card+feeAt t ≤ 2*c+2*0
  unfold feeAt;split <;> omega
#print axioms external
#print axioms special
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A m s f) (last : r.val+1=c)
  (tr : Track A f s r p w) (budget : c+d=m+1) (cap : s≤r.val+2) (big : 3≤r.val)

set_option maxHeartbeats 3500000 in
include ori ok last tr budget cap big in
theorem regular (i : Fin c) (ne : i≠r) (extra : s=r.val ∨ (4≤r.val ∧ s≤r.val+1) ∨ 0<n) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+n := by
  have ir : i.val<r.val := by omega
  let H := f (p i)
  have hi : 0<H := tr.positive i ne
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe _ hi
  change t<H at lt
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => H<j.val ∧ j.val<r.val
  let P := if H<r.val then insert (p r) (K.image p) else ∅
  let b : Fin c := ⟨i.val+1,by omega⟩
  have bv : b.val=i.val+1 := rfl
  have what (j) (a : j∈D) :
      j.val < i.val-1 ∧ t<f (p j) ∧ f (p j)≤min r.val (H-1) := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp a).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have jn : j≠r := by omega
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    have h : f (p j)<H := tr.strict _ _ ji ne
    exact ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j jn).ne',
      le_min (tr.back _ _ ji hi e) (by omega)⟩
  have inj : Set.InjOn (f ∘ p) D := by
    intro j a l z e
    have := what j a
    have := what l z
    rcases lt_trichotomy j.val l.val with o|o|o
    · exact False.elim ((tr.strict _ _ o (by omega)).ne e)
    · exact Fin.ext o
    exact False.elim ((tr.strict _ _ o (by omega)).ne e.symm)
  have dc : D.card ≤ min r.val (H-1) - t := by
    have sub : D.image (f ∘ p) ⊆ Ioc t (min r.val (H-1)) := by
      intro v hv
      obtain ⟨j,a,rfl⟩ := mem_image.mp hv
      exact mem_Ioc.mpr (what j a).2
    have := card_le_card sub
    rwa [card_image_of_injOn inj,Nat.card_Ioc] at this
  have di : D.card ≤ i.val-1 := by
    have sub : D.image Fin.val ⊆ range (i.val-1) := by
      intro v hv
      obtain ⟨j,a,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (what j a).1
    have := card_le_card sub
    rwa [card_image_of_injective _ Fin.val_injective,card_range] at this
  have kc : K.card ≤ r.val-H-1 := by
    have sub : K.image Fin.val ⊆ Ioo H r.val := by
      intro v hv
      obtain ⟨j,a,rfl⟩ := mem_image.mp hv
      exact mem_Ioo.mpr (mem_filter.mp a).2
    have := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ioo] at this
    omega
  have sub : J ⊆ insert w (insert (p b) (D.image p ∪ P)) := by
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
    have hj : H<j.val := tr.skip _ _ gap jr g
    unfold P;rw [if_pos (show H<r.val by omega)]
    exact mem_insert_of_mem (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hj,by omega⟩))
  have total : J.card ≤ D.card+P.card+2 := by
    have e := (card_le_card sub).trans (card_insert_le _ _)
    have h := card_insert_le (p b) (D.image p ∪ P)
    have j := card_union_le (D.image p) P
    have k := card_image_le (f:=p) (s:=D)
    omega
  apply external A _ B cnt _ budget
  change 2*J.card+feeAt t ≤ 2*c+2*n
  by_cases low : H<r.val
  · have pc : P.card ≤ K.card+1 := by
      unfold P;rw [if_pos low]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    unfold feeAt;split <;> omega
  have pc : P.card = 0 := by simp [P,low]
  unfold feeAt;split <;> omega
#print axioms regular
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m n t : ℕ}
set_option maxHeartbeats 2000000 in
theorem source (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (last : r.val+1=c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : Trio.FitsHere A r u := by
  let s := if ∃ z, u z=Sum.inl r then r.val+1 else r.val
  let m := c+d-1
  have budget : c+d=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+d) by omega]
  have mode : s=r.val ∨ s=r.val+1 := by unfold s;split <;> omega
  have cap : s≤r.val+2 := by omega
  obtain ⟨f,ok,pair'⟩ := pair A ori big mode (by omega) ch
  obtain ⟨p,w,_,_,_,tr⟩ := chooseTrack A ori ok r last big (fun x => f x=0 → s=r.val)
    (fun _ a => a) (by intros;omega) pair'
  let B := insert w (univ.image p)
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ B
  have wp := tr.wp
  have rich := special A ori ok last tr budget cap big w (.inl rfl) (by omega)
  have pivot (z : Fin d) (e : u z=Sum.inl r) : d ≤ (F z).card := by
    have h : s=r.val+1 := if_pos ⟨z,e⟩
    have pp : 0<f (p r) := by have := tr.pivot;omega
    simp only [F,e,Sum.elim_inl]
    exact special A ori ok last tr budget cap big (p r) (.inr rfl) pp
  have any (z : Fin d) (b : ℕ) (a : s=r.val ∨ 0<b) : d ≤ (F z).card+b := by
    cases e : u z with
    | inr v =>
      simp only [F,e,Sum.elim_inr]
      exact Nat.le_add_right_of_le rich
    | inl j =>
      by_cases jr : j=r
      · subst j;exact Nat.le_add_right_of_le (pivot z e)
      simp only [F,e,Sum.elim_inl]
      exact regular A ori ok last tr budget cap big j jr (a.imp_right Or.inr)
  have full : d=0 ∨ ∃ z, d ≤ (F z).card := by
    by_cases h : ∃ z, u z=Sum.inl r
    · obtain ⟨z,e⟩ := h
      exact .inr ⟨z,pivot z e⟩
    by_cases zero : d=0
    · exact .inl zero
    exact .inr ⟨⟨0,by omega⟩,any _ 0 (.inl (if_neg h))⟩
  obtain ⟨l,li,gl⟩ := Trio.hall F (fun z => any z 1 (.inr (by omega))) full
  exact ⟨p,w,l,tr.inj,tr.sep,tr.path,tr.br,li,gl⟩
#print axioms source
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

-- Reinterpret the old source as the first attached leaf.
set_option maxHeartbeats 2000000 in
theorem shorten (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+2=c) (empty : ∀ z j, u z=Sum.inl j → j.val+1≠c) : Trio.FitsHere A r u := by
  let n := c-1
  have eq : c=n+1 := by unfold n;omega
  let top : Fin n := ⟨n-1,by omega⟩
  let R : Fin n := ⟨r.val,by omega⟩
  let crop (x : Wide.Base c) : Wide.Base n := Sum.elim
    (fun i => Sum.inl (if a : i.val<n then (⟨i.val,a⟩ : Fin n) else top)) Sum.inr x
  let v : Fin (d+1) → Wide.Base n := Fin.cons (Sum.inl top) (crop ∘ u)
  have ch : ((2*(n+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show n+(d+1)=c+d by omega]
  obtain ⟨p,w,l,pi,sep,path,br,li,le⟩ := source A ori R rr (by dsimp [R];omega) v ch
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
#print axioms shorten
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
variable {r : ℕ}
def Parent (f : V → ℕ) (r : ℕ) (x a : V) : Prop :=
  r < f a ∧ A a x ∧ (f x < f a ∨ ∀ v, A v a → f v ≤ f a)
def Ready (f : V → ℕ) (r : ℕ) (x : V) : Prop :=
  0 < f x ∧ ∃ a, Parent A f r x a

set_option maxHeartbeats 3300000 in
theorem liftPair (ori : ∀ x y, A x y → ¬ A y x) (pos : 4≤r)
    (budget : r+3≤2*m+1)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, Stage A m (r+2) f ∧ ∃ x y w, HighPair A f r x y w ∧ Ready A f r x := by
  let s := r+2
  obtain ⟨f,peak⟩ := peakAt A ori m s
  have ok := peak.1
  refine ⟨f,ok,?_⟩
  by_contra no
  let M := Mark f
  let B := univ \ M
  have step (x y) (e : A x y) (a : r<f x) (b : r<f y) (hh : Ready A f r x) : f y+1=f x := by
    obtain ⟨v,g,eq⟩ := (ok.path x (by omega)).2.2 (by omega)
    by_cases h : v=y
    · rwa [h] at eq
    obtain ⟨k,l,hit⟩ := orderPair A (f:=f) (r:=r) g e h (by omega) (by omega) (.inr (by omega))
    exact False.elim (no ⟨x,k,l,hit,hh⟩)
  have bare (x) (h : ¬ Ready A f r x) (hi : r<f x) : ∀ v, A v x → f v ≤ f x := by
    intro v e
    by_contra! b
    exact h ⟨by omega,v,by omega,e,.inl b⟩
  let p (x : V) : Fin (2*m+1) :=
    ⟨if r < f x then (if Ready A f r x then r+1+((f x-(r+1))%2) else r)
      else f x-1, by split_ifs <;> omega⟩
  have diff (x y) (e : A x y) (a : r<f x) (b : r<f y) : (p x).val ≠ (p y).val := by
    dsimp [p];rw [if_pos a,if_pos b]
    by_cases u : Ready A f r x
    · have := step x y e a b u
      rw [if_pos u];split <;> omega
    have v : Ready A f r y := ⟨by omega,x,a,e,.inr (bare x u a)⟩
    rw [if_neg u,if_pos v];omega
  have proper : ∀ x∈M, ∀ y∈M, (fromRel A).Adj x y → p x≠p y := by
    intro x hx y hy e eq
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have t := congrArg Fin.val eq
    by_cases h : r<f x ∧ r<f y
    · rcases ((fromRel_adj _ _ _).mp e).2 with l|l
      · exact diff x y l h.1 h.2 t
      exact diff y x l h.2 h.1 t.symm
    have h : f x=f y := by dsimp [p] at t;split_ifs at t <;> omega
    have tied (u v) (uv : A u v) (hu : 0<f u) (same : f u=f v) : False := by
      by_cases small : f u≤s
      · exact ok.low u v uv hu small same
      exact breakTie A peak uv (by rintro rfl;exact ori _ _ uv uv) (by omega) same
    exact ((fromRel_adj _ _ _).mp e).2.elim (fun z => tied _ _ z a h) (fun z => tied _ _ z b h.symm)
  let O := out A M
  let top := fun x => (O x).sup f
  let q := fun x => min s (top x)
  let spill := fun x => inc A (M ∩ pool f (q x)) x
  let exc := fun x => O x ∪ inc A (Rich.Low f (q x)) x
  have cost (x) (hx : x∈B) : 2*(inc A B x).card + (spill x).card + ((exc x).image p).card ≤ 2*m := by
    have z : f x=0 := Nat.eq_zero_of_not_pos fun a => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
    have calc1 : 2*(inc A (pool f (q x)) x).card+feeAt (q x) ≤ 2*m := by
      by_cases emp : (O x).Nonempty
      · obtain ⟨y,hy,h⟩ := (O x).exists_max_image f emp
        have hi := (mem_filter.mp (mem_filter.mp hy).1).2
        have xy := (mem_filter.mp hy).2
        have eq : top x=f y := le_antisymm (Finset.sup_le h) (le_sup hy)
        unfold q;rw [eq]
        rcases lt_or_ge (f y) s with small|big
        · rw [min_eq_right small.le]
          exact ok.fee x y z xy hi small
        rw [min_eq_left big]
        exact enrollAbove A peak z y xy big hi
      have total := ok.small x z (by omega)
      have := card_le_card (show inc A (pool f (q x)) x ⊆ inc A univ x from filter_subset_filter _ (subset_univ _))
      have eq : q x=0 := by simp [q,top,not_nonempty_iff_eq_empty.mp emp]
      have h : feeAt (q x)=0 := by simp [feeAt,eq]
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
    suffices fee : ((exc x).image p).card ≤ feeAt (q x) by omega
    apply smallImage
    intro v hv
    have b := small v hv
    unfold feeAt q s;dsimp [p];split_ifs <;> omega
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
#print axioms liftPair
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A m s f) (last : r.val+1=c)
  (tr : Track A f s r p w) (budget : c+d=m+1) (cap : s≤r.val+2) (big : 3≤r.val)

set_option maxHeartbeats 1700000 in
include ori ok last tr budget cap big in
theorem headroom (v : V) (edge : A v (p r)) (lim : ∀ i, i≠r → A (p i) v → f (p i) ≤ r.val) (pos : 0<f v) :
    d ≤ (inc A univ v \ insert w (univ.image p)).card := by
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe v pos
  let B := insert w (univ.image p)
  let I := inc A (pool f t) v
  let J := (I ∩ B).erase w
  have which (u) (h : u∈J) : ∃ i, i≠r ∧ p i=u ∧ t<f (p i) ∧ f (p i) ≤ r.val := by
    obtain ⟨ne,k⟩ := mem_erase.mp h
    obtain ⟨a,b⟩ := mem_inter.mp k
    obtain ⟨lo,e⟩ := mem_filter.mp a
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp b).resolve_left ne)
    have n : i≠r := by rintro rfl;exact ori _ _ e edge
    exact ⟨i,n,rfl,(mem_filter.mp lo).2.resolve_left (tr.positive i n).ne',lim _ n e⟩
  have inj : Set.InjOn f J := by
    intro v a u b eq
    obtain ⟨i,hi,rfl,_⟩ := which v a
    obtain ⟨j,hj,rfl,_⟩ := which u b
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact False.elim ((tr.strict _ _ l hj).ne eq)
    · rw [Fin.ext l]
    exact False.elim ((tr.strict _ _ l hi).ne eq.symm)
  have sub : J.image f ⊆ Ioc t r.val := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl,a,b⟩ := which v hv
    exact mem_Ioc.mpr ⟨a,b⟩
  have sz := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioc] at sz
  have bnd : (I ∩ B).card ≤ J.card+1 := by
    have u : I ∩ B ⊆ insert w J := by
      intro v a
      by_cases e : v=w
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨e,a⟩)
    exact (card_le_card u).trans (card_insert_le _ _)
  apply external A v B cnt (n:=0) _ budget
  change 2*(I ∩ B).card+feeAt t ≤ 2*c+2*0
  unfold feeAt;split <;> omega
#print axioms headroom
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m n t : ℕ}
set_option maxHeartbeats 3400000 in
theorem upper (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 4≤r.val) (last : r.val+1=c)
    (chi : ((2*(c+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (p : Fin c → V) (w a : V), Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      A a (p r) ∧ a≠w ∧ (∀ j, p j≠a) ∧
      let B := insert a (insert w (univ.image p))
      d ≤ (inc A univ a \ B).card ∧ d ≤ (inc A univ w \ B).card ∧
      ∀ i, d ≤ (inc A univ (p i) \ B).card+1 := by
  let m := c+d
  have budget : c+(d+1)=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+(d+1)) by omega]
  obtain ⟨f,ok,pair'⟩ := liftPair A ori big (by omega) ch
  have step : ∀ u v, A v u → r.val<f u → Ready A f r.val v ∨ 0<f v →
      (f u<f v ∨ f v=0) → Ready A f r.val u := by
    intro u v e pu pv lt
    have : 0<f v := pv.elim (fun h => h.1) id
    exact ⟨by omega,v,by omega,e,.inl (by omega)⟩
  obtain ⟨p,w,⟨px,a,pa,ax,alt⟩,high,ban,tr⟩ := chooseTrack A ori ok r last (by omega)
    (Ready A f r.val) (fun x h => by have := h.1;omega) step pair'
  have aw : a≠w := by intro e;rw [e] at ax;exact ori _ _ ax tr.br
  have pa' (i : Fin c) : p i≠a := by
    intro e
    by_cases eq : i=r
    · rw [eq] at e;rw [← e] at ax;exact ori _ _ ax ax
    have u := high i eq px
    let j : Fin c := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have v : f (p i)<f (p j) := by
      by_cases jr : j=r
      · rwa [jr]
      exact tr.strict i j (by omega) jr
    have g := tr.path _ _ ij
    rw [e] at g u v
    rcases alt with h|h
    · omega
    exact v.not_ge (h _ g)
  have lim (i) (ne : i≠r) (ia : A (p i) a) : f (p i)≤r.val := by
    apply ban _ ne _ ia
    exact alt.elim (fun L => ((high _ ne px).trans L).le) (fun h => h _ ia)
  let S := insert w (univ.image p)
  let B := insert a S
  have lose (x : V) : (inc A univ x \ S).card ≤ (inc A univ x \ B).card+1 := by
    have sub : inc A univ x \ S ⊆ insert a (inc A univ x \ B) := by
      intro y hy
      obtain ⟨h,j⟩ := mem_sdiff.mp hy
      by_cases l : y=a
      · exact mem_insert.mpr (.inl l)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,fun u => j ((mem_insert.mp u).resolve_left l)⟩)
    exact (card_le_card sub).trans (card_insert_le _ _)
  have wp := tr.wp
  have rich : d+1≤(inc A univ a \ S).card :=
    headroom A ori ok last tr budget le_rfl (by omega) a ax lim (by omega)
  have tip : d+1≤(inc A univ w \ S).card :=
    special A ori ok last tr budget le_rfl (by omega) w (.inl rfl) (by omega)
  refine ⟨p,w,a,tr.inj,tr.sep,tr.path,tr.br,ax,aw,pa',?_⟩
  dsimp only
  change d ≤ (inc A univ a \ B).card ∧ d ≤ (inc A univ w \ B).card ∧
      ∀ i, d ≤ (inc A univ (p i) \ B).card+1
  refine ⟨by have := lose a;omega,by have := lose w;omega,?_⟩
  intro i
  have := lose (p i)
  by_cases ne : i=r
  · subst i
    have : d+1≤(inc A univ (p r) \ S).card :=
      special A ori ok last tr budget le_rfl (by omega) _ (.inr rfl) px
    omega
  have : d+1≤(inc A univ (p i) \ S).card+1 :=
    regular A ori ok last tr budget le_rfl (by omega) i ne (.inr (.inr (by omega)))
  omega
#print axioms upper
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m n t : ℕ}
set_option maxHeartbeats 2300000 in
theorem inside (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 4≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+2=c) : Trio.FitsHere A r u := by
  by_cases occ : ∃ z j, u z=Sum.inl j ∧ j.val+1=c
  case neg => exact shorten A ori r (by omega) u chi more (fun z j e je => occ ⟨z,j,e,je⟩)
  obtain ⟨z,j,ez,je⟩ := occ
  let n := c-1
  have eq : c=n+1 := by unfold n;omega
  let R : Fin n := ⟨r.val,by omega⟩
  have ch : ((2*(n+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show n+(d+1)=c+d by omega]
  obtain ⟨p,w,a,pi,sep,path,br,ax,aw,pa,lists⟩ := upper A ori R big (by dsimp [R];omega) ch
  let q (i : Fin c) : V := if h : i.val<n then p ⟨i.val,h⟩ else a
  have qi : Function.Injective q := by
    intro i j e
    unfold q at e
    split_ifs at e
    · exact Fin.ext (congrArg (@Fin.val n) (pi e))
    · exact False.elim (pa _ e)
    · exact False.elim (pa _ e.symm)
    apply Fin.ext;omega
  have qs (i) : q i≠w := by unfold q;split;exact sep _;exact aw
  have qp (i j : Fin c) (ij : i.val+1=j.val) : A (q j) (q i) := by
    unfold q;rw [dif_pos (show i.val<n by omega)]
    split
    · exact path _ _ ij
    rw [show (⟨i.val,by omega⟩ : Fin n)=R by apply Fin.ext;dsimp [R];omega]
    exact ax
  have qb : A (q r) w := by unfold q;rw [dif_pos (show r.val<n by omega)];exact br
  let B := insert a (insert w (univ.image p))
  let J := insert w (univ.image q)
  have sub : J ⊆ B := by
    intro v hv
    rcases mem_insert.mp hv with e|e
    · subst v;exact mem_insert_of_mem (mem_insert_self _ _)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    unfold q;split
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem p (mem_univ _)))
    exact mem_insert_self _ _
  let F (t : Fin d) := inc A univ (Sum.elim q (fun _ => w) (u t)) \ J
  have gain (v) : (inc A univ v \ B).card ≤ (inc A univ v \ J).card :=
    card_le_card (sdiff_subset_sdiff Subset.rfl sub)
  have one (t) : d ≤ (F t).card+1 := by
    unfold F
    apply le_trans _ (Nat.add_le_add_right (gain _) _)
    cases h : u t with
    | inr b => exact Nat.le_add_right_of_le lists.2.1
    | inl i =>
      simp only [Sum.elim_inl,q]
      split
      · exact lists.2.2 _
      exact Nat.le_add_right_of_le lists.1
  have full : d ≤ (F z).card := by
    simp only [F,ez,Sum.elim_inl,q,dif_neg (show ¬j.val<n by omega)]
    exact lists.1.trans (gain a)
  obtain ⟨l,li,h⟩ := Trio.hall F one (.inr ⟨z,full⟩)
  exact ⟨q,w,l,qi,qs,qp,qb,li,h⟩
#print axioms inside
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

-- Reinterpret the old source as the first attached leaf.
set_option maxHeartbeats 2000000 in
theorem again (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+3=c) (empty : ∀ z j, u z=Sum.inl j → j.val+1≠c) : Trio.FitsHere A r u := by
  let n := c-1
  have eq : c=n+1 := by unfold n;omega
  let top : Fin n := ⟨n-1,by omega⟩
  let R : Fin n := ⟨r.val,by omega⟩
  let crop (x : Wide.Base c) : Wide.Base n := Sum.elim
    (fun i => Sum.inl (if a : i.val<n then (⟨i.val,a⟩ : Fin n) else top)) Sum.inr x
  let v : Fin (d+1) → Wide.Base n := Fin.cons (Sum.inl top) (crop ∘ u)
  have ch : ((2*(n+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show n+(d+1)=c+d by omega]
  obtain ⟨p,w,l,pi,sep,path,br,li,le⟩ := inside A ori R rr v ch (by dsimp [R];omega)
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
#print axioms again
end BurrP1.Twin.Spine.Chord

namespace BurrP1.Twin.Spine.Chord
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
variable {c d : ℕ}
def eligible (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  r.val=3 ∨ r.val+1=c ∨ r.val+2=c ∨ (r.val+3=c ∧ ∀ z j, u z=Sum.inl j → j.val+1≠c)

theorem fit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : eligible r u) : Trio.FitsHere A r u := by
  by_cases eq : r.val+1=c
  · exact source A ori r big eq u chi
  by_cases small : r.val=3
  · exact Trio.three A ori r small u chi (.inl (by omega))
  rcases covered with h|h|h|⟨a,b⟩
  · contradiction
  · contradiction
  · exact inside A ori r (by omega) u chi h
  exact again A ori r (by omega) u chi a b
#print axioms fit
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
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := fit E.Adj ori r rr u ch covered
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
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Trio.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr x y


#print axioms reduce
end BurrP1.Twin.Spine.Chord

