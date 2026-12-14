import DriftHall

/- RichPool -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}


namespace Rich
open Wide

def Low (f : V → ℕ) (q : ℕ) := univ.filter fun y => 0 < f y ∧ f y ≤ q

def Cert (m : ℕ) (f : V → ℕ) (x : V) (q : ℕ) :=
  2*m+1 ≤ 2*(inc A (pool f q) x).card+q ∧
    (0 < q → 2*m+3 ≤ 2*(inc A (pool f q) x).card +
      (out A (Low f q) x).card + (inc A (Low f q) x).card)

def Strong (m : ℕ) (f : V → ℕ) :=
  ∀ x, 0 < f x → ∃ q, q < f x ∧ Cert A m f x q

omit [DecidableEq V] in
theorem reserve {f : V → ℕ} (h : Strong A m f) :
    Wide.Reserve A m (univ.sup f) f := by
  intro x hx
  obtain ⟨q,hq,b,_⟩ := h x hx
  exact ⟨q,hq.le.trans (le_sup (mem_univ x)),hq,b⟩

omit [DecidableEq V] in
theorem freeze {f g : V → ℕ} (up : Wide.Rise s f g) {t : ℕ} (ts : t ≤ s) :
    Low f t = Low g t ∧ pool f t = pool g t := by
  constructor
  · ext x
    simp only [Low,mem_filter,mem_univ,true_and]
    have := up x
    omega
  ext x
  simp only [pool,mem_filter,mem_univ,true_and]
  have := up x
  omega

def FullCert (m : ℕ) (f : V → ℕ) (x : V) (q : ℕ) :=
  Cert A m f x q ∧
    (0 < q → 2*m+1 ≤ 2*(inc A (pool f q) x).card +
      ((out A (Low f q) x).image f).card + (inc A (Low f q) x).card)

def Full (m : ℕ) (f : V → ℕ) :=
  ∀ x, 0 < f x → ∃ q, q < f x ∧ FullCert A m f x q

omit [DecidableEq V] in
theorem Full.strong {f : V → ℕ} (h : Full A m f) : Strong A m f := by
  intro x px
  obtain ⟨q,lt,hq,_⟩ := h x px
  exact ⟨q,lt,hq⟩

omit [DecidableEq V] in
theorem maintain {f g : V → ℕ} (up : Wide.Rise s f g) {t : ℕ} (ts : t ≤ s) (x : V) :
    FullCert A m f x t ↔ FullCert A m g x t := by
  obtain ⟨a,b⟩ := freeze up ts
  unfold FullCert Cert
  have e : (out A (Low g t) x).image f = (out A (Low g t) x).image g := by
    apply image_congr
    intro v hv
    have := (mem_filter.mp (mem_filter.mp hv).1).2
    have := up v
    omega
  rw [a,b,e]

def Reserve (m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0 < f x → ∃ t ≤ s, t < f x ∧ FullCert A m f x t

structure Stage (m s : ℕ) (f : V → ℕ) : Prop where
  path : Wide.Good A f
  safe : Reserve A m s f
  low : ∀ x y, A x y → 1 < f x → f x ≤ s → f x ≠ f y
  first : 0 < s → ∀ x, f x=1 → ¬ Wide.Two A f x
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x j, f x = 0 → Wide.Need A f x j → 0 < j → j < s →
    ¬ FullCert A m f x j

omit [DecidableEq V] in
theorem Stage.grow {f g : V → ℕ} (old : Stage A m s f) (up : Wide.Rise s f g)
    (path : Wide.Good A g)
    (fresh : ∀ x, f x=0 → 0 < g x → FullCert A m f x s) :
    Stage A m s g := by
  refine ⟨path,?_,?_,?_,?_,?_⟩
  · intro x px
    obtain ⟨t,ts,lt,cnt⟩ : ∃ t ≤ s, t < g x ∧ FullCert A m f x t := by
      by_cases h : f x = 0
      · exact ⟨s,le_rfl,by have := up x;omega,fresh _ h px⟩
      obtain ⟨t,b,u,a⟩ := old.safe x (by omega)
      exact ⟨t,b,by have := up x;omega,a⟩
    exact ⟨t,ts,lt,(maintain A up ts x).mp cnt⟩
  · intro x y e a b eq
    have := up x
    have := up y
    exact old.low _ _ e (by omega) (by omega) (by omega)
  · intro a x h t
    have e (v) (r : g v=1) : f v=1 := by have := up v;omega
    obtain ⟨u,v,w,z,i,k,n⟩ := t
    exact old.first a x (e x h) ⟨u,v,w,z,e u i,e v k,n⟩
  · intro x z
    exact old.small x (by have := up x;omega)
  intro x y z e a b
  have := up x
  have bill := old.fee x y (by omega) (Wide.carry A e (fun v _ h => by have := up v;omega)
    (fun _ v _ _ _ => by have := up v;omega)) a b
  exact fun h => bill ((maintain A up b.le x).mpr h)

def Peak (m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A m s f ∧ ∀ g, Stage A m s g → (∑ x, g x) ≤ ∑ x, f x

theorem enroll {f : V → ℕ} (peak : Peak A m s f) {x : V} (z : f x=0)
    (arc : 0 < s → Wide.Need A f x s) :
    ¬ FullCert A m f x s := by
  intro big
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
      by_cases e : v=x
      · subst v
        rw [show g x=s+1 from if_pos rfl] at a ⊢
        simp only [Nat.add_sub_cancel]
        apply Wide.carry A (arc (by omega))
        · intro y _ r
          rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega),r]
        intro _ y _ _ _
        rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega)]
        omega
      have q : g v=f v := if_neg e
      rw [q] at a ⊢
      apply Wide.carry A (peak.1.path v a)
      · intro y _ r
        rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega),r]
      intro _ y _ _ _
      rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega)]
      omega
    intro v h a
    by_cases e : v=x
    · subst v;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)
#print axioms Full.strong
#print axioms reserve
#print axioms freeze
#print axioms maintain
#print axioms Stage.grow
#print axioms enroll
end Rich
end BurrP1.Twin.Spine

/- RichRank -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}

namespace Rich
open Wide
theorem untie (irr : ∀ v, ¬ A v v) {f : V → ℕ} (peak : Peak A m s f) {x y : V}
    (xy : A x y) (rank : f x=s+1) (eq : f x=f y) (two : s=0 → Wide.Two A f x) : False := by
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
      by_cases e : v=x
      · subst v
        rw [show g x=f x+1 from if_pos rx,Nat.add_sub_cancel]
        have keep (w) (xw : A x w) (r : f w ≤ f x) : g w=f w := by
          have ne' : w ≠ x := by rintro rfl;exact irr _ xw
          exact if_neg fun u => (not_lt.mpr r) ((grows w u).resolve_left ne')
        refine ⟨⟨y,xy,(keep y xy eq.ge).trans eq.symm⟩,?_,?_⟩
        · intro h
          obtain ⟨u,w,a,b,c,d,n⟩ := two (by omega)
          exact ⟨u,w,a,b,(keep u a (by omega)).trans c,(keep w b (by omega)).trans d,n⟩
        intro h
        by_cases one : f x=1
        · obtain ⟨i,j,a,b,c,d,n⟩ := two (by omega)
          have := keep i a (by omega)
          have := keep j b (by omega)
          exact ⟨i,j,a,b,by omega,by omega,by omega,by omega,n⟩
        obtain ⟨w,a,b⟩ := (peak.1.path x (by omega)).1
        have u := keep w a (by omega)
        have t := keep y xy eq.ge
        exact ⟨y,w,xy,a,by omega,by omega,by omega,by omega,by rintro rfl;omega⟩
      by_cases u : R v
      · obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
        have := st.2.2
        rw [show g v=f v+1 from if_pos u,Nat.add_sub_cancel]
        refine ⟨⟨w,st.1,by rw [show g w=f w+1 from if_pos k,this]⟩,
          (fun b => by have := st.2.1;omega),?_⟩
        intro h
        have := st.2.1
        obtain ⟨i,j,a,b,c,d,l,r,n⟩ := (peak.1.path v (by omega)).2.2 (by omega)
        have lo (z) (e : 0 < f z) (u : f z ≤ f v-1) : 0 < g z ∧ g z ≤ f v := by unfold g;split <;> omega
        exact ⟨i,j,a,b,(lo i c d).1,(lo i c d).2,(lo j l r).1,(lo j l r).2,n⟩
      have val : g v = f v := if_neg u
      rw [val] at hv ⊢
      apply Wide.carry A (peak.1.path v hv)
      · intro w p q
        have nw : ¬R w := fun k => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,by omega,by omega⟩))
        exact (show g w=f w from if_neg nw).trans q
      intro h w p q l
      by_cases k : R w
      · have : f w ≠ f v-1 := fun eq => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,q,by omega⟩))
        rw [show g w=f w+1 from if_pos k];omega
      rw [show g w=f w from if_neg k];omega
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
  refine ⟨old.path,?_,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨t,a,b,c⟩ := old.safe _ h
    exact ⟨t,by omega,b,c⟩
  · intro x y xy h l e
    by_cases a : f x ≤ s
    · exact old.low _ _ xy h a e
    exact untie A (fun v h => ori _ _ h h) peak xy (by omega) e (by omega)
  · intro _ x rank two
    by_cases u : 0 < s
    · exact old.first u x rank two
    have keep := two
    obtain ⟨y,z,xy,_,a,_,_⟩ := two
    exact untie A (fun v h => ori _ _ h h) peak xy (by omega) (rank.trans a.symm) (fun _ => keep)
  · intro x z _
    by_cases a : 0 < s
    · exact old.small x z a
    have all : pool f s = univ := by
      ext v
      simp only [pool,mem_filter,mem_univ,true_and,iff_true]
      omega
    have := enroll A peak z (fun p => (a p).elim)
    by_contra! big
    apply this
    unfold FullCert Cert
    rw [all]
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  intro x y z xy pos l
  by_cases a : y < s
  · exact old.fee _ _ z xy pos a
  have b := enroll A peak z (fun _ => by rw [show s=y by omega];exact xy)
  rw [show y=s by omega];exact b

theorem stages (ori : ∀ x y, A x y → ¬ A y x)
    (bd : ∀ s f, Stage A m s f → ∀ v, f v < c) (n : ℕ) :
    ∃ f, Stage A m n f := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ a => by omega,fun _ a => by omega,
      fun _ _ _ a => by omega,fun a => by omega,fun _ _ a => by omega,fun _ _ _ _ a => by omega⟩
  | succ n ih =>
    obtain ⟨h,a⟩ := ih
    let R := (univ : Finset (V → Fin c)).filter fun g => Stage A m n (fun v => (g v).val)
    have nonempty : R.Nonempty :=
      ⟨fun v => ⟨h v,bd n h a v⟩,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
    refine ⟨fun v => (g v).val,advance A ori (s:=n) ⟨(mem_filter.mp hg).2,?_⟩⟩
    intro f ok
    exact top (fun v => ⟨f v,bd n f ok v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
#print axioms untie
#print axioms advance
#print axioms stages
end Rich
end BurrP1.Twin.Spine

/- RichPaint -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}


namespace Rich
open Wide

omit [DecidableEq V] [Fintype V] in
theorem rankColors {n : ℕ} (P : V → Fin n) (f : V → ℕ) (S : Finset V)
    (bound : ∀ v ∈ S, (P v).val < 2 ∨ (P v).val=f v+1) :
    (S.image P).card ≤ (S.image f).card+2 := by
  let T := (S.image P).filter fun y => 2 ≤ y.val
  have h : T.card ≤ (S.image f).card := by
    apply card_le_card_of_injOn (fun y => y.val-1)
    · intro y hy
      obtain ⟨hy,h2⟩ := mem_filter.mp hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨v,hv,by dsimp only;have := bound v hv;omega⟩
    intro y hy z hz eq
    have := (mem_filter.mp hy).2
    have := (mem_filter.mp hz).2
    apply Fin.ext
    dsimp only at eq
    omega
  have t : (S.image P \ T).card ≤ 2 := by
    rw [← card_range 2]
    apply card_le_card_of_injOn Fin.val
    · intro y hy
      have b := mem_sdiff.mp hy
      exact mem_range.mpr (lt_of_not_ge (fun u => b.2 (mem_filter.mpr ⟨b.1,u⟩)))
    intro u _ v _ e
    exact Fin.ext e
  have a := card_sdiff_add_card_inter (S.image P) T
  rw [inter_eq_right.mpr (show T ⊆ S.image P from filter_subset _ _)] at a
  omega

set_option maxHeartbeats 2200000 in
include ori in
theorem reach (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ s f, Stage A m s f ∧ ∃ v, c ≤ f v := by
  by_contra! bd
  obtain ⟨f,ok⟩ := stages A ori bd c
  have cap := bd c f ok
  let H := univ.filter fun x => f x=1
  have thin (x) (h : x ∈ H) : (inc (Thirteen.flip A) H x).card < 2 := by
    have := Wide.single A f x (ok.first (by omega) x (mem_filter.mp h).2) (inc (Thirteen.flip A) H x)
      (fun _ u => ⟨(mem_filter.mp u).2,(mem_filter.mp (mem_filter.mp u).1).2⟩)
    omega
  obtain ⟨w,wp⟩ := cheap (Thirteen.flip A) H thin
  have pw := reverseProper A wp
  let p (x : V) : Fin (2*(m+1)+1) := ⟨if f x=1 then (w x).val else f x+1,by
    have := cap x;have := (w x).isLt;split <;> omega⟩
  have pc : Proper A (Mark f) p := by
    intro x a y b e eq
    have u := (mem_filter.mp a).2
    have v := (mem_filter.mp b).2
    have := congrArg Fin.val eq
    have wx := (w x).isLt
    have wy := (w y).isLt
    dsimp only [p] at this
    split_ifs at this
    · exact pw x (mem_filter.mpr ⟨mem_univ _,by omega⟩) y
        (mem_filter.mpr ⟨mem_univ _,by omega⟩) e (Fin.ext this)
    · omega
    · omega
    rcases ((fromRel_adj _ _ _).mp e).2 with z|z
    · exact ok.low _ _ z (by omega) (cap x).le (by omega)
    exact ok.low _ _ z (by omega) (cap y).le (by omega)
  let B := univ \ Mark f
  let extra := fun x => (Mark f).filter (fun y => A x y)
  let top := fun x => if (extra x).card ≤ 1 then 0 else (extra x).sup f
  let spill := fun x => inc A (Mark f ∩ pool f (top x)) x
  let exc := fun x => (Mark f).filter fun y => A x y ∨ (A y x ∧ f y ≤ top x)
  refine (biPaint (fromRel A) (m:=m+1) (B:=B) (F:=Mark f)
    (Finset.disjoint_left.mpr (fun _ u => (mem_sdiff.mp u).2))
      (inc A B) spill exc p ?_ ?_ ?_ pc).elim ?_
  · intro x a
    have z : f x=0 := Nat.eq_zero_of_not_pos fun h =>
      (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have dis : Disjoint (inc A B x) (spill x) :=
      Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp (mem_filter.mp h).1).2
          (mem_inter.mp (mem_filter.mp t).1).1
    by_cases sm : (extra x).card ≤ 1
    · -- For a single successor charge all incoming vertices separately below.
      have sub : inc A B x ∪ spill x ⊆ inc A univ x := union_subset
        (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
      have h := (card_le_card sub).trans (ok.small x z (by omega))
      rw [card_union_of_disjoint dis] at h
      have e : exc x ⊆ extra x := by
        intro v hv
        obtain ⟨l,j⟩ := mem_filter.mp hv
        have := (mem_filter.mp l).2
        have a : top x=0 := if_pos sm
        exact mem_filter.mpr ⟨l,j.resolve_right (fun h => by omega)⟩
      have := card_image_le (s:=exc x) (f:=p)
      have := card_le_card e
      omega
    obtain ⟨v,hv,w',hw,n⟩ := one_lt_card.mp (by omega : 1 < (extra x).card)
    obtain ⟨y,hy,top'⟩ := (extra x).exists_max_image f ⟨v,hv⟩
    have eq : top x = f y := by
      unfold top;rw [if_neg sm]; exact le_antisymm (Finset.sup_le top') (le_sup hy)
    have pos := (mem_filter.mp (mem_filter.mp hy).1).2
    have need : Wide.Need A f x (f y) := by
      have a := (mem_filter.mp (mem_filter.mp hv).1).2
      have b := (mem_filter.mp (mem_filter.mp hw).1).2
      have := top' v hv
      have := top' w' hw
      refine ⟨⟨y,(mem_filter.mp hy).2,rfl⟩,?_,?_⟩
      · intro h
        exact ⟨v,w',(mem_filter.mp hv).2,(mem_filter.mp hw).2,by omega,by omega,n⟩
      intro h
      exact ⟨v,w',(mem_filter.mp hv).2,(mem_filter.mp hw).2,a,by omega,b,by omega,n⟩
    have bill := ok.fee x (f y) z need pos (cap y)
    have fee : ((exc x).image p).card ≤ f y+2 := by
      apply smallImage
      intro u hu
      obtain ⟨l,j⟩ := mem_filter.mp hu
      have lim : f u ≤ f y := j.elim (fun t => top' u (mem_filter.mpr ⟨l,t⟩)) (fun h => by omega)
      have := (w u).isLt
      dsimp only [p];split <;> omega
    have adj : exc x ⊆ out A (Low f (f y)) x ∪ inc A (Low f (f y)) x := by
      intro u hu
      obtain ⟨l,j⟩ := mem_filter.mp hu
      have a := (mem_filter.mp l).2
      rcases j with h|⟨h,t⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,
          top' u (mem_filter.mpr ⟨l,h⟩)⟩,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,by omega⟩,h⟩)
    have count := (card_image_le (f:=p)).trans ((card_le_card adj).trans (card_union_le _ _))
    have tight : ((exc x).image p).card ≤
        ((out A (Low f (f y)) x).image f).card + 2 + (inc A (Low f (f y)) x).card := by
      have cost := rankColors p f (out A (Low f (f y)) x) (by
        intro v hv
        have := (w v).isLt
        dsimp only [p]
        split <;> omega)
      have e := card_le_card (image_mono (f:=p) adj)
      rw [image_union] at e
      exact e.trans ((card_union_le _ _).trans (Nat.add_le_add cost card_image_le))
    have sub : inc A B x ∪ spill x ⊆ inc A (pool f (f y)) x := by
      apply union_subset
      · apply filter_subset_filter
        intro v hv
        have l : ¬ 0 < f v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
        exact mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩
      apply filter_subset_filter
      intro v hv
      rw [← eq]
      exact (mem_inter.mp hv).2
    have h := card_le_card sub
    rw [card_union_of_disjoint dis] at h
    by_contra! big
    exact bill ⟨⟨by omega,fun _ => by omega⟩,fun _ => by omega⟩
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inl (mem_filter.mpr ⟨a,t⟩))
    exact .inl (mem_filter.mpr ⟨b,t⟩)
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inr (mem_filter.mpr ⟨b,.inl t⟩))
    by_cases h : f y ≤ top x
    · exact .inr (.inr (mem_filter.mpr ⟨b,.inr ⟨t,h⟩⟩))
    exact .inr (.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,.inr (by omega)⟩⟩,t⟩))
  intro g k
  obtain ⟨_,pg⟩ := k
  have all (z : V) : z ∈ B ∪ Mark f := by by_cases a : z ∈ Mark f <;> simp [B,a]
  have col : (fromRel A).Colorable (2*(m+1)+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have lt : 2*(m+1)+2 ≤ 2*(m+1)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

include ori in
theorem fullFork (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, Wide.Good A f ∧ (∃ v, c ≤ f v) ∧ Full A m f := by
  obtain ⟨_,f,ok,h⟩ := reach A ori hc room chi
  refine ⟨f,ok.path,h,?_⟩
  intro x hx
  obtain ⟨q,_,a,b⟩ := ok.safe x hx
  exact ⟨q,a,b⟩

include ori in
theorem longFork (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, Wide.Good A f ∧ (∃ v, c ≤ f v) ∧ Strong A m f := by
  obtain ⟨f,g,h,t⟩ := fullFork A ori hc room chi
  exact ⟨f,g,h,Full.strong A t⟩

#print axioms fullFork
#print axioms rankColors
#print axioms reach
#print axioms longFork
end Rich
end BurrP1.Twin.Spine

/- RichExits -/
namespace BurrP1.Twin.Spine.Rich
open Finset
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop)
  [DecidableRel A] {m s q : ℕ} {x : V} {f : V → ℕ}

theorem split (x : V) (f : V → ℕ) (q : ℕ) :
    (inc A (pool f q) x).card + (inc A (Low f q) x).card = (inc A univ x).card := by
  classical
  have disj : Disjoint (inc A (pool f q) x) (inc A (Low f q) x) := by
    apply disjoint_left.mpr
    intro v hv hu
    have a := (mem_filter.mp (mem_filter.mp hv).1).2
    have b := (mem_filter.mp (mem_filter.mp hu).1).2
    omega
  rw [← card_union_of_disjoint disj]
  congr 1
  ext v
  simp only [inc,pool,Low,mem_union,mem_filter,mem_univ,true_and]
  by_cases a : A v x
  · simp only [a,and_true,iff_true]
    omega
  simp [a]

theorem deficit (h : Strong A m f) (pos : 0 < f x)
    (small : (inc A univ x).card+s ≤ m) :
    ∃ q, 0 < q ∧ q < f x ∧ Cert A m f x q ∧
      2*s+3+(inc A (Low f q) x).card ≤ (out A (Low f q) x).card := by
  obtain ⟨q,lt,hq⟩ := h x pos
  have cnt := split A x f q
  have posq : 0 < q := by have := hq.1; omega
  exact ⟨q,posq,lt,hq,by have := hq.2 posq; omega⟩

theorem distinct (h : Full A m f) (pos : 0 < f x)
    (small : (inc A univ x).card+s ≤ m) :
    ∃ q, 0 < q ∧ q < f x ∧ FullCert A m f x q ∧
      2*s+3+(inc A (Low f q) x).card ≤ (out A (Low f q) x).card ∧
      2*s+1+(inc A (Low f q) x).card ≤ ((out A (Low f q) x).image f).card := by
  obtain ⟨q,lt,hq⟩ := h x pos
  have cnt := split A x f q
  have posq : 0 < q := by have := hq.1.1; omega
  exact ⟨q,posq,lt,hq,by have := hq.1.2 posq; omega,by have := hq.2 posq; omega⟩

theorem ceiling {r : ℕ} (h : Full A m f) (pos : 0 < f x)
    (small : (inc A univ x).card+s ≤ m)
    (low : ∀ y, A x y → 0 < f y → f y < f x → f y < r) :
    ∃ q, 0 < q ∧ q < f x ∧ FullCert A m f x q ∧
      2*s+2+(inc A (Low f q) x).card ≤ r := by
  obtain ⟨t,a,b,c,_,cost⟩ := distinct A h pos small
  have sub : (out A (Low f t) x).image f ⊆ Ico 1 r := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨p,z⟩ := (mem_filter.mp hy).2
    exact mem_Ico.mpr ⟨p,low y e p (lt_of_le_of_lt z b)⟩
  have bound := card_le_card sub
  rw [Nat.card_Ico] at bound
  exact ⟨t,a,b,c,by omega⟩

theorem escape {r : ℕ} (h : Full A m f) (pos : 0 < f x)
    (small : (inc A univ x).card+s ≤ m) (short : r < 2*s+2) :
    ∃ y, A x y ∧ 0 < f y ∧ f y < f x ∧ r ≤ f y := by
  by_contra! none
  obtain ⟨_,_,_,_,lim⟩ := ceiling A h pos small none
  omega

#print axioms split
#print axioms deficit
#print axioms distinct
#print axioms ceiling
#print axioms escape
end BurrP1.Twin.Spine.Rich
