import Sieve
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

set_option maxHeartbeats 1600000 in
theorem richSwitch (A : V → V → Prop) {f : V → ℕ} (ok : Wide.Good A f)
    (r : Fin c) (_len : c=r.val+1+L) (p : Fin c → V)
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (lim : f (p r) ≤ 2*r.val)
    (ceil : ∀ i, f (p i) ≤ r.val+i.val)
    (j : Fin c) (early : j.val < r.val) (enough : r.val < f (p j))
    [DecidableRel A] (t : ℕ) (lt : t < f (p j))
    (large : min r.val t < (out A (Rich.Low f t) (p j)).card) :
    Arm.Candidate A f r (p j) := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro z a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨v,g,k⟩ := (ok z b).1
    exact ⟨v,g,by omega⟩
  obtain ⟨q,qx,qr,qe⟩ := traceRank _ _ _ _ valid (f (p j)-1) (p j) (by omega)
  let u (i : Fin c) : Fin c := ⟨j.val+(i.val-r.val),by omega⟩
  let z := fun i : Fin c =>
    if i.val ≤ r.val then q (f (p j)-1-r.val+i.val) else p (u i)
  have low (i : Fin c) (a : i.val ≤ r.val) :
      f (z i)=f (p j)-1-r.val+i.val+1 := by
    unfold z;rw [if_pos a,qr _ (by omega)]
  have high (i : Fin c) (a : r.val ≤ i.val) : z i=p (u i) := by
    unfold z
    split
    · rw [show f (p j)-1-r.val+i.val=f (p j)-1 by omega,qx,
        show u i=j by apply Fin.ext;dsimp [u];omega]
    rfl
  have up := mono j r (by omega)
  have mid (i : Fin c) (a : r.val < i.val) : f (p j) < f (z i) := by
    rw [high i a.le]
    exact mono _ _ (by dsimp [u];omega)
  let D := univ.filter fun i : Fin c => i.val < min r.val t
  have bound : D.image Fin.val ⊆ range (min r.val t) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (mem_filter.mp hi).2
  have cnt := card_le_card bound
  rw [card_image_of_injective _ Fin.val_injective,card_range] at cnt
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le.trans cnt : (D.image z).card ≤ _) large)
  obtain ⟨yl,edge⟩ := mem_filter.mp hy
  obtain ⟨yp,yt⟩ := (mem_filter.mp yl).2
  have sep (i) : z i ≠ y := by
    intro h
    have ub : f (z i) ≤ t := h.symm ▸ yt
    have b : i.val < r.val := by
      by_contra! n
      rw [high i n] at ub
      have v : j.val ≤ (u i).val := by dsimp [u];omega
      rcases v.eq_or_lt with v|v
      · rw [← Fin.ext v] at ub;omega
      have := mono _ _ v;omega
    rw [low i b.le] at ub
    exact ny (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,h⟩)
  refine ⟨by omega,z,y,?_,yp,by omega,?_,?_,?_,sep,?_,edge⟩
  · rw [high r le_rfl,show u r=j by apply Fin.ext;dsimp [u];omega]
  · intro i
    by_cases h : i.val ≤ r.val
    · rw [low i h];have := ceil j;omega
    rw [high i (by omega)];exact (ceil (u i)).trans (by dsimp [u];omega)
  · intro i
    by_cases b : i.val ≤ r.val
    · rw [low i b];omega
    have := mid i (by omega);omega
  · intro i k lt
    by_cases b : k.val ≤ r.val
    · rw [low k b,low i (by omega)];omega
    by_cases a : i.val ≤ r.val
    · rw [low i a];have := mid k (by omega);omega
    rw [high i (by omega),high k (by omega)]
    exact mono _ _ (by dsimp [u];omega)
  intro i k eq
  by_cases b : k.val ≤ r.val
  · unfold z
    rw [if_pos b,if_pos (by omega),← eq,← Nat.add_assoc]
    exact qe _ (by omega)
  rw [high k (by omega),high i (by omega)]
  exact path _ _ (by dsimp [u];omega)

#print axioms richSwitch
set_option maxHeartbeats 2300000 in
theorem interior (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r K : Fin c) (pos : 0 < K.val) (arm : 0 < L)
    (f : V → ℕ) (safe : Wide.Reserve A m s f) (p : Fin c → V)
    (ceil : ∀ i, f (p i) ≤ r.val+i.val) (positive : ∀ i, 0 < f (p i))
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (pi : Function.Injective (f ∘ p))
    (back : ∀ j K, j.val+L<K.val → A (p j) (p K) → f (p j) ≤ r.val) :
    2*m+3 ≤ 2*(inc A univ (p K) \ Arm.prefixSet K p).card+r.val+K.val+L := by
  obtain ⟨t,_,lt,cnt⟩ := safe (p K) (positive K)
  let B := (univ.filter fun i : Fin c => i.val ≤ K.val).image p
  let I := inc A (pool f t) (p K)
  let U := inc A univ (p K) \ B
  let J := I ∩ B
  let b : Fin c := ⟨K.val-1,by omega⟩
  have bv : b.val+1=K.val := by dsimp [b];omega
  have which (v) (h : v ∈ J) : ∃ j, p j=v ∧ j.val < b.val ∧ t < f (p j) ∧
      (f (p j) ≤ r.val ∨ K.val ≤ j.val+L) := by
    obtain ⟨g,k⟩ := mem_inter.mp h
    obtain ⟨l,e⟩ := mem_filter.mp g
    obtain ⟨j,hj,rfl⟩ := mem_image.mp k
    have jr : j ≠ K := by rintro rfl;exact ori _ _ e e
    have jb : j ≠ b := by rintro rfl;exact ori _ _ (path _ _ bv) e
    have := (mem_filter.mp hj).2
    have early : j.val < b.val := by
      have a : j.val ≠ K.val := fun eq => jr (Fin.ext eq)
      have z : j.val ≠ b.val := fun eq => jb (Fin.ext eq)
      omega
    refine ⟨j,rfl,early,(mem_filter.mp l).2.resolve_left (positive j).ne',?_⟩
    by_contra! no
    exact no.1.not_ge (back j K (by omega) e)
  have fi : Set.InjOn f J := by
    intro v hv u hu eq
    obtain ⟨j,rfl,_⟩ := which _ hv
    obtain ⟨k,rfl,_⟩ := which _ hu
    exact congrArg p (pi eq)
  have strict : J.card ≤ K.val-1 := by
    let D := univ.filter fun j : Fin c => j.val < b.val
    have sub : J ⊆ D.image p := by
      intro v hv
      obtain ⟨j,rfl,h,_⟩ := which _ hv
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    have bound : D.image Fin.val ⊆ range b.val := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (mem_filter.mp hj).2
    have u := (card_le_card sub).trans card_image_le
    have v := card_le_card bound
    rw [card_image_of_injective _ Fin.val_injective,card_range] at v
    omega
  have cap : J.card ≤ r.val-t+(L-1) := by
    let D := univ.filter fun j : Fin c => K.val ≤ j.val+L ∧ j.val < b.val
    have sub : J.image f ⊆ Ioc t r.val ∪ D.image (f ∘ p) := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨j,rfl,u,lo,hi⟩ := which _ hz
      rcases hi with h|h
      · exact mem_union_left _ (mem_Ioc.mpr ⟨lo,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h,u⟩,rfl⟩)
    have bound : D.image Fin.val ⊆ Ico (K.val-L) b.val := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have u := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injOn fi,Nat.card_Ioc] at u
    have v := card_le_card bound
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at v
    have w' : (D.image (f ∘ p)).card ≤ D.card := card_image_le
    omega
  have ub := ceil K
  have upper : J.card ≤ r.val+K.val-1-t := by
    have sub : J.image f ⊆ Ioc t (r.val+K.val-1) := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨j,rfl,u,lo,_⟩ := which _ hz
      have := mono j K (by omega)
      exact mem_Ioc.mpr ⟨lo,by omega⟩
    have := card_le_card sub
    rwa [card_image_of_injOn fi,Nat.card_Ioc] at this
  have bill : 2*J.card+t+2 ≤ r.val+K.val+L := by omega
  have sub : I \ B ⊆ U := sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card sub
  have size : (I \ B).card + J.card = I.card := card_sdiff_add_card_inter I B
  change 2*m+1 ≤ 2*I.card+t at cnt
  change 2*m+3 ≤ 2*U.card+r.val+K.val+L
  omega
#print axioms interior

end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

structure Frame (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) : Prop where
  wp : 0 < f w
  wh : f w ≤ r.val+c-1
  cap : ∀ i, f (p i) ≤ r.val+i.val
  pos : ∀ i, 0 < f (p i)
  mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)
  sep : ∀ i, p i ≠ w
  path : ∀ i j, i.val+1=j.val → A (p j) (p i)
  br : A (p r) w

variable {A : V → V → Prop} {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}

omit [Fintype V] in
theorem Frame.inj (b : Frame A f r p w) : Function.Injective (f ∘ p) := by
  intro i j h
  change f (p i)=f (p j) at h
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact False.elim ((b.mono i j a).ne h)
  · exact Fin.ext a
  exact False.elim ((b.mono j i a).ne h.symm)

set_option maxHeartbeats 2800000 in
theorem select (good : Wide.Good A f) (rr : r.val=3) (reach : ∃ v, c+r.val-1 ≤ f v)
    (o i h : Fin c) (O : o.val=0) (I : i.val=1) (H : h.val=2) :
    ∃ (p : Fin c → V) (w : V), Frame A f r p w ∧
      (∀ v, Arm.Candidate A f r v → f (p r) ≤ f v) ∧
      (1 < f (p o) → ¬ A (p h) (p o) ∧ ¬ A (p h) w) := by
  let S := univ.filter fun x : (Fin c → V) × V => Frame A f r x.1 x.2
  have ex : S.Nonempty := by
    obtain ⟨p,w,_,sep,path,br,bd,wp,wh,mono,_⟩ := Jump.forkTrace A good r (by omega) reach
    exact ⟨(p,w),mem_filter.mpr ⟨mem_univ _,wp,by change f w ≤ _;omega,
      fun j => (bd j).2.1.trans (by omega),fun j => (bd j).1,mono,sep,path,br⟩⟩
  obtain ⟨⟨p,w⟩,inS,minS⟩ := S.exists_min_image (fun x => 4*f (x.1 r)+f (x.1 o)) ex
  have b : Frame A f r p w := (mem_filter.mp inS).2
  have opt (z : Fin c → V) (y : V) (hz : Frame A f r z y) :
      4*f (p r)+f (p o) ≤ 4*f (z r)+f (z o) :=
    minS (z,y) (mem_filter.mpr ⟨mem_univ _,hz⟩)
  clear minS inS ex
  refine ⟨p,w,b,?_,?_⟩
  · rintro v ⟨_,z,y,eq,wp,wh,cap,pos,mo,sep,path,br⟩
    subst v
    have t := opt z y ⟨wp,wh,cap,pos,mo,sep,path,br⟩
    have := cap o
    omega
  intro high
  obtain ⟨a,d,ea,ed,pa,ha,pd,hd,ne⟩ := (good (p o) high).2.2 (by omega)
  obtain ⟨y,ey,py,hy,ny⟩ : ∃ y, A (p o) y ∧ 0 < f y ∧ f y < f (p o) ∧ y ≠ w := by
    by_cases e : a=w
    · exact ⟨d,ed,pd,by omega,by subst w;exact ne.symm⟩
    exact ⟨a,ea,pa,by omega,e⟩
  have less (j) : f y < f (p j) := by
    by_cases eq : j=o
    · rwa [eq]
    exact hy.trans (b.mono o j (by have : j.val ≠ o.val := fun u => eq (Fin.ext u);omega))
  have impossible (n : ℕ) (np : 0 < n)
      (skip : ∀ j k : Fin c, j.val+1=n → k.val=n+1 → A (p k) (p j))
      (tip : ∀ j : Fin c, j.val+1=r.val → r.val≤n → A (p j) w) : False := by
    let u (j : Fin c) : Fin c := ⟨if j.val≤n then j.val-1 else j.val, by split <;> omega⟩
    let z (j : Fin c) := if j.val=0 then y else p (u j)
    have prev (j : Fin c) (a : 0 < j.val) (b' : j.val≤n) : (u j).val+1=j.val := by
      simp only [u,if_pos b'];omega
    have same (j : Fin c) (a : n<j.val) : u j=j := by
      apply Fin.ext;simp [u,show ¬j.val≤n by omega]
    have lt (j k : Fin c) (hj : 0<j.val) (jk : j.val<k.val) : (u j).val<(u k).val := by
      dsimp [u];split_ifs <;> omega
    have fr : Frame A f r z w := by
      refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,?_⟩
      · intro j
        unfold z;split
        · have := b.cap o;omega
        apply (b.cap _).trans;dsimp [u];split <;> omega
      · intro j;unfold z;split
        · exact py
        exact b.pos _
      · intro j k jk
        unfold z;rw [if_neg (show k.val ≠ 0 by omega)]
        split
        · exact less _
        exact b.mono _ _ (lt j k (by omega) jk)
      · intro j;unfold z;split
        · exact ny
        exact b.sep _
      · intro j k jk
        unfold z;rw [if_neg (show k.val ≠ 0 by omega)]
        split
        · rw [show u k=o by apply Fin.ext;have := prev k (by omega) (by omega);omega]
          exact ey
        by_cases a : k.val≤n
        · exact b.path _ _ (by have := prev k (by omega) a;have := prev j (by omega) (by omega);omega)
        rw [same k (by omega)]
        by_cases g : j.val≤n
        · exact skip _ _ (by have := prev j (by omega) g;omega) (by omega)
        rw [same j (by omega)];exact b.path _ _ jk
      unfold z;rw [if_neg (show r.val≠0 by omega)]
      by_cases a : r.val≤n
      · exact tip _ (prev r (by omega) a) a
      rw [same r (by omega)];exact b.br
    have cmp := opt z w fr
    unfold z at cmp
    rw [if_neg (show r.val≠0 by omega),if_pos O] at cmp
    by_cases a : r.val≤n
    · have := b.mono (u r) r (by have := prev r (by omega) a;omega)
      omega
    rw [same r (by omega)] at cmp;omega
  constructor
  · intro e
    apply impossible 1 (by omega) _ (by intros;omega)
    intro j k jn kn
    rw [show j=o by apply Fin.ext;omega,show k=h by apply Fin.ext;omega]
    exact e
  intro e
  apply impossible c (by omega) (by intros;omega)
  intro j jr _
  rw [show j=h by apply Fin.ext;omega]
  exact e
#print axioms Frame.inj
#print axioms select
end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x)
  (good : Wide.Good A f) (strong : Rich.Strong A m f) (rr : r.val=3)
  (budget : c+d=m+2) (b : Frame A f r p w)
  (mn : ∀ v, Arm.Candidate A f r v → f (p r) ≤ f v)

omit [Fintype V] in
theorem two {B J : Finset V} {x y : V} (size : B.card≤c+1) (sub : J⊆B)
    (hx : x ∈ B) (nx : x ∉ J) (hy : y ∈ B) (ny : y ∉ J) (ne : x≠y) :
    J.card+1 ≤ c := by
  have H : y ∈ B.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have k : J ⊆ (B.erase x).erase y := by
    intro v a
    exact mem_erase.mpr ⟨by rintro rfl;exact ny a,mem_erase.mpr ⟨by rintro rfl;exact nx a,sub a⟩⟩
  have := card_le_card k
  have := card_erase_add_one hx
  have := card_erase_add_one H
  omega

include ori strong budget in
theorem short {B : Finset V} (size : B.card≤c+1) {x : V} (inB : x∈B) (pos : 0<f x)
    (bad : (inc A univ x \ B).card+1<d) :
    ∃ t, 0<t ∧ t<f x ∧ (inc A univ x).card≤m ∧
      (t≤2 → ∀ y∈B, y≠x → y∈inc A (pool f t) x) ∧
      2*c+1 ≤ 2*((inc A (pool f t) x) ∩ B).card+t := by
  obtain ⟨t,_,lt,cnt⟩ := Rich.reserve A strong x pos
  let I := inc A (pool f t) x
  let J := I ∩ B
  have small (S : Finset V) : (inc A S x ∩ B).card ≤ c := by
    have sub : inc A S x ∩ B ⊆ B.erase x := by
      intro y hy
      have e := (mem_filter.mp (mem_inter.mp hy).1).2
      exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,(mem_inter.mp hy).2⟩
    have := card_le_card sub
    have := card_erase_add_one inB
    omega
  have sub : I \ B ⊆ inc A univ x \ B := sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card sub
  have v := card_sdiff_add_card_inter I B
  have u := small (pool f t)
  change J.card ≤ c at u
  change _ + J.card = I.card at v
  change 2*m+1 ≤ 2*I.card+t at cnt
  have bill : 2*c+1 ≤ 2*J.card+t := by omega
  refine ⟨t,by omega,lt,?_,?_,bill⟩
  · have := card_sdiff_add_card_inter (inc A univ x) B
    have := small univ
    omega
  intro lo y hy ne
  by_contra no
  have N : x∉J := by
    intro a
    have e := (mem_filter.mp (mem_inter.mp a).1).2
    exact ori _ _ e e
  have := two size (inter_subset_right : J⊆B) inB N hy (fun a => no (mem_inter.mp a).1) ne.symm
  change J.card+1 ≤ c at this
  omega

set_option maxHeartbeats 2000000 in
include ori good strong budget b mn rr in
theorem tip (o i h : Fin c) (O : o.val=0) (I : i.val=1) (_H : h.val=2)
    (avoid : 1 < f (p o) → ¬ A (p h) w) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+1 := by
  let B := insert w (univ.image p)
  have sz : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have within (j) : p j ∈ B := mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
  by_contra! bad
  obtain ⟨t,pt,lt,_,all',bill⟩ := short ori strong budget sz (mem_insert_self _ _) b.wp bad
  by_cases a : t≤2
  · have eq := (mem_filter.mp (mem_filter.mp (all' a _ (within o) (b.sep _))).1).2
    have := b.pos o
    exact avoid (by omega) (mem_filter.mp (all' a _ (within h) (b.sep _))).2
  let J := inc A (pool f t) w ∩ B
  have elem (x) (hx : x ∈ J) : x ∈ univ.image p ∧ t < f x ∧ A x w := by
    obtain ⟨v,hv⟩ := mem_inter.mp hx
    obtain ⟨k,e⟩ := mem_filter.mp v
    have ix := (mem_insert.mp hv).resolve_left (show x≠w by rintro rfl;exact ori _ _ e e)
    refine ⟨ix,?_,e⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp ix
    exact (mem_filter.mp k).2.resolve_left (b.pos j).ne'
  have sub : J.image f ⊆ Ioc t (c+2) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨q,u,_⟩ := elem _ hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp q
    have := b.cap j
    exact mem_Ioc.mpr ⟨u,by omega⟩
  have inj : Set.InjOn f J := by
    intro x hx y hy eq
    obtain ⟨j,_,rfl⟩ := mem_image.mp (elem _ hx).1
    obtain ⟨k,_,rfl⟩ := mem_image.mp (elem _ hy).1
    exact congrArg p (b.inj eq)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioc] at bound
  change 2*c+1 ≤ 2*J.card+t at bill
  have := b.wh
  have t3 : t=3 := by omega
  have no0 : p o ∉ J := fun e => by have := (elem _ e).2.1;have := b.cap o;omega
  have no1 : p i ∉ J := by
    intro e
    obtain ⟨_,high,ed⟩ := elem _ e
    have lim := b.cap i
    obtain ⟨z,eq,br,sep,path,bd,mo,_⟩ := Drift.highSwitch A f good r w (p i) p b.sep b.path
      (fun j => ⟨b.pos j,by have := b.cap j;omega⟩) b.mono i (by omega) rfl ed (by omega) (by omega)
    exact (b.mono i r (by omega)).not_ge (mn _ ⟨by omega,z,w,eq,b.wp,b.wh,
      fun j => (bd j).2.trans (by omega),fun j => (bd j).1,mo,sep,path,br⟩)
  have sz' : (univ.image p).card≤(c-1)+1 := card_image_le.trans (by simp;omega)
  have := two sz' (show J⊆univ.image p from fun x hx => (elem x hx).1)
    (mem_image_of_mem p (mem_univ o)) no0 (mem_image_of_mem p (mem_univ i)) no1
    (fun e => (b.mono o i (by omega)).ne (congrArg f e))
  omega
#print axioms two
#print axioms short
#print axioms tip
end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x)
  (good : Wide.Good A f) (strong : Rich.Strong A m f) (rr : r.val=3)
  (budget : c+d=m+2) (b : Frame A f r p w)
  (mn : ∀ v, Arm.Candidate A f r v → f (p r) ≤ f v)


set_option maxHeartbeats 2000000 in
include ori good strong budget b mn rr in
theorem early (o i h : Fin c) (O : o.val=0) (I : i.val=1) (H : h.val=2)
    (avoid : 1 < f (p o) → ¬ A (p h) (p o)) :
    let B := insert w (univ.image p)
    d ≤ (inc A univ (p o) \ B).card+1 ∧ d ≤ (inc A univ (p i) \ B).card+1 ∧
    d ≤ (inc A univ (p h) \ B).card := by
  intro B
  have sz : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have within (j) : p j ∈ B := mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
  have oi := b.mono o i (by omega)
  have ih := b.mono i h (by omega)
  have po := b.pos o
  have co := b.cap o
  have high (j : Fin c) (below : j.val<r.val) (enough : 3<f (p j))
      (small : (inc A univ (p j)).card ≤ m) :
      (inc A univ (p j)).card = m ∧ ¬ A (p o) (p j) := by
    obtain ⟨t,_,lt,_,out'⟩ := Rich.deficit A strong (b.pos j) (s:=m-(inc A univ (p j)).card) (by omega)
    have cnt : (out A (Rich.Low f t) (p j)).card ≤ min r.val t := by
      by_contra! large
      exact (b.mono _ _ below).not_ge (mn _ (richSwitch A good r (L:=c-4) (by omega) p b.mono b.path
        ((b.cap r).trans (by omega)) b.cap j below (by omega) t lt large))
    refine ⟨by omega,fun edge => ?_⟩
    have hit : p o ∈ inc A (Rich.Low f t) (p j) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,po,by omega⟩,edge⟩
    have := card_pos.mpr ⟨_,hit⟩
    omega
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    obtain ⟨t,pt,lt,_,all',_⟩ := short ori strong budget sz (within o) po bad
    exact avoid (by omega) (mem_filter.mp (all' (by omega) _ (within h)
      (fun eq => (oi.trans ih).ne (congrArg f eq.symm)))).2
  · by_contra! bad
    obtain ⟨t,pt,lt,sm,all',_⟩ := short ori strong budget sz (within i) (b.pos i) bad
    have e := b.path o i (by omega)
    have no : p o ∉ inc A univ (p i) := fun a => ori _ _ e (mem_filter.mp a).2
    have tall : 3 < f (p i) := by
      by_contra! low
      exact ori _ _ e (mem_filter.mp (all' (by omega) _ (within o) (fun eq => oi.ne (congrArg f eq)))).2
    have eq := (high i (by omega) tall sm).1
    have notself : p i ∉ inc A univ (p i) := fun a => ori _ _ (mem_filter.mp a).2 (mem_filter.mp a).2
    have k := two sz (inter_subset_right : inc A univ (p i) ∩ B ⊆ B) (within i)
      (fun a => notself (mem_inter.mp a).1) (within o) (fun a => no (mem_inter.mp a).1)
      (fun a => oi.ne (congrArg f a.symm))
    have := card_sdiff_add_card_inter (inc A univ (p i)) B
    omega
  by_contra! bad
  have bound (U : Finset V) (no : p i ∉ U) (ns : p h ∉ U) :
      (U ∩ B).card+1≤c :=
    two sz inter_subset_right (within i) (fun a => no (mem_inter.mp a).1)
      (within h) (fun a => ns (mem_inter.mp a).1) (fun a => ih.ne (congrArg f a))
  have bound' (S : Finset V) : (inc A S (p h) ∩ B).card + 1 ≤ c :=
    bound _ (fun a => ori _ _ (b.path i h (by omega)) (mem_filter.mp a).2)
      (fun a => ori _ _ (mem_filter.mp a).2 (mem_filter.mp a).2)
  have eq := card_sdiff_add_card_inter (inc A univ (p h)) B
  have := bound' univ
  have sm : (inc A univ (p h)).card ≤ m := by omega
  obtain ⟨t,pt,lt,cert,_⟩ := Rich.deficit A strong (b.pos h) (s:=0) (by omega)
  have sub : inc A (pool f t) (p h) \ B ⊆ inc A univ (p h) \ B :=
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have n : p o ∉ inc A (pool f t) (p h) := by
    intro a
    have aa := (mem_filter.mp (mem_filter.mp a).1).2
    exact (high h (by omega) (by omega) sm).2 (mem_filter.mp a).2
  have hh : p h ∈ B.erase (p i) := mem_erase.mpr ⟨fun a => ih.ne (congrArg f a.symm),within h⟩
  have oo : p o ∈ (B.erase (p i)).erase (p h) :=
    mem_erase.mpr ⟨fun e => (oi.trans ih).ne (congrArg f e),mem_erase.mpr ⟨fun e => oi.ne (congrArg f e),within o⟩⟩
  have cap : inc A (pool f t) (p h) ∩ B ⊆ ((B.erase (p i)).erase (p h)).erase (p o) := by
    intro v hv
    have a := (mem_inter.mp hv).1
    have e := (mem_filter.mp a).2
    exact mem_erase.mpr ⟨by rintro rfl;exact n a,mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,
      mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (b.path i h (by omega)) e,(mem_inter.mp hv).2⟩⟩⟩
  have := card_erase_add_one (within i)
  have := card_erase_add_one hh
  have := card_erase_add_one oo
  have := card_le_card cap
  have := card_le_card sub
  have := card_sdiff_add_card_inter (inc A (pool f t) (p h)) B
  have := cert.1
  by_cases tall : 3<f (p h)
  · have := (high h (by omega) tall sm).1
    have ns : p o ∉ inc A univ (p h) := fun a => (high h (by omega) tall sm).2 (mem_filter.mp a).2
    have cap' : inc A univ (p h) ∩ B ⊆ ((B.erase (p i)).erase (p h)).erase (p o) := by
      intro v hv
      have a := (mem_inter.mp hv).1
      have e := (mem_filter.mp a).2
      exact mem_erase.mpr ⟨by rintro rfl;exact ns a,mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,
        mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (b.path i h (by omega)) e,(mem_inter.mp hv).2⟩⟩⟩
    have := card_le_card cap'
    omega
  omega
#print axioms early
end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

set_option maxHeartbeats 2400000 in
theorem prepared (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : r.val=3) (budget : c+d=m+2) (f : V → ℕ) (good : Wide.Good A f)
    (strong : Rich.Strong A m f) (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Frame A f r p w ∧
      let B := insert w (univ.image p)
      (∀ x : Wide.Base c, d ≤ (inc A univ (Sum.elim p (fun _ => w) x) \ B).card+1) ∧
      (∀ j : Fin c, j.val=2 ∨ j=r ∨ j.val+1=c →
        d ≤ (inc A univ (p j) \ B).card) ∧
      ∀ j : Fin c, j.val=1 → d ≤ (inc A univ (p j) \ B).card ∨ A w (p j) := by
  let o : Fin c := ⟨0,by omega⟩
  let i : Fin c := ⟨1,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  obtain ⟨p,w,b,mn,avoid⟩ := select good rr reach o i h rfl rfl rfl
  obtain ⟨a0,a1,a2⟩ := early ori good strong rr budget b mn o i h rfl rfl rfl (fun a => (avoid a).1)
  have aw := tip ori good strong rr budget b mn o i h rfl rfl rfl (fun a => (avoid a).2)
  let B := insert w (univ.image p)
  have safe := Rich.reserve A strong
  have incl (j) : p j ∈ univ.image p := mem_image_of_mem p (mem_univ j)
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+r.val-1 := ⟨b.pos i,by have := b.cap i;omega⟩
  have main (j : Fin c) (big : 2≤j.val) :
      d ≤ (inc A univ (p j) \ B).card+1 ∧
      (j=r → d ≤ (inc A univ (p j) \ B).card) := by
    let y : Fin c := ⟨j.val-1,by omega⟩
    let z : Fin c := ⟨j.val-2,by omega⟩
    have Y : y.val+1=j.val := by dsimp [y];omega
    have Z : z.val+1=y.val := by dsimp [z,y];omega
    obtain ⟨one,two'⟩ := Jump.inside A ori f safe p b.inj fit (p j) (p y) (p z) w
      (incl j) (incl y) (incl z) (b.path _ _ Y)
      (b.mono z y (by omega)) (b.mono y j (by omega)) (a:=0) (d:=d) (by omega)
    unfold B
    refine ⟨by omega,?_⟩
    intro eq
    have := two' (by rw [eq];exact b.br)
    omega
  have force (j : Fin c) (hj : j.val=1) : d ≤ (inc A univ (p j) \ B).card ∨ A w (p j) := by
    by_contra! bad
    have oi := b.mono o j (by dsimp [o];omega)
    have e := b.path o j (by dsimp [o];omega)
    have small (S : Finset V) : (inc A S (p j) ∩ B).card+2 ≤ c := by
      have sz : (univ.image p).card ≤ (c-1)+1 := card_image_le.trans (by simp;omega)
      have sub : inc A S (p j) ∩ B ⊆ univ.image p := by
        intro v hv
        exact (mem_insert.mp (mem_inter.mp hv).2).resolve_left (by
          rintro rfl;exact bad.2 (mem_filter.mp (mem_inter.mp hv).1).2)
      have := two sz sub (incl o) (fun a => ori _ _ e (mem_filter.mp (mem_inter.mp a).1).2)
        (incl j) (fun a => by have t := (mem_filter.mp (mem_inter.mp a).1).2;exact ori _ _ t t)
        (fun a => oi.ne (congrArg f a))
      omega
    have := card_sdiff_add_card_inter (inc A univ (p j)) B
    have := small univ
    obtain ⟨t,_,lt,cert,exits⟩ := Rich.deficit A strong (b.pos j) (s:=1) (by omega)
    have s1 := Rich.split A (p j) f t
    have cnt := cert.1
    exact (b.mono j r (by omega)).not_ge (mn _ (richSwitch A good r (L:=c-4) (by omega) p b.mono b.path
      ((b.cap r).trans (by omega)) b.cap j (by omega) (by omega) t lt (by omega)))
  refine ⟨p,w,b,?_,?_,force⟩
  · rintro (j|v)
    · by_cases j0 : j.val=0
      · rw [show j=o from Fin.ext j0];exact a0
      by_cases j1 : j.val=1
      · rw [show j=i from Fin.ext j1];exact a1
      exact (main j (by omega)).1
    exact aw
  intro j e
  rcases e with e|e|last
  · rw [show j=h from Fin.ext e];exact a2
  · exact (main j (by rw [e];omega)).2 e
  by_cases piv : j=r
  · exact (main j (by omega)).2 piv
  let L := c-4
  have len : c=r.val+1+L := by dsimp [L];omega
  have arm : 0<L := by have : j.val ≠ r.val := fun a => piv (Fin.ext a);omega
  have back (u v : Fin c) (far : u.val+L<v.val) (ed : A (p u) (p v)) : f (p u) ≤ r.val := by
    by_contra! no
    exact (b.mono u r (by omega)).not_ge (mn _ (Arm.switch A good r len p b.mono b.path
      ((b.cap r).trans (by omega)) b.cap v u (by omega) far no ed))
  have bound := Arm.outside A ori r j len (by omega) arm budget p w b.br
    (interior A ori r j (by omega) arm f safe p b.cap b.pos b.mono b.path b.inj back)
  rw [if_neg piv] at bound
  omega

omit [Fintype V] in
theorem hall (F : Fin d → Finset V) (one : ∀ z, d ≤ (F z).card+1)
    (full : d=0 ∨ ∃ z, d ≤ (F z).card) :
    ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ F z := by
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro J
  by_cases a : J.Nonempty
  · obtain ⟨z,hz⟩ := a
    have get (y) (hy : y∈J) : (F y).card ≤ (J.biUnion F).card :=
      card_le_card (subset_biUnion_of_mem F hy)
    have := get z hz
    have := one z
    by_cases eq : J=univ
    · have sz : J.card=d := by simp [eq]
      rcases full with h|⟨y,h⟩
      · omega
      have := get y (by simp [eq])
      omega
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ J,eq⟩)
    rw [card_univ,Fintype.card_fin] at this
    omega
  simp [not_nonempty_iff_eq_empty.mp a]

def FitsHere (A : V → V → Prop) [DecidableRel A] (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ (p : Fin c → V) (w : V) (l : Fin d → V), Function.Injective p ∧
    (∀ j, p j ≠ w) ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
    Function.Injective l ∧ ∀ z, l z ∈ inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)

theorem direct (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : r.val=3) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (rich : d=0 ∨ ∃ z j, u z=Sum.inl j ∧ (j.val=2 ∨ j=r ∨ j.val+1=c)) :
    FitsHere A r u := by
  let m := c+d-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by unfold m;omega]
  obtain ⟨f,g,h,t⟩ := Rich.longFork A ori (c:=c+r.val-1) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,b,one,all',_⟩ := prepared A ori r rr (d:=d) (by unfold m;omega) f g t h
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  have full : d=0 ∨ ∃ z, d ≤ (F z).card := by
    rcases rich with eq|⟨z,j,e,a⟩
    · exact .inl eq
    right
    refine ⟨z,?_⟩
    unfold F;rw [e];exact all' _ a
  obtain ⟨l,li,le⟩ := hall F (fun z => one (u z)) full
  exact ⟨p,w,l,Function.Injective.of_comp b.inj,b.sep,b.path,b.br,li,le⟩
#print axioms prepared
#print axioms hall
#print axioms direct
end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

-- Reinterpret the old source as the first attached leaf.
set_option maxHeartbeats 2000000 in
theorem shorten (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : r.val=3) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : 4<c) (empty : ∀ z j, u z=Sum.inl j → j.val+1≠c) : FitsHere A r u := by
  let n := c-1
  have eq : c=n+1 := by unfold n;omega
  let top : Fin n := ⟨n-1,by omega⟩
  let R : Fin n := ⟨r.val,by omega⟩
  let crop (x : Wide.Base c) : Wide.Base n := Sum.elim
    (fun i => Sum.inl (if a : i.val<n then (⟨i.val,a⟩ : Fin n) else top)) Sum.inr x
  let v : Fin (d+1) → Wide.Base n := Fin.cons (Sum.inl top) (crop ∘ u)
  have ch : ((2*(n+(d+1)) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show n+(d+1)=c+d by omega]
  obtain ⟨p,w,l,pi,sep,path,br,li,le⟩ := direct A ori R rr v ch
    (.inr ⟨0,top,by simp [v],.inr (.inr (by dsimp [top];omega))⟩)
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
end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

set_option maxHeartbeats 2000000 in
theorem rotate (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : r.val=3) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (both : (∃ z j, u z=Sum.inl j ∧ j.val=1) ∧ ∃ z, u z=Sum.inr ()) :
    FitsHere A r u := by
  let m := c+d-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by unfold m;omega]
  obtain ⟨f,g,a,t⟩ := Rich.longFork A ori (c:=c+r.val-1) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,b,one,full,force⟩ := prepared A ori r rr (d:=d) (by unfold m;omega) f g t a
  let B := insert w (univ.image p)
  have pi : Function.Injective p := Function.Injective.of_comp b.inj
  obtain ⟨⟨z,i,ez,hi⟩,y,ey⟩ := both
  rcases force i hi with done|edge
  · let F (j : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u j)) \ B
    obtain ⟨l,li,le⟩ := hall F (fun j => one (u j)) (.inr ⟨z,by unfold F;rw [ez];exact done⟩)
    exact ⟨p,w,l,pi,b.sep,b.path,b.br,li,le⟩
  let h : Fin c := ⟨2,by omega⟩
  have H : h.val=2 := rfl
  let q (j : Fin c) := if j=h then w else p j
  have qi : Function.Injective q := by
    intro j k e
    unfold q at e
    split_ifs at e
    · exact by subst j;subst k;rfl
    · exact False.elim (b.sep _ e.symm)
    · exact False.elim (b.sep _ e)
    exact pi e
  have sep (j) : q j ≠ p h := by
    unfold q
    split
    · exact (b.sep _).symm
    next n => exact fun e => n (pi e)
  have path (j k : Fin c) (e : j.val+1=k.val) : A (q k) (q j) := by
    unfold q;split_ifs
    · subst j;subst k;omega
    · subst k;rw [show j=i by apply Fin.ext;omega];exact edge
    · subst j;rw [show k=r by apply Fin.ext;omega];exact b.br
    exact b.path j k e
  have br : A (q r) (p h) := by
    unfold q;rw [if_neg (show r≠h by intro e;have := congrArg Fin.val e;omega)]
    exact b.path _ _ (by omega)
  have eq : insert (p h) (univ.image q) = B := by
    ext v
    constructor
    · intro hv
      rcases mem_insert.mp hv with e|e
      · subst v;exact mem_insert_of_mem (mem_image_of_mem p (mem_univ h))
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      unfold q;split
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
    intro hv
    rcases mem_insert.mp hv with e|e
    · subst v;exact mem_insert_of_mem (mem_image.mpr ⟨h,mem_univ _,by simp [q]⟩)
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    by_cases n : j=h
    · rw [n];exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,by simp [q,n]⟩)
  let F (j : Fin d) := inc A univ (Sum.elim q (fun _ => p h) (u j)) \ B
  have cap (j) : d ≤ (F j).card+1 := by
    unfold F
    cases u j with
    | inr _ => exact one (.inl h)
    | inl k =>
      change d ≤ (inc A univ (q k) \ B).card+1
      unfold q;split
      · exact one (.inr ())
      exact one (.inl k)
  obtain ⟨l,li,le⟩ := hall F cap (.inr ⟨y,by unfold F;rw [ey];exact full h (.inl H)⟩)
  exact ⟨q,p h,l,qi,sep,path,br,li,fun j => by rw [eq];exact le j⟩

def RangeOK (c : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  4<c ∨ d=0 ∨ (∃ z j, u z=Sum.inl j ∧ 2≤j.val) ∨
    ((∃ z j, u z=Sum.inl j ∧ j.val=1) ∧ ∃ z, u z=Sum.inr ())

theorem three (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : r.val=3) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : RangeOK c u) : FitsHere A r u := by
  by_cases occ : ∃ z j, u z=Sum.inl j ∧ j.val+1=c
  · obtain ⟨z,j,e,je⟩ := occ
    exact direct A ori r rr u chi (.inr ⟨z,j,e,.inr (.inr je)⟩)
  by_cases more : 4<c
  · exact shorten A ori r rr u chi more (fun z j e je => occ ⟨z,j,e,je⟩)
  rcases covered with big|eq|⟨z,j,e,lo⟩|both
  · omega
  · exact direct A ori r rr u chi (.inl eq)
  · exact direct A ori r rr u chi (.inr ⟨z,j,e,by
      by_cases k : j.val=2
      · exact .inl k
      exact .inr (.inl (Fin.ext (by omega)))⟩)
  exact rotate A ori r rr u chi both
#print axioms rotate
#print axioms three
end BurrP1.Twin.Spine.Trio
namespace BurrP1.Twin.Spine.Trio
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    r.val=3 ∧ RangeOK c u ∧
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
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := three E.Adj ori r rr u ch covered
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
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Sieve.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp x y


#print axioms reduce
end BurrP1.Twin.Spine.Trio
