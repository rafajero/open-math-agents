import Offset
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

set_option maxHeartbeats 2600000 in
theorem walk (P : ℕ → Prop) [DecidablePred P] (R T H K L : ℕ)
    (pos : 1≤H) (room : 3*H≤K) (wide : R+H+2≤K) (first : P R)
    (span : 2*T+H≤L) (span' : T+2*H≤L)
    (dense : ∀ j, j≤L → P (j+R) → ∀ u v, j≤u → u≤v → v≤j+K →
      v≤u+H+((Ico u v).filter P).card) :
    ∃ j, j≤L ∧ P (j+R) ∧ T≤((range j).filter P).card := by
  let hits := fun j => ((range j).filter P).card
  let S := (range (L+1)).filter fun j => P (j+R) ∧
    j+2*T+H≤L+2*hits j ∧ j+T+2*H≤L+hits j
  have base : 0∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using first,by omega,by omega⟩
  obtain ⟨j,m,mx⟩ := S.exists_max_image id ⟨0,base⟩
  obtain ⟨lo,p,z,w⟩ := mem_filter.mp m
  have := mem_range.mp lo
  by_cases ok : T≤hits j
  · exact ⟨j,by omega,p,ok⟩
  let v := if T≤hits j+2*H then T-hits j+H else 2*H
  have a : j+v+H≤L := by unfold v;split <;> omega
  have b : 0<v ∧ v≤K := by unfold v;split <;> omega
  let D := (range (j+v+H+1)).filter (fun i => P (i+R))
  obtain ⟨i,u,top⟩ := D.exists_max_image id ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩⟩
  have ji : j ≤ i := top j (mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩)
  obtain ⟨it,e⟩ := mem_filter.mp u
  have := mem_range.mp it
  have far : j+v ≤ i := by
    by_contra! sm
    have emp : (Ico (i+R+1) (i+R+H+2)).filter P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k h
      obtain ⟨t,pk⟩ := mem_filter.mp h
      obtain ⟨l,h⟩ := mem_Ico.mp t
      have win : k-R ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [show k-R+R=k by omega];exact pk⟩
      have : k-R ≤ i := top _ win
      omega
    have hh := dense i (by omega) e (i+R+1) (i+R+H+2) (by omega) (by omega) (by omega)
    rw [emp,card_empty] at hh;omega
  have bound : i≤L := by omega
  by_cases ok' : T≤hits i
  · exact ⟨i,bound,e,ok'⟩
  let t := min i (j+K)
  have h := dense j (by omega) p j t le_rfl (by unfold t;omega) (min_le_right _ _)
  have sub : (range j).filter P ∪ (Ico j t).filter P ⊆ (range i).filter P := by
    apply union_subset (filter_subset_filter _ (range_mono ji))
    intro k a
    obtain ⟨l,g⟩ := mem_filter.mp a
    have := (mem_Ico.mp l).2
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold t at *;omega),g⟩
  have dis : Disjoint ((range j).filter P) ((Ico j t).filter P) := by
    apply Finset.disjoint_left.mpr
    intro k l r
    exact (not_lt.mpr (mem_Ico.mp (mem_filter.mp r).1).1) (mem_range.mp (mem_filter.mp l).1)
  have ct := card_le_card sub
  rw [card_union_of_disjoint dis] at ct
  change hits j+_≤hits i at ct
  have gain : hits j+t≤hits i+j+H := by omega
  have more : i∈S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),e,?_⟩
    unfold t at gain
    have cap : i≤j+v+H := by omega
    unfold v at far cap
    split_ifs at far cap <;> omega
  have : i ≤ j := mx _ more
  omega
#print axioms walk

end BurrP1.Twin.Spine.Trail
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

set_option maxHeartbeats 2300000 in
theorem external (A : V → V → Prop) [DecidableRel A] (w : V) (q : ℕ → V) (R T H K L : ℕ)
    (pos : 1≤H) (room : 3*H≤K) (wide : R+H+2≤K) (first : A (q R) w)
    (span : 2*T+H≤L) (span' : T+2*H≤L)
    (inj : ∀ i j, i<K+L → j<K+L → q i=q j → i=j) (total : K+T≤(inc A univ w).card+H+1) :
    ∃ j, j≤L ∧ A (q (j+R)) w ∧ T≤(inc A univ w \ (Ico j (j+K)).image q).card := by
  let P := fun i => A (q i) w
  let U := inc A univ w
  by_contra! absent
  have dense (j : ℕ) (lo : j≤L) (a : P (j+R)) (u v : ℕ) (uj : j≤u) (uv : u≤v) (vk : v≤j+K) :
      v≤u+H+((Ico u v).filter P).card := by
    let W := Ico j (j+K)
    let F := Ico u v
    let M := W.image q
    have sub : U ∩ M ⊆ ((W \ F) ∪ F.filter P).image q := by
      intro x ax
      obtain ⟨z,l⟩ := mem_inter.mp ax
      obtain ⟨i,k,rfl⟩ := mem_image.mp l
      apply mem_image_of_mem
      by_cases h : i∈F
      · exact mem_union_right _ (mem_filter.mpr ⟨h,(mem_filter.mp z).2⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨k,h⟩)
    have tw : F ⊆ W := by
      intro i h
      obtain ⟨l,r⟩ := mem_Ico.mp h
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have := ((card_le_card sub).trans card_image_le).trans (card_union_le _ _)
    have := card_sdiff_add_card_eq_card tw
    have := card_sdiff_add_card_inter U M
    have : W.card=K := by unfold W;rw [Nat.card_Ico];omega
    have : F.card=v-u := by unfold F;rw [Nat.card_Ico]
    have : (U \ M).card<T := absent j lo a
    change K+T≤U.card+H+1 at total
    change v≤u+H+(F.filter P).card
    omega
  obtain ⟨j,b,h,t⟩ := walk P R T H K L pos room wide first span span' dense
  let S := (range j).filter P
  have ix : Set.InjOn q S := by
    intro i a k c eq
    have := mem_range.mp (mem_filter.mp a).1
    have := mem_range.mp (mem_filter.mp c).1
    exact inj i k (by omega) (by omega) eq
  have sub : S.image q ⊆ U \ (Ico j (j+K)).image q := by
    intro v a
    obtain ⟨i,k,rfl⟩ := mem_image.mp a
    have := mem_range.mp (mem_filter.mp k).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2⟩,?_⟩
    intro hit
    obtain ⟨z,f,eq⟩ := mem_image.mp hit
    obtain ⟨l,g⟩ := mem_Ico.mp f
    have := inj _ _ (by omega) (by omega) eq
    omega
  have sz := card_le_card sub
  rw [card_image_of_injOn ix] at sz
  exact (absent _ b h).not_ge (t.trans sz)
#print axioms external

end BurrP1.Twin.Spine.Trail
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

variable (tight : Tight A f r p w)
set_option maxHeartbeats 2800000 in
include good safe rr b tight in
theorem fee (size : L+d=m+2) (long : r.val+4≤L)
    (q : ℕ → V) (index : ℕ → Fin c) (val : ∀ i, i<r.val → (index i).val=i)
    (eq : ∀ i, q i=p (index i))
    (bad : (inc A univ w \ (range (L+1)).image q).card+1<d) :
    L+d≤(inc A univ w).card+(r.val-1)/2+1 := by
  let B := (range (L+1)).image q
  have lack : (inc A univ w \ B).card+1<d := by unfold B;omega
  obtain ⟨t,_,lt,cnt⟩ := safe w b.wp
  have bill : 2*L+2≤2*(inc A (pool f t) w ∩ B).card+t+1 := by
    have sub : inc A (pool f t) w \ B ⊆ inc A univ w \ B :=
      sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
    have := card_le_card sub
    have := card_sdiff_add_card_inter (inc A (pool f t) w) B
    omega
  let E := (range r.val).filter (fun i => t<f (q i) ∧ A (q i) w)
  let S := inc A (pool f t) w ∩ B
  change 2*L+2≤2*S.card+t+1 at bill
  have sub : S ⊆ (E ∪ Ico r.val (L+1)).image q := by
    intro v hv
    obtain ⟨i,a,rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    have hi := mem_range.mp a
    apply mem_image_of_mem
    by_cases low : i<r.val
    · obtain ⟨v,e⟩ := mem_filter.mp (mem_inter.mp hv).1
      have pos : 0<f (q i) := by rw [eq];exact b.pos _
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr low,(mem_filter.mp v).2.resolve_left pos.ne',e⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hi⟩)
  have num := ((card_le_card sub).trans card_image_le).trans (card_union_le _ _)
  rw [Nat.card_Ico] at num
  have bound : t≤r.val-2 := by
    by_contra! high
    obtain ⟨one,none⟩ := earlyCount good rr b tight q index val eq t lt (by omega)
    change E.card≤1 at one
    have := tight.1
    have z : E.card=0 := none (by omega)
    omega
  have sub' : inc A (pool f t) w ⊆ inc A univ w := filter_subset_filter _ (subset_univ _)
  have := card_le_card sub'
  omega
#print axioms fee

end BurrP1.Twin.Spine.Trail
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)
set_option maxHeartbeats 2800000 in
theorem displace (ori : ∀ x y, A x y → ¬ A y x) (r : Fin c) (room : 3*((r.val-1)/2)≤c+1) (hr : 5≤r.val) (wide : r.val+(r.val-1)/2+2≤c+1)
    (span : 2*(d-1)+(r.val-1)/2≤L) (span2 : (d-1)+2*((r.val-1)/2)≤L) (u : Fin d → Wide.Base c)
    (y : Fin d) (i : Fin c) (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) (q : ℕ → V)
    (inj : ∀ i j, i<c+1+L → j<c+1+L → q i=q j → i=j)
    (away : ∀ i, q i≠w) (step : ∀ j, j+1<c+1+L → A (q (j+1)) (q j))
    (start : A (q r.val) w)
    (fees : (inc A univ w \ (range (c+1)).image q).card+1<d →
      c+d≤(inc A univ w).card+(r.val-1)/2+1) : Trio.FitsHere A r u := by
  have ex : ∃ a, r.val≤a ∧ a≤L+r.val ∧ A (q a) w ∧
      d≤(inc A univ w \ (Ico (a-r.val) (a-r.val+c+1)).image q).card+1 := by
    by_cases bad : (inc A univ w \ (range (c+1)).image q).card+1<d
    · obtain ⟨j,z,e,t⟩ := external A w q r.val (d-1) ((r.val-1)/2) (c+1) L
        (by omega) room wide start span span2 inj (by have := fees bad;omega)
      refine ⟨j+r.val,by omega,by omega,e,?_⟩
      rw [Nat.add_sub_cancel,Nat.add_assoc j c 1]
      omega
    refine ⟨r.val,le_rfl,by omega,start,?_⟩
    have a : Ico (r.val-r.val) (r.val-r.val+c+1) = range (c+1) := by
      ext i;simp
    rw [a];omega
  obtain ⟨a,lo,hi,br,num⟩ := ex
  let g (j : Fin c) := q (a-r.val+j.val)
  let t := q (a-r.val+c)
  let M := (Ico (a-r.val) (a-r.val+c+1)).image q
  have gi : Function.Injective g := by
    intro j k eq
    have := inj (a-r.val+j.val) (a-r.val+k.val) (by omega) (by omega) eq
    apply Fin.ext;omega
  have sep (j) : g j ≠ w := away _
  have path (j k : Fin c) (jk : j.val+1=k.val) : A (g k) (g j) := by
    unfold g;rw [← jk,← Nat.add_assoc]
    exact step _ (by omega)
  have branch : A (g r) w := by unfold g;rw [show a-r.val+r.val=a by omega];exact br
  apply reserveOne u y i target only gi sep path branch t
  · apply mem_sdiff.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold t g;rw [show a-r.val+c=a-r.val+i.val+1 by omega];exact step _ (by omega)
    intro a'
    rcases mem_insert.mp a' with eq|eq
    · exact away _ eq
    obtain ⟨j,_,eq⟩ := mem_image.mp eq
    have := inj (a-r.val+j.val) (a-r.val+c) (by omega) (by omega) eq
    omega
  have sub : inc A univ w \ M ⊆ (inc A univ w \ insert w (univ.image g)).erase t := by
    intro v hv
    obtain ⟨e,ne⟩ := mem_sdiff.mp hv
    refine mem_erase.mpr ⟨fun eq => ne ?_,mem_sdiff.mpr ⟨e,?_⟩⟩
    · rw [eq];exact mem_image_of_mem q (mem_Ico.mpr ⟨by omega,by omega⟩)
    intro hit
    rcases mem_insert.mp hit with eq|eq
    · subst v
      exact False.elim (by
        have := (mem_filter.mp e).2
        exact ori _ _ this this)
    obtain ⟨j,_,rfl⟩ := mem_image.mp eq
    exact ne (mem_image_of_mem q (mem_Ico.mpr ⟨by omega,by omega⟩))
  exact num.trans (Nat.add_le_add_right (card_le_card sub) _)

#print axioms displace

end BurrP1.Twin.Spine.Trail
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 2600000 in
theorem supply (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : 7≤r.val) (long : r.val+4≤c)
    (arm : (r.val-1)/2+r.val+1≤c) (mass : r.val+2*((r.val-1)/2)≤c+d) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (y : Fin d) (i : Fin c) (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) : Trio.FitsHere A r u := by
  let m := c+d-2
  let L := 2*d+(c-r.val-1)
  have len : L+r.val+1=2*d+c := by unfold L;omega
  let n := c+1+L
  let R : Fin n := ⟨r.val,by unfold n;omega⟩
  have hR : R.val=r.val := rfl
  have size : n=c+1+L := rfl
  have bd : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  obtain ⟨g,w,b,ht⟩ := Offset.choose ok.path (r:=R) (by omega) h
  let index (a : ℕ) := if h : a<n then (⟨a,h⟩ : Fin n) else R
  let q := g ∘ index
  have val (a : ℕ) (ha : a<c+1+L) : (index a).val=a := by
    unfold index;rw [dif_pos (by omega)]
  have inj (a e) (ha : a<c+1+L) (he : e<c+1+L) (same : q a=q e) : a=e := by
    have gi : Function.Injective g := Function.Injective.of_comp b.base.inj
    exact (val a ha).symm.trans ((congrArg Fin.val (gi same)).trans (val e he))
  have step (a) (ha : a+1<c+1+L) : A (q (a+1)) (q a) :=
    b.path (index a) (index (a+1)) (by rw [val a (by omega),val _ ha])
  have start : A (q r.val) w := by
    have eq : index r.val=R := Fin.ext ((val _ (by omega)).trans hR.symm)
    unfold q;rw [Function.comp_apply,eq];exact b.br
  have dp : 0<d := Nat.zero_lt_of_lt y.isLt
  apply displace (L:=L) ori r (by omega) (by omega) (by omega) (by omega) (by omega) u y i last
    target only q inj (fun a => b.sep (index a)) step start
  exact fee ok.path ok.safe (by omega) b ht bd long q index
    (fun a h => val a (by omega)) (fun _ => rfl)
#print axioms supply

end BurrP1.Twin.Spine.Trail
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

set_option maxHeartbeats 1900000 in
theorem single (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : 7≤r.val) (long : r.val+4≤c)
    (way : 2*(c-1-r.val)≤r.val+1 ∨ r.val+2*((r.val-1)/2)≤c+d)
    (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (y : Fin d) (i : Fin c) (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) : Trio.FitsHere A r u := by
  by_cases short : 2*(c-1-r.val)≤r.val+1
  · let a := c-1-r.val
    have len : r.val+a+1=c := by unfold a;omega
    apply Ascent.fit A ori r (by omega) (a:=a) (by omega) len 0 u chi
    let l : Fin d → ℕ := fun z => if z=y then 0 else 1
    refine ⟨l,?_,?_⟩
    · intro z
      by_cases e : z=y
      · subst z
        rw [target]
        have n : i.val≠r.val := by omega
        simp [Ascent.Permit,Ascent.Upper,l,n,show ¬i.val<r.val by omega]
        omega
      rw [only z e]
      simp [Ascent.Permit,l,e]
      omega
    intro z
    by_cases e : z=y
    · simp [l,e]
    exact le_trans (show l z≤1 by unfold l;split <;> omega)
      (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,by simp [l,e]⟩⟩)
  exact supply A ori r hr long (by omega) (way.resolve_left short) u chi y i last target only

def concentrated (r : Fin c) (u : Fin d → Wide.Base c) :=
    ((∀ z, u z=Sum.inr ()) ∧ (2*(c-2-r.val)≤r.val+1 ∨ r.val+2*((r.val-1)/2)≤c+d)) ∨
    ((∃ y i, u y=Sum.inl i ∧ i.val+1=c ∧ ∀ z, z≠y → u z=Sum.inr ()) ∧
      (2*(c-1-r.val)≤r.val+1 ∨ r.val+2*((r.val-1)/2)≤c+d))

def eligible (r : Fin c) (u : Fin d → Wide.Base c) := Offset.eligible r u ∨ concentrated r u

theorem exactFit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : eligible r u) : Trio.FitsHere A r u := by
  by_cases old : Offset.eligible r u
  · exact Offset.exactFit A ori r big u chi old
  have prev : ¬Ascent.eligible r u := fun a => old (.inl (.inl a))
  have hr : 7≤r.val := by by_contra! e;exact old (.inr (.inl (by omega)))
  have long : r.val+4≤c := by by_contra! x;exact prev (.inr (.inl (by omega)))
  rcases covered.resolve_left old with ⟨only,way⟩|⟨⟨y,i,t,last,others⟩,way⟩
  · have emp : ∀ z j, u z=Sum.inl j → j.val+1≠c := by intro z j;rw [only];simp
    have more : r.val+5≤c := by
      by_contra! x;exact prev (.inr (.inr (.inl ⟨by omega,.inl hr⟩)))
    apply Notch.crop A r u 0 chi (by omega) _ emp
    intro n eq R h v ch a rel
    obtain ⟨i,t,last⟩ := a
    apply single A ori R (by omega) (by omega) (by omega) v ch 0 i last t
    intro z nz
    cases z using Fin.cases with
    | zero => contradiction
    | succ j =>
      have := (rel j).trans (only j)
      cases e : v j.succ with
      | inl k => rw [e] at this;contradiction
      | inr k => rfl
  exact single A ori r hr long way u chi y i last t others
#print axioms single
#print axioms exactFit

end BurrP1.Twin.Spine.Trail
namespace BurrP1.Twin.Spine.Trail
open Finset SimpleGraph Wide Notch Offset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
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
      ¬ Ascent.Shape T → ¬ Ascent.Shape (rev T) →
      ¬ Notch.Shape T → ¬ Notch.Shape (rev T) →
      ¬ Offset.Shape T → ¬ Offset.Shape (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Offset.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx yy zz
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx yy zz x y


#print axioms reduce

end BurrP1.Twin.Spine.Trail
