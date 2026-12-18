import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Choose
/- Fixed lists, shared continuations and two outstanding requests.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Includes the reserve theorem from Erdős 743 P1, the two-stage Hall
lemma and quota argument from LKS-69/70. Main results are obstruction,
nearby71 and pool71. The latter requires a surviving option for each
request after any change adding at most two elements to the image.
This is a partial result, with no host extraction claim. -/

/-!
# Reserving two vertices for a trade of two rooted cores
Erdős 743 P1, @rafajero. For each of the remaining cores take the list
of images of its marked attachment obtained by automorphisms. A trade must
preserve the union of the two changed edge sets. Its two proposed marks can
be reserved precisely by pair_iff. The incompatibility classes on free
vertices are also the parallel classes of a dual transversal matroid.
This file proves the list criterion, not existence of such a trade.
Related background: Hall's theorem, and the project repair criteria RI02–03.
-/
namespace E743.Reserve
open Finset Function
open scoped Classical
variable {I V : Type} [DecidableEq V] (L : I → Finset V)

def Hall : Prop := ∀ S : Finset I, S.card ≤ (S.biUnion L).card
def Free (x : V) : Prop := ∀ S : Finset I, x ∈ S.biUnion L → S.card < (S.biUnion L).card
def Together (x y : V) : Prop :=
  x = y ∨ ∃ S : Finset I, x ∈ S.biUnion L ∧ y ∈ S.biUnion L ∧ (S.biUnion L).card = S.card + 1
def Avoid (W : Finset V) : Prop := ∃ f : I → V, Injective f ∧ ∀ i, f i ∈ L i ∧ f i ∉ W

theorem avoid_iff [Finite I] (W : Finset V) : Avoid L W ↔
    ∀ S : Finset I, S.card + (S.biUnion L ∩ W).card ≤ (S.biUnion L).card := by
  have e : Avoid L W ↔ ∃ f : I → V, Injective f ∧ ∀ i, f i ∈ L i \ W := by
    simp [Avoid]
  rw [e, ← Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => L i \ W)]
  apply forall_congr'
  intro S
  have eq : (S.biUnion fun i => L i \ W) = S.biUnion L \ W := by
    ext v
    simp only [mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,h,h',n⟩
      exact ⟨⟨i,h,h'⟩,n⟩
    · rintro ⟨⟨i,h,h'⟩,n⟩
      exact ⟨i,h,h',n⟩
  rw [eq]
  have := card_sdiff_add_card_inter (S.biUnion L) W
  omega

theorem pair_iff [Finite I] (h : Hall L) (x y : V) (hne : x ≠ y) :
    Avoid L {x,y} ↔ Free L x ∧ Free L y ∧ ¬ Together L x y := by
  rw [avoid_iff]
  constructor
  · intro can
    have live (z : V) (hz : z ∈ ({x,y} : Finset V)) : Free L z := by
      intro S hzS
      have pos : 0 < (S.biUnion L ∩ {x,y}).card :=
        card_pos.mpr ⟨z,mem_inter.mpr ⟨hzS,hz⟩⟩
      have := can S
      omega
    refine ⟨live x (by simp),live y (by simp),?_⟩
    rintro (eq|⟨S,hx,hy,he⟩)
    · exact hne eq
    · have big : 1 < (S.biUnion L ∩ {x,y}).card := one_lt_card.mpr
        ⟨x,mem_inter.mpr ⟨hx,by simp⟩,y,mem_inter.mpr ⟨hy,by simp⟩,hne⟩
      have := can S
      omega
  · rintro ⟨hx,hy,n⟩ S
    have hS := h S
    have two : (S.biUnion L ∩ {x,y}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans (by simp [hne])
    by_cases both : 1 < (S.biUnion L ∩ {x,y}).card
    · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp both
      simp only [mem_inter, mem_insert, mem_singleton] at hu hv
      have xu : x ∈ S.biUnion L := by grind
      have yv : y ∈ S.biUnion L := by grind
      have ns : (S.biUnion L).card ≠ S.card + 1 :=
        fun eq => n (.inr ⟨S,xu,yv,eq⟩)
      have := hx S xu
      omega
    · by_cases nz : 0 < (S.biUnion L ∩ {x,y}).card
      · obtain ⟨u,hu⟩ := card_pos.mp nz
        simp only [mem_inter,mem_insert,mem_singleton] at hu
        rcases hu with ⟨hu,rfl|rfl⟩
        · have := hx S hu
          omega
        · have := hy S hu
          omega
      · omega

theorem together_trans (h : Hall L) {x y z : V} (hx : Free L x) (hy : Free L y)
    (xy : Together L x y) (yz : Together L y z) : Together L x z := by
  rcases xy with rfl|⟨S,xS,yS,a⟩
  · exact yz
  rcases yz with rfl|⟨T,yT,zT,b⟩
  · exact Or.inr ⟨S,xS,yS,a⟩
  have sub : (S ∩ T).biUnion L ⊆ S.biUnion L ∩ T.biUnion L := by
    intro v hv
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hv
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,e⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,e⟩⟩
  have low : (S ∩ T).card < (S.biUnion L ∩ T.biUnion L).card := by
    by_cases e : y ∈ (S ∩ T).biUnion L
    · exact lt_of_lt_of_le (hy _ e) (card_le_card sub)
    · have ss : (S ∩ T).biUnion L ⊂ S.biUnion L ∩ T.biUnion L :=
        ⟨sub,fun con => e (con (mem_inter.mpr ⟨yS,yT⟩))⟩
      exact lt_of_le_of_lt (h _) (card_lt_card ss)
  have left : x ∈ (S ∪ T).biUnion L := by rw [union_biUnion]; exact mem_union_left _ xS
  have right : z ∈ (S ∪ T).biUnion L := by rw [union_biUnion]; exact mem_union_right _ zT
  refine Or.inr ⟨S ∪ T,left,right,?_⟩
  have bot := hx _ left
  rw [union_biUnion] at bot ⊢
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter (S.biUnion L) (T.biUnion L)
  omega

theorem classes (h : Hall L) :
    Equivalence (fun x y : {v // Free L v} => Together L x.val y.val) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · intro x y e
    rcases e with e|⟨S,a,b,sz⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨S,b,a,sz⟩
  · intro x y z
    exact together_trans L h x.property y.property

end E743.Reserve

/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Two requests with a common continuation relation after a first step.
Partial result for fixed link lists. Existence of good anchors is separate.
Uses E743.Reserve.pair_iff and classes (Erdős 743 P1). -/
open Finset Function E743.Reserve
namespace TwoOffers
variable {I V D : Type} [Fintype I] [DecidableEq V]
variable (L : I → Finset V) (A B : V → D → Prop)

def Win := ∃ u v w z, A u v ∧ B w z ∧ u ≠ w ∧ v ≠ z ∧ Avoid L {u,w}
def Live (u : V) (v : D) := A u v ∧ Free L u
def Kill := ∃ f, Injective f ∧ (∀ i, f i ∈ L i) ∧ ∀ u v, A u v → u ∈ univ.image f
def Transfer := ∀ u v z, A u v → B u z → B u v

theorem winIff (h : Hall L) : Win L A B ↔
    ∃ u v w z, Live L A u v ∧ Live L B w z ∧ ¬ Together L u w ∧ v ≠ z := by
  constructor
  · rintro ⟨u,v,w,z,a,b,e,d,r⟩
    obtain ⟨f,g,t⟩ := (pair_iff L h u w e).mp r
    exact ⟨u,v,w,z,⟨a,f⟩,⟨b,g⟩,t,d⟩
  rintro ⟨u,v,w,z,⟨a,f⟩,⟨b,g⟩,t,d⟩
  have e : u ≠ w := fun p => t (Or.inl p)
  exact ⟨u,v,w,z,a,b,e,d,(pair_iff L h u w e).mpr ⟨f,g,t⟩⟩

omit [Fintype I] in
theorem flipWin (win : Win L A B) : Win L B A := by
  obtain ⟨u,v,w,z,a,b,e,d,r⟩ := win
  exact ⟨w,z,u,v,b,a,e.symm,d.symm,by rwa [pair_comm]⟩

omit [Fintype I] in
theorem symT (h : Hall L) {u w : V} (f : Free L u) (g : Free L w)
    (t : Together L u w) : Together L w u :=
  (classes L h).symm (x := ⟨u,f⟩) (y := ⟨w,g⟩) t

theorem crossed (h : Hall L) (fail : ¬ Win L A B) {u w p : V} {v z q : D}
    (a : Live L A u v) (b : Live L A w z) (c : Live L B p q)
    (t : ¬ Together L u w) (d : v ≠ z) :
    (Together L u p ∧ q = z) ∨ (Together L w p ∧ q = v) := by
  have r : Together L u p ∨ v = q := or_iff_not_imp_left.mpr fun e =>
    Classical.byContradiction fun k => fail ((winIff L A B h).mpr ⟨u,v,p,q,a,c,e,k⟩)
  have s : Together L w p ∨ z = q := or_iff_not_imp_left.mpr fun e =>
    Classical.byContradiction fun k => fail ((winIff L A B h).mpr ⟨w,z,p,q,b,c,e,k⟩)
  rcases r with r|r <;> rcases s with s|s
  · exact (t (together_trans L h a.2 c.2 r (symT L h b.2 c.2 s))).elim
  · exact Or.inl ⟨r,s.symm⟩
  · exact Or.inr ⟨s,r.symm⟩
  exact (d (r.trans s.symm)).elim

theorem killOfDouble (tr : Transfer A B) (fail : ¬ Win L A B) (two : Win L A A) :
    Kill L B := by
  obtain ⟨u,v,w,z,a,b,e,d,f,fi,fr⟩ := two
  refine ⟨f,fi,fun i => (fr i).1,?_⟩
  have avoid (i) : f i ≠ u ∧ f i ≠ w := by simpa using (fr i).2
  intro p q c
  by_contra hp
  have none (i) : f i ≠ p := fun t => hp (mem_image.mpr ⟨i,mem_univ _,t⟩)
  by_cases pu : p = u
  · subst p
    exact fail ⟨w,z,u,v,b,tr _ _ _ a c,e.symm,d.symm,f,fi,
      fun i => ⟨(fr i).1,by simpa using And.symm (avoid i)⟩⟩
  by_cases pw : p = w
  · subst p
    exact fail ⟨u,v,w,z,a,tr _ _ _ b c,e,d,f,fi,fr⟩
  by_cases vq : v = q
  · subst q
    exact fail ⟨w,z,p,v,b,c,(Ne.symm pw),d.symm,f,fi,
      fun i => ⟨(fr i).1,by simpa using And.intro (avoid i).2 (none i)⟩⟩
  exact fail ⟨u,v,p,q,a,c,(Ne.symm pu),vq,f,fi,
      fun i => ⟨(fr i).1,by simpa using And.intro (avoid i).1 (none i)⟩⟩

def Pool (u : V) (v : D) := A u v ∨ B u v

theorem obstruction (h : Hall L) (ab : Transfer A B) (ba : Transfer B A)
    (fail : ¬ Win L A B) :
    Kill L A ∨ Kill L B ∨
    (∀ u v w z, Live L (Pool A B) u v → Live L (Pool A B) w z → Together L u w) ∨
    (∀ u v w z, Live L (Pool A B) u v → Live L (Pool A B) w z → v = z) := by
  have rev : ¬ Win L B A := fun t => fail (flipWin L B A t)
  by_cases aa : Win L A A
  · exact Or.inr (Or.inl (killOfDouble L A B ab fail aa))
  by_cases bb : Win L B B
  · exact Or.inl (killOfDouble L B A ba rev bb)
  right; right
  have bad : ¬ Win L (Pool A B) (Pool A B) := by
    rintro ⟨u,v,w,z,a|a,b|b,e,d,r⟩
    · exact aa ⟨u,v,w,z,a,b,e,d,r⟩
    · exact fail ⟨u,v,w,z,a,b,e,d,r⟩
    · exact rev ⟨u,v,w,z,a,b,e,d,r⟩
    exact bb ⟨u,v,w,z,a,b,e,d,r⟩
  by_cases t : ∀ u v w z, Live L (Pool A B) u v → Live L (Pool A B) w z → Together L u w
  · exact Or.inl t
  push Not at t
  obtain ⟨u,v,w,z,a,b,t⟩ := t
  have same (p q) (c : Live L (Pool A B) p q) : v = q := by
    have vz : v = z := Classical.byContradiction fun k =>
      bad ((winIff L _ _ h).mpr ⟨u,v,w,z,a,b,t,k⟩)
    by_contra ne
    have up : Together L u p := Classical.byContradiction fun k =>
      bad ((winIff L _ _ h).mpr ⟨u,v,p,q,a,c,k,ne⟩)
    have pw : Together L p w := Classical.byContradiction fun k =>
      bad ((winIff L _ _ h).mpr ⟨p,q,w,z,c,b,k,fun e => ne (vz.trans e.symm)⟩)
    exact t (together_trans L h a.2 c.2 up pw)
  exact Or.inr fun i j k l x y => (same i j x).symm.trans (same k l y)
end TwoOffers

open Finset
namespace LKS.Spider
section Transit
variable {α β γ : Type*}
def Transit69 (F : α → Finset β) (W : β → Finset γ) :=
 ∃ (f : α → β) (g : α → γ), Function.Injective f ∧ Function.Injective g ∧
  ∀ i, f i ∈ F i ∧ g i ∈ W (f i)

theorem transit69 [Fintype α] [Fintype β] (F : α → Finset β) (W : β → Finset γ) :
 Transit69 F W ↔ ∀ (D : Finset α) (C : Finset β) (Z : Finset γ),
    (∀ i ∈ D, ∀ j ∈ F i, ∀ v ∈ W j, j ∈ C ∨ v ∈ Z) → D.card ≤ C.card + Z.card := by
 classical
 constructor
 · rintro ⟨f,g,fi,gi,mem⟩ D C Z h
   have a : ((D.filter fun i => f i ∈ C).image f) ⊆ C := by
     intro j m;obtain ⟨i,b,rfl⟩ := mem_image.mp m;exact (mem_filter.mp b).2
   have b : ((D.filter fun i => f i ∉ C).image g) ⊆ Z := by
     intro v m
     obtain ⟨i,b,rfl⟩ := mem_image.mp m
     obtain ⟨d,s⟩ := mem_filter.mp b
     exact (h i d _ (mem i).1 _ (mem i).2).resolve_left s
   have r := Nat.add_le_add (card_le_card a) (card_le_card b)
   rwa [card_image_of_injective _ fi,card_image_of_injective _ gi,card_filter_add_card_filter_not] at r
 intro h
 let L : α ⊕ β → Finset (β ⊕ γ) := Sum.elim (fun i => (F i).disjSum ∅)
    (fun j => ({j} : Finset β).disjSum (W j))
 have hall (K : Finset (α ⊕ β)) : K.card ≤ (K.biUnion L).card := by
   let R := K.biUnion L
   have bs : K.toRight ⊆ R.toLeft := by
     intro j m
     exact mem_toLeft.mpr (mem_biUnion.mpr ⟨.inr j,mem_toRight.mp m,
       inl_mem_disjSum.mpr (mem_singleton_self _)⟩)
   have z := h K.toLeft (R.toLeft \ K.toRight) R.toRight (by
     intro i im j jm v vm
     by_cases b : j ∈ K.toRight
     · exact .inr (mem_toRight.mpr (mem_biUnion.mpr ⟨.inr j,mem_toRight.mp b,
         inr_mem_disjSum.mpr vm⟩))
     exact .inl (mem_sdiff.mpr ⟨mem_toLeft.mpr (mem_biUnion.mpr
       ⟨.inl i,mem_toLeft.mp im,inl_mem_disjSum.mpr jm⟩),b⟩))
   have e := card_sdiff_add_card_eq_card bs
   rw [←card_toLeft_add_card_toRight,←card_toLeft_add_card_toRight (u:=K.biUnion L)]
   change _ ≤ R.toLeft.card + R.toRight.card
   omega
 obtain ⟨k,ki,km⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
 have pick (i) : ∃ j ∈ F i, k (.inl i)=.inl j := by
   have b := km (.inl i)
   change k (.inl i) ∈ (F i).disjSum (∅ : Finset γ) at b
   rcases mem_disjSum.mp b with ⟨j,m,e⟩|⟨v,m,_⟩
   · exact ⟨j,m,e.symm⟩
   exact (notMem_empty _ m).elim
 choose f fm fe using pick
 have send (i) : ∃ v ∈ W (f i), k (.inr (f i))=.inr v := by
   have b := km (.inr (f i))
   change k (.inr (f i)) ∈ ({f i} : Finset β).disjSum (W (f i)) at b
   rcases mem_disjSum.mp b with ⟨j,m,e⟩|⟨v,m,e⟩
   · rw [mem_singleton.mp m] at e
     exact nomatch ki ((fe i).trans e)
   exact ⟨v,m,e.symm⟩
 choose g gm ge using send
 have fi : Function.Injective f := fun i j e =>
    Sum.inl.inj (ki ((fe i).trans ((congrArg Sum.inl e).trans (fe j).symm)))
 exact ⟨f,g,fi,fun i j e => fi (Sum.inr.inj (ki ((ge i).trans
    ((congrArg Sum.inr e).trans (ge j).symm)))),fun i => ⟨fm i,gm i⟩⟩
end Transit
end LKS.Spider
open Finset
namespace LKS.Spider
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
theorem quota70 (T : α → Finset β) (E : Finset β) (k : ℕ)
 (hall : ∀ J : Finset α, J.card ≤ (J.biUnion T).card) :
 (∃ b, Function.Injective b ∧ (∀ i, b i ∈ T i) ∧ ((univ.image b) ∩ E).card ≤ k) ↔
 ∀ J : Finset α, J.card ≤ (J.biUnion T \ E).card + k := by
 classical
 constructor
 · rintro ⟨b,bi,bl,h⟩ J
   have p : J.image b ⊆ J.biUnion T \ E ∪ (univ.image b ∩ E) := by
     intro v m
     obtain ⟨i,im,rfl⟩ := mem_image.mp m
     by_cases e : b i ∈ E
     · exact mem_union_right _ (mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),e⟩)
     exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,im,bl i⟩,e⟩)
   have d := (card_le_card p).trans (card_union_le _ _)
   rw [card_image_of_injective _ bi] at d
   omega
 intro c
 let Y : Finset (β ⊕ Fin k) := univ.image Sum.inr
 let W : β → Finset (β ⊕ Fin k) := fun j => if j ∈ E then Y else {Sum.inl j}
 have go : Transit69 T W := by
   apply (transit69 T W).mpr
   intro J C Z cover
   have sub : J.biUnion T \ E ⊆ C ∪ Z.toLeft := by
     intro v m
     obtain ⟨vm,o⟩ := mem_sdiff.mp m
     obtain ⟨i,a,b⟩ := mem_biUnion.mp vm
     exact mem_union.mpr ((cover i a v b (.inl v) (by simp [W,o])).imp_right mem_toLeft.mpr)
   have d := card_toLeft_add_card_toRight (u:=Z)
   by_cases y : Y ⊆ Z
   · have k' : k ≤ Z.toRight.card := by
       apply le_trans (show k ≤ (univ : Finset (Fin k)).card by simp)
       exact card_le_card (fun i m => mem_toRight.mpr (y (mem_image_of_mem Sum.inr m)))
     have a := (card_le_card sub).trans (card_union_le _ _)
     have t := c J
     omega
   obtain ⟨v,vm,o⟩ := not_subset.mp y
   have u : J.biUnion T ⊆ C ∪ Z.toLeft := by
     intro j m
     by_cases e : j ∈ E
     · obtain ⟨i,a,b⟩ := mem_biUnion.mp m
       exact mem_union_left _ ((cover i a j b v (by simpa [W,e] using vm)).resolve_right o)
     exact sub (mem_sdiff.mpr ⟨m,e⟩)
   have a := (hall J).trans ((card_le_card u).trans (card_union_le _ _))
   omega
 obtain ⟨b,g,bi,gi,f⟩ := go
 refine ⟨b,bi,fun i => (f i).1,?_⟩
 let I := univ.filter fun i => b i ∈ E
 have sub : univ.image b ∩ E ⊆ I.image b := by
   intro v m
   obtain ⟨a,e⟩ := mem_inter.mp m
   obtain ⟨i,t,rfl⟩ := mem_image.mp a
   exact mem_image_of_mem _ (mem_filter.mpr ⟨t,e⟩)
 have s : I.image g ⊆ Y := by
   intro v m
   obtain ⟨i,t,rfl⟩ := mem_image.mp m
   simpa [W,(mem_filter.mp t).2] using (f i).2
 have a := card_le_card s
 rw [card_image_of_injective _ gi,show Y.card=k by simp [Y,card_image_of_injective _ Sum.inr_injective]] at a
 exact (card_le_card sub).trans (card_image_le.trans a)
end LKS.Spider
open Finset Function E743.Reserve TwoOffers
namespace LKS.Spider
variable {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V] {L : ι → Finset V}
variable {b : ι → V} {A B : V → V → Prop}

theorem nearby71 (bi : Injective b) (bl : ∀ i, b i ∈ L i)
    (W : Finset V) (good : Avoid L W) :
    ∃ f, Injective f ∧ (∀ i, f i ∈ L i ∧ f i ∉ W) ∧
      (univ.image f \ univ.image b).card ≤ (W ∩ univ.image b).card := by
  classical
  let M := fun i => L i \ W
  let E := univ.image b
  have h : Hall M := by
    rw [Hall,all_card_le_biUnion_card_iff_existsInjective']
    simpa [M,Avoid] using good
  have t (J : Finset ι) : J.card ≤ (J.biUnion M \ Eᶜ).card + (W ∩ E).card := by
    have sub : J.image b ⊆ J.biUnion M \ Eᶜ ∪ (W ∩ E) := by
      intro y m
      obtain ⟨i,im,rfl⟩ := mem_image.mp m
      have p : b i ∈ E := mem_image_of_mem _ (mem_univ _)
      by_cases a : b i ∈ W
      · exact mem_union_right _ (mem_inter.mpr ⟨a,p⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
        ⟨i,im,mem_sdiff.mpr ⟨bl i,a⟩⟩,fun c => mem_compl.mp c p⟩)
    simpa [card_image_of_injective _ bi] using (card_le_card sub).trans (card_union_le _ _)
  obtain ⟨f,fi,fl,r⟩ := (quota70 M Eᶜ _ h).mpr t
  exact ⟨f,fi,fun i => mem_sdiff.mp (fl i),by rwa [sdiff_eq_inter_compl]⟩

def Robust71 (L : ι → Finset V) (b : ι → V) (A : V → V → Prop) :=
  ∀ f, Injective f → (∀ i, f i ∈ L i) → (univ.image f \ univ.image b).card ≤ 2 →
    ∃ u v, A u v ∧ u ∉ univ.image f

theorem noDouble71 (bi : Injective b) (bl : ∀ i, b i ∈ L i)
    (tr : Transfer A B) (live : Robust71 L b B) (fail : ¬Win L A B) : ¬Win L A A := by
  rintro ⟨u,v,w,z,a,c,e,d,g⟩
  obtain ⟨f,fi,fr,t⟩ := nearby71 bi bl _ g
  have lim : (univ.image f \ univ.image b).card ≤ 2 :=
    t.trans ((card_le_card inter_subset_left).trans (by simp [e]))
  obtain ⟨p,q,m,o⟩ := live _ fi (fun i => (fr i).1) lim
  have avoid (i) : f i ≠ u ∧ f i ≠ w := by simpa using (fr i).2
  have none (i) : f i ≠ p := fun k => o (mem_image.mpr ⟨i,mem_univ _,k⟩)
  by_cases pu : p = u
  · subst p
    exact fail ⟨w,z,u,v,c,tr _ _ _ a m,e.symm,d.symm,f,fi,
      fun i => ⟨(fr i).1,by simpa using And.symm (avoid i)⟩⟩
  by_cases pw : p = w
  · subst p
    exact fail ⟨u,v,w,z,a,tr _ _ _ c m,e,d,f,fi,fr⟩
  by_cases vq : v = q
  · subst q
    exact fail ⟨w,z,p,v,c,m,Ne.symm pw,d.symm,f,fi,
      fun i => ⟨(fr i).1,by simpa using And.intro (avoid i).2 (none i)⟩⟩
  exact fail ⟨u,v,p,q,a,m,Ne.symm pu,vq,f,fi,
      fun i => ⟨(fr i).1,by simpa using And.intro (avoid i).1 (none i)⟩⟩

theorem pool71 (bi : Injective b) (bl : ∀ i, b i ∈ L i) (ab : Transfer A B)
    (ba : Transfer B A) (la : Robust71 L b A) (lb : Robust71 L b B) :
    Win L A B ↔ Win L (Pool A B) (Pool A B) := by
  constructor
  · rintro ⟨u,v,w,z,a,c,e,d,g⟩
    exact ⟨u,v,w,z,Or.inl a,Or.inr c,e,d,g⟩
  rintro ⟨u,v,w,z,a|a,c|c,e,d,g⟩
  · exact Classical.byContradiction fun bad => noDouble71 bi bl ab lb bad ⟨u,v,w,z,a,c,e,d,g⟩
  · exact ⟨u,v,w,z,a,c,e,d,g⟩
  · exact flipWin L B A ⟨u,v,w,z,a,c,e,d,g⟩
  exact Classical.byContradiction fun bad =>
    noDouble71 bi bl ba la (fun w => bad (flipWin L B A w)) ⟨u,v,w,z,a,c,e,d,g⟩
end LKS.Spider
