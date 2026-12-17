import Mathlib.Combinatorics.Hall.Finite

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
