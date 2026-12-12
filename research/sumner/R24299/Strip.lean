import GreedyPool
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Strip
open Degrees
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
  {P Q : ℕ} {C : Finset V}

def before (r : V → ℤ) (u : V) := univ.filter fun x => r x < r u
def after (r : V → ℤ) (u : V) := univ.filter fun x => r u < r x

structure Balanced (G : Digraph V) [DecidableRel G.Adj] (r : V → ℤ) : Prop where
  inj : Function.Injective r
  left : ∀ u, (before r u).card ≤ 2*(inc G.Adj (before r u) u).card
  right : ∀ u, (after r u).card ≤ 2*(out G.Adj (after r u) u).card

def Central (r : V → ℤ) (C : Finset V) (P Q : ℕ) : Prop :=
  ∀ x ∈ C, 2*P ≤ (before r x \ C).card ∧ 2*Q ≤ (after r x \ C).card

omit [Fintype V] in
theorem single {U X W B : Finset V} (inside : U ⊆ C) (off : Disjoint X U)
    (room : 2*P ≤ (X \ C).card) (half : X.card ≤ 2*W.card)
    (wx : W ⊆ X) (ok : W \ C ⊆ B) :
    2*P + U.card ≤ 2*B.card + C.card := by
  have h := card_le_card (show W ⊆ B ∪ (X ∩ C) from by
    intro y hy
    by_cases e : y ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨wx hy,e⟩)
    exact mem_union_left _ (ok (mem_sdiff.mpr ⟨hy,e⟩)))
  have := card_union_le B (X ∩ C)
  have t := card_le_card (show X ∩ C ⊆ C \ U from fun y hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,disjoint_left.mp off (mem_inter.mp hy).1⟩)
  rw [card_sdiff_of_subset inside] at t
  have := card_le_card inside
  have := card_sdiff_add_card_inter X C
  omega

theorem both {U J X Y W Z B : Finset V} (_pos : 1 ≤ C.card) (size : Fintype.card V = 2*(P+Q+C.card)-2)
    (inside : U ⊆ C) (other : J ⊆ C) (_sep : Disjoint U J)
    (off : Disjoint X U) (apart : Disjoint Y J)
    (room : 2*P ≤ (X \ C).card) (space : 2*Q ≤ (Y \ C).card)
    (half : X.card ≤ 2*W.card) (more : Y.card ≤ 2*Z.card)
    (wx : W ⊆ X) (zy : Z ⊆ Y) (ok : W \ C ⊆ B) (also : Z \ C ⊆ B)
    (endX : X.card+2*Q+U.card ≤ Fintype.card V)
    (endY : Y.card+2*P+J.card ≤ Fintype.card V)
    (order : Disjoint X Y ∨
      (X ∪ Y = univ ∧ U ⊆ Y ∧ J ⊆ X)) :
    2*(P+Q)+U.card+J.card ≤ 2*B.card+2*C.card := by
  have sub : W ∪ Z ⊆ B ∪ ((X ∪ Y) ∩ C) := by
    intro t ht
    by_cases e : t ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨union_subset_union wx zy ht,e⟩)
    apply mem_union_left
    rcases mem_union.mp ht with h|h
    · exact ok (mem_sdiff.mpr ⟨h,e⟩)
    · exact also (mem_sdiff.mpr ⟨h,e⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have count := card_union_add_card_inter W Z
  have cover := card_union_add_card_inter X Y
  rcases order with d|⟨allV,uy,jx⟩
  · have f := single inside off room half wx (Subset.refl (W \ C))
    have g := single other apart space more zy (Subset.refl (Z \ C))
    have k := card_le_card (union_subset ok also)
    rw [card_union_of_disjoint (d.mono (sdiff_subset.trans wx) (sdiff_subset.trans zy))] at k
    omega
  · have meet := card_le_card (show W ∩ Z ⊆ X ∩ Y from fun _ h =>
      mem_inter.mpr ⟨wx (mem_inter.mp h).1,zy (mem_inter.mp h).2⟩)
    rw [size] at endX endY
    rw [allV,card_univ,size] at cover
    rw [allV,univ_inter] at bound
    omega

#print axioms single
#print axioms both
end SumnerLowDegree.Strip
