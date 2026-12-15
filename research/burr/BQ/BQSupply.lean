import BQKey
import Orbit
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable [Fintype V] (D : Digraph V)
set_option maxHeartbeats 800000

/-- All candidates have one common external neighbour in the required
direction. At most 2m-1 of them can fail the quota m+1. -/
theorem shortage {A F : Set V} {b : Bool} {p : V}
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (tour : Complete D F) (sub : F ⊆ A) (pa : p∈A) (out : p∉F)
    (support : ∀ x ∈ F, arc D b x p) :
    (F \ {x ∈ F | Ready D A b m x}).ncard ≤ 2*m-1 := by
  let S := F \ {x ∈ F | Ready D A b m x}
  let X := S.toFinset
  have card : S.ncard=X.card := by rw [show X=S.toFinset from rfl,Set.toFinset_card,
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change S.ncard ≤ _
  rw [card]
  by_cases empty : X.Nonempty
  · have pay (x) (h : x∈X) : X.card-m ≤ (X.filter (arc D (!b) x)).card := by
      have hx : x∈S := Set.mem_toFinset.mp h
      let L := X.filter (arc D b x)
      let R := X.filter (arc D (!b) x)
      have notp : p∉L := fun u => out ((Set.mem_toFinset.mp (mem_filter.mp u).1).1)
      have inc : (↑(insert p L : Finset V) : Set V) ⊆ {y | y∈A ∧ arc D b x y} := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨pa,support x hx.1⟩
        exact ⟨sub (Set.mem_toFinset.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
      have small := Set.ncard_le_ncard inc
      rw [Set.ncard_coe_finset,card_insert_of_notMem notp] at small
      have lo : {y | y∈A ∧ arc D b x y}.ncard ≤ m :=
        le_of_not_gt fun e => hx.2 ⟨hx.1,e⟩
      have cover : X ⊆ insert x L ∪ R := by
        intro y hy
        by_cases e : x=y
        · subst y;exact mem_union_left _ (mem_insert_self ..)
        have both : arc D b x y ∨ arc D (!b) x y := by
          have t := tour x hx.1 y (Set.mem_toFinset.mp hy).1 e
          cases b
          · exact t.symm
          exact t
        rcases both with a|a
        · exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨hy,a⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨hy,a⟩)
      have u := (card_le_card cover).trans (card_union_le _ _)
      have v := card_insert_le x L
      change X.card-m ≤ R.card
      omega
    have t := pressure D (!b) ori X empty pay
    omega
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty];omega

theorem supply {A F : Set V} {b : Bool} {p : V} {r : ℕ} (pos : 0<r)
    (ori : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (tour : Complete D F) (sub : F ⊆ A) (pa : p∈A) (out : p∉F)
    (support : ∀ x ∈ F, arc D b x p)
    (size : max 1 (2*r-2)+(2*m-1) ≤ F.ncard) :
    universalAt D {x ∈ F | Ready D A b m x} r := by
  let H := {x ∈ F | Ready D A b m x}
  have low : max 1 (2*r-2) ≤ H.ncard := by
    have a := Set.ncard_sdiff_add_ncard_of_subset (show H ⊆ F from fun _ h => h.1)
    have bad : (F \ H).ncard ≤ 2*m-1 := shortage D ori tour sub pa out support
    omega
  by_cases e : r=1
  · subst r;exact universal_one D H ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have le : Fintype.card (Fin (2*r-2)) ≤ Fintype.card ↥H := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq];omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  have inj : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
  exact universal_tournament D (by omega) H _ inj (fun i => (f i).property)
    (fun _ _ => ori _ _) (fun i j ne => tour _ (f i).property.1 _ (f j).property.1 (mt (@inj i j) ne))
#print axioms shortage
#print axioms supply
end BurrP1.Batch.LocalMove.Replant
