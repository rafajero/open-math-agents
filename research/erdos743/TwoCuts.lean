import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Basic
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L : I → Finset V)
def val (S : Finset I) : ℤ := (S.card : ℤ) - (S.biUnion L).card
def Peak (U S : Finset I) : Prop := S ⊆ U ∧ ∀ T ⊆ U, val L T ≤ val L S
theorem supermod (S T : Finset I) :
    val L S + val L T ≤ val L (S ∩ T) + val L (S ∪ T) := by
  have sub : (S ∩ T).biUnion L ⊆ S.biUnion L ∩ T.biUnion L :=
    subset_inter (biUnion_subset_biUnion_of_subset_left L inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left L inter_subset_right)
  have := card_le_card sub
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter (S.biUnion L) (T.biUnion L)
  unfold val
  rw [union_biUnion]
  omega

end E743.Cut
/-!
# VH02. Two residual tests for an arbitrary triple of new rows
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
Uses supermod from PairDescent (627ef998). Complements ResidualCuts (9ec8a82).
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (K : I → Finset V) {R D : Finset I} (d : ℤ)

open Classical in
noncomputable def tightRows (R D : Finset I) :=
  D.filter (fun i => ∃ S ⊆ R, d ≤ val K (S ∪ {i}) + 1)

/-- A largest violating set contains every row within one unit of the threshold.
If it omits any new row, the other new rows are all tight. -/
theorem twoCuts (dis : Disjoint R D) (three : D.card ≤ 3)
    (res : ∀ S ⊆ R, val K S < d) :
    (∀ X ⊆ R ∪ D, val K X < d) ↔
      (∀ S ⊆ R, val K (S ∪ D) < d) ∧
      (∀ S ⊆ R, val K (S ∪ tightRows K d R D) < d) := by
  classical
  constructor
  · intro h
    exact ⟨fun _ hs => h _ (union_subset_union hs (Subset.refl D)),
      fun _ hs => h _ (union_subset_union hs (filter_subset _ _))⟩
  rintro ⟨full, tight⟩ Y hy
  by_contra! bad
  let F := (R ∪ D).powerset.filter (fun X => d ≤ val K X)
  have my : Y ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hy, bad⟩
  obtain ⟨X, mx, mxCard⟩ := exists_max_image F card ⟨Y, my⟩
  obtain ⟨hx, vx⟩ := mem_filter.mp mx
  have sub := mem_powerset.mp hx
  let S := X ∩ R
  let B := X ∩ D
  have s : S ⊆ R := inter_subset_right
  have b : B ⊆ D := inter_subset_right
  have eq : S ∪ B = X := by
    unfold S B
    rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
  have small : B.card ≤ 2 := by
    by_contra! big
    have e := eq_of_subset_of_card_le b (by omega)
    have f := full S s
    rw [← e, eq] at f
    omega
  have onlyTight : B ⊆ tightRows K d R D := by
    intro i hi
    have z : ({i} : Finset I) ⊆ B := singleton_subset_iff.mpr hi
    have hd := dis.mono s b
    have hn := card_le_card (biUnion_subset_biUnion_of_subset_left K
      (union_subset_union (Subset.refl S) z))
    unfold tightRows
    refine mem_filter.mpr ⟨b hi, S, s, ?_⟩
    rw [← eq] at vx
    unfold val at vx ⊢
    rw [card_union_of_disjoint hd] at vx
    rw [card_union_of_disjoint (hd.mono_right z), card_singleton]
    omega
  have allTight : tightRows K d R D ⊆ B := by
    intro i hi
    unfold tightRows at hi
    obtain ⟨hd, A, ha, va⟩ := mem_filter.mp hi
    refine mem_inter.mpr ⟨?_, hd⟩
    by_contra miss
    have hsub : X ∩ (A ∪ {i}) ⊆ R := by
      intro j hj
      obtain ⟨jx, ja⟩ := mem_inter.mp hj
      rcases mem_union.mp ja with h | h
      · exact ha h
      · rw [mem_singleton.mp h] at jx
        exact (miss jx).elim
    have cmp := supermod K X (A ∪ {i})
    have lt := res _ hsub
    have large : X ∪ (A ∪ {i}) ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, by omega⟩
      exact union_subset sub (union_subset_union ha (singleton_subset_iff.mpr hd))
    have he := eq_of_subset_of_card_le subset_union_left (mxCard _ large)
    apply miss
    rw [he]
    simp
  have ht := tight S s
  rw [← Subset.antisymm onlyTight allTight, eq] at ht
  omega

end E743.Cut
