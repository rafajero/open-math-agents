import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Hall.Finite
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

namespace OutwardFan
open Finset
open scoped Classical
variable {V : Type} [Fintype V]
/- Original jointHall from f26756ac. -/
set_option maxHeartbeats 1200000 in
/-- Exact simultaneous choice for any number of lists. Representatives
and grades are both injective. Only prefixes of grades need testing. -/
theorem jointHall {I : Type} [Fintype I] (F : I → Finset V) (cost : V → ℕ) (m : ℕ) :
    (∀ S : Finset I, ∀ q ≤ m, S.card + q ≤
        ((S.biUnion F).filter fun z => cost z < q).card + m) ↔
    ∃ f : I → V, ∃ r : I → ℕ, Function.Injective f ∧ Function.Injective r ∧
      ∀ j, f j ∈ F j ∧ cost (f j) ≤ r j ∧ r j < m := by
  constructor
  · intro cuts
    let G : I ⊕ V → Finset (V ⊕ ℕ) := Sum.elim
      (fun i => (F i).disjSum ∅) (fun z => ({z} : Finset V).disjSum (Ico (cost z) m))
    have hall (U : Finset (I ⊕ V)) : U.card ≤ (U.biUnion G).card := by
      obtain ⟨q,hq,lo⟩ := (insert m (U.toRight.image cost)).exists_min_image id
        ⟨m,mem_insert_self _ _⟩
      have qm : q ≤ m := lo _ (mem_insert_self _ _)
      let B := (U.toLeft.biUnion F).filter fun z => cost z < q
      have dj : Disjoint B U.toRight := by
        apply Finset.disjoint_left.mpr
        intro z hz hu
        exact (not_le.mpr (mem_filter.mp hz).2) (lo _ (mem_insert_of_mem (mem_image_of_mem cost hu)))
      have sub : (B ∪ U.toRight).disjSum (Ico q m) ⊆ U.biUnion G := by
        rintro (z|p) h
        · rcases mem_union.mp (inl_mem_disjSum.mp h) with hz|hz
          · obtain ⟨i,hi,zi⟩ := mem_biUnion.mp (mem_filter.mp hz).1
            exact mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp hi,inl_mem_disjSum.mpr zi⟩
          exact mem_biUnion.mpr ⟨.inr z,mem_toRight.mp hz,inl_mem_disjSum.mpr (mem_singleton_self _)⟩
        have hp := inr_mem_disjSum.mp h
        rcases mem_insert.mp hq with e|e
        · have := mem_Ico.mp hp;omega
        obtain ⟨z,hz,eq⟩ := mem_image.mp e
        rw [← eq] at hp
        exact mem_biUnion.mpr ⟨.inr z,mem_toRight.mp hz,inr_mem_disjSum.mpr hp⟩
      have le := card_le_card sub
      rw [card_disjSum,card_union_of_disjoint dj,Nat.card_Ico] at le
      have ct : U.toLeft.card + q ≤ B.card + m := cuts U.toLeft q qm
      have := card_toLeft_add_card_toRight (u := U)
      omega
    obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp hall
    have first (i : I) : ∃ z ∈ F i, g (.inl i) = .inl z := by
      have h := mem (.inl i)
      cases e : g (.inl i) with
      | inl z => rw [e] at h;exact ⟨z,inl_mem_disjSum.mp h,rfl⟩
      | inr p => rw [e] at h;exact (notMem_empty _ (inr_mem_disjSum.mp h)).elim
    choose f hf ef using first
    have fi : Function.Injective f := by
      intro a b e
      have h := ef a
      rw [e,← ef b] at h
      exact Sum.inl.inj (inj h)
    have second (i : I) : ∃ p ∈ Ico (cost (f i)) m, g (.inr (f i)) = .inr p := by
      have h := mem (.inr (f i))
      cases e : g (.inr (f i)) with
      | inr p => rw [e] at h;exact ⟨p,inr_mem_disjSum.mp h,rfl⟩
      | inl z =>
        rw [e] at h
        have eq : z = f i := mem_singleton.mp (inl_mem_disjSum.mp h)
        rw [eq,← ef i] at e
        cases inj e
    choose r hr er using second
    refine ⟨f,r,fi,?_,fun i => ⟨hf i,mem_Ico.mp (hr i)⟩⟩
    intro a b e
    have h := er a
    rw [e,← er b] at h
    exact fi (Sum.inr.inj (inj h))
  rintro ⟨f,r,fi,ri,h⟩ S q qm
  let L := S.filter fun j => r j < q
  have small : L.image f ⊆ (S.biUnion F).filter fun z => cost z < q := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,u,(h i).1⟩,lt_of_le_of_lt (h i).2.1 v⟩
  have big : (S \ L).image r ⊆ Ico q m := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact mem_Ico.mpr ⟨le_of_not_gt fun t => v (mem_filter.mpr ⟨u,t⟩),(h i).2.2⟩
  have lo := card_le_card small
  have up := card_le_card big
  rw [card_image_of_injective _ fi] at lo
  rw [card_image_of_injective _ ri,Nat.card_Ico] at up
  have := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
  omega

end OutwardFan
/-!
# Returning the triple test to Burr's simultaneous choice of images and grades
VH02, Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
Uses B516 (OutwardFan.jointHall, f26756ac) and the two-cut criterion (d953f0b6).
-/
namespace E743.Cut
open Finset
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V]
noncomputable def lowLists (F : I → Finset V) (cost : V → ℕ) (q : ℕ) (i : I) :=
  (F i).filter fun z => cost z < q

theorem backToBurr (F : I → Finset V) (cost : V → ℕ) (m : ℕ)
    (R D : Finset I) (dis : Disjoint R D) (part : R ∪ D = univ) (three : D.card ≤ 3)
    (base : ∀ q ≤ m, ∀ S ⊆ R, val (lowLists F cost q) S < (m : ℤ) - q + 1) :
    (∀ q ≤ m, let K := lowLists F cost q
               let d := (m : ℤ) - q + 1
               (∀ S ⊆ R, val K (S ∪ D) < d) ∧
               (∀ S ⊆ R, val K (S ∪ tightRows K d R D) < d)) ↔
    ∃ f : I → V, ∃ r : I → ℕ, Function.Injective f ∧ Function.Injective r ∧
      ∀ j, f j ∈ F j ∧ cost (f j) ≤ r j ∧ r j < m := by
  rw [← OutwardFan.jointHall]
  have eq (q : ℕ) (S : Finset I) :
      S.biUnion (lowLists F cost q) = (S.biUnion F).filter fun z => cost z < q := by
    ext z
    simp only [lowLists, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨i, hi, hz, h⟩
      exact ⟨⟨i, hi, hz⟩, h⟩
    rintro ⟨⟨i, hi, hz⟩, h⟩
    exact ⟨i, hi, hz, h⟩
  constructor
  · intro h S q hq
    have allS := (twoCuts (lowLists F cost q) _ dis three (base q hq)).mpr (h q hq)
    have le := allS S (by rw [part]; exact subset_univ S)
    unfold val at le
    rw [eq] at le
    omega
  intro h q hq
  apply (twoCuts (lowLists F cost q) _ dis three (base q hq)).mp
  intro S _
  have le := h S q hq
  unfold val
  rw [eq]
  omega

end E743.Cut
