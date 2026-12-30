/- Erdős 580, OH14. Rafael Jerônimo de Lima e Silva with Codex.
Low-column alternative suggested by rev14. We use a single global
Hall obstruction. Only the finite center certificate is proved here. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace E580.OH14
open Finset
variable {V : Type*} [DecidableEq V]

/-- A maximum deficiency set, chosen empty in the Hall case. -/
theorem barrier (L : Finset V) (D : V → Finset V) :
    ∃ U ⊆ L, (U = ∅ ∨ (U.biUnion D).card < U.card) ∧
      ∀ W ⊆ L, W.card + (U.biUnion D).card ≤ U.card + (W.biUnion D).card := by
  obtain ⟨U,hU,hmax⟩ := exists_max_image L.powerset
    (fun W => (W.card : ℤ) - (W.biUnion D).card) L.powerset_nonempty
  by_cases h : (U.biUnion D).card < U.card
  · refine ⟨U, mem_powerset.mp hU, Or.inr h, fun W hW => ?_⟩
    have hi := hmax W (mem_powerset.mpr hW)
    omega
  · refine ⟨∅, empty_subset _, Or.inl rfl, fun W hW => ?_⟩
    have hi := hmax W (mem_powerset.mpr hW)
    simp
    omega

/-- All residual lists are matched simultaneously, outside the barrier. -/
theorem outsideMatching (L U : Finset V) (D : V → Finset V) (hu : U ⊆ L)
    (opt : ∀ W ⊆ L, W.card + (U.biUnion D).card ≤ U.card + (W.biUnion D).card) :
    ∃ f : ↥(L \ U) → V, Function.Injective f ∧
      ∀ z : ↥(L \ U), f z ∈ D z.val \ U.biUnion D := by
  apply (all_card_le_biUnion_card_iff_existsInjective'
    (fun z : ↥(L \ U) => D z \ U.biUnion D)).mp
  intro I
  let W := I.image (fun z => z.val)
  have hW : W ⊆ L \ U := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact z.property
  have hdis : Disjoint U W :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hW h')).2 h
  have hi := opt (U ∪ W) (union_subset hu (hW.trans sdiff_subset))
  rw [card_union_of_disjoint hdis, union_biUnion] at hi
  have hcard : W.card = I.card := card_image_of_injective _ Subtype.val_injective
  have sub : (U.biUnion D ∪ W.biUnion D) \ U.biUnion D ⊆
      I.biUnion (fun z => D z.val \ U.biUnion D) := by
    intro v hv
    obtain ⟨h,hn⟩ := mem_sdiff.mp hv
    obtain ⟨x,hx,hv'⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left hn)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨hv',hn⟩⟩
  apply le_trans _ (card_le_card sub)
  rw [card_sdiff_of_subset subset_union_left]
  omega

omit [DecidableEq V] in
theorem countIncidences (S : Finset V) (P : V → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then 1 else 0 : ℕ) = (S.filter P).card := by
  rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]

/-- A two-sided incidence count with no regularity or error term. -/
theorem densePosition (S H : Finset V) (N : V → Finset V)
    (hS : S.card = 2 * H.card) (pos : 0 < H.card)
    (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (deg : ∀ x ∈ H, H.card ≤ (S ∩ N x).card) :
    ∃ z ∈ S, H.card ≤ 2 * (H ∩ N z).card := by
  by_contra! h
  have ne : S.Nonempty := card_pos.mp (by omega)
  have bad : (∑ z ∈ S, ((H ∩ N z).card + (H ∩ N z).card)) <
      ∑ _z ∈ S, H.card :=
    sum_lt_sum_of_nonempty ne fun z hz => by have := h z hz; omega
  have eq : (∑ z ∈ S, (H ∩ N z).card) = ∑ x ∈ H, (S ∩ N x).card := by
    calc
      _ = ∑ z ∈ S, ∑ x ∈ H, if x ∈ N z then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro z _
        rw [countIncidences]
        congr 1
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        simp_rw [hsym x]
        rw [countIncidences]
        congr 1
  have lo : (∑ _x ∈ H, H.card) ≤ ∑ x ∈ H, (S ∩ N x).card := sum_le_sum deg
  rw [sum_const_nat (m := H.card) (by intros; rfl)] at lo
  rw [sum_add_distrib, eq, sum_const_nat (s := S) (m := H.card) (by intros; rfl),
      hS, Nat.mul_assoc] at bad
  omega

/-- Every high outside C avoids U and has at least |U| high neighbors. -/
theorem avoid (L H U : Finset V) (N : V → Finset V)
    (bal : L.card = H.card) (hu : U ⊆ L)
    (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (deg : ∀ x ∈ H, H.card ≤ ((H ∪ L) ∩ N x).card)
    {x : V} (hx : x ∈ H \ U.biUnion (fun z => H ∩ N z)) :
    L ∩ N x ⊆ L \ U ∧ U.card ≤ (H ∩ N x).card := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
  have sub : L ∩ N x ⊆ L \ U := by
    intro z hz
    obtain ⟨hl,he⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨hl, fun h => hn (mem_biUnion.mpr
      ⟨z,h,mem_inter.mpr ⟨hh,(hsym z x).mp he⟩⟩)⟩
  refine ⟨sub, ?_⟩
  have ds := card_le_card sub
  rw [card_sdiff_of_subset hu] at ds
  have g := deg x hh
  rw [union_inter_distrib_right] at g
  have := card_union_le (H ∩ N x) (L ∩ N x)
  have := card_le_card hu
  omega

/-- One injection common to all eligible centers. Its range may contain
the chosen center itself, costing at most one pair on restriction. -/
theorem lowCenters (L H : Finset V) (N : V → Finset V)
    (dis : Disjoint H L) (bal : L.card = H.card) (pos : 0 < H.card)
    (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (deg : ∀ x ∈ H, H.card ≤ ((H ∪ L) ∩ N x).card) :
    ∃ U ⊆ L, ∃ C ⊆ H, (U = ∅ ∨ C.card < U.card) ∧
      (∃ f : ↥(L \ U) → V, Function.Injective f ∧
        ∀ z : ↥(L \ U), f z ∈ (H ∩ N z.val) \ C) ∧
      (∀ x ∈ H \ C, L ∩ N x ⊆ L \ U ∧ U.card ≤ (H ∩ N x).card) ∧
      ∃ x ∈ H \ C, ∃ z ∈ N x, H.card ≤ 2 * (H ∩ N z).card := by
  let D := fun z => H ∩ N z
  obtain ⟨U,hu,hdef,hmax⟩ := barrier L D
  let C := U.biUnion D
  have hc : C ⊆ H := by
    intro y hy
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hz).1
  have out := fun x (hx : x ∈ H \ C) => avoid L H U N bal hu hsym deg hx
  refine ⟨U,hu,C,hc,hdef,outsideMatching L U D hu hmax,out,?_⟩
  by_cases small : 2 * C.card < H.card
  · have size : (H ∪ L).card = 2 * H.card := by
      rw [card_union_of_disjoint dis, bal, Nat.two_mul]
    obtain ⟨z,_,hz⟩ := densePosition (H ∪ L) H N size pos hsym deg
    obtain ⟨x,hx,hxc⟩ := exists_mem_notMem_of_card_lt_card
      (show C.card < (H ∩ N z).card by omega)
    obtain ⟨hh,he⟩ := mem_inter.mp hx
    exact ⟨x,mem_sdiff.mpr ⟨hh,hxc⟩,z,(hsym x z).mp he,hz⟩
  have gap : C.card < U.card := by
    rcases hdef with h|h
    · have emp : C = ∅ := by simp [C,h]
      rw [emp,card_empty] at small
      omega
    · exact h
  have ul := card_le_card hu
  obtain ⟨x,hx,hxc⟩ := exists_mem_notMem_of_card_lt_card
    (show C.card < H.card by omega)
  have ho := mem_sdiff.mpr ⟨hx,hxc⟩
  have hdeg := (out x ho).2
  obtain ⟨z,hz,hzc⟩ := exists_mem_notMem_of_card_lt_card (gap.trans_le hdeg)
  obtain ⟨hh,he⟩ := mem_inter.mp hz
  have := (out z (mem_sdiff.mpr ⟨hh,hzc⟩)).2
  exact ⟨x,ho,z,he,by omega⟩

end E580.OH14
