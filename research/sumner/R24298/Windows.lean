import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Union

open Finset
namespace SumnerLowDegree.Windows

/-- Indices start at zero. H is occupied, A comprises the parents of the
external forest (including anchors). d is the last child's position or N
if an assignment is missing. B contains the idle holes. -/
theorem window_count (N : ℕ) (H A B : Finset ℕ) (d : ℕ → ℕ) (win : ℕ → ℕ → Prop)
    [DecidableRel win] (sub : A ⊆ H)
    (later : ∀ x ∈ A, x < d x)
    (hit : ∀ x ∈ A, d x < N → d x ∈ H)
    (inj : ∀ x ∈ A, ∀ y ∈ A, d x < N → d x = d y → x = y)
    (half : ∀ l i, l < i → i < N →
      (Ioc l i).card ≤ 2 * ((Ioc l i).filter (win l)).card)
    (busy : ∀ i < N, i ∉ H → i ∉ B → ∃ l ∈ A, l < i ∧ i ≤ d l)
    (take : ∀ l ∈ A, ∀ j, l < j → j < d l → j < N → win l j → j ∈ H)
    (priority : ∀ l ∈ A, ∀ x ∈ A, l < x → d x < d l → d x < N → ¬win l (d x)) :
    ∀ t ≤ N, (range t \ H).card ≤ ((range t ∩ (H \ A)).card + (range t ∩ B).card) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro tn
    cases t with
    | zero => simp
    | succ i =>
      have prev := ih i (by omega) (by omega)
      have mono (S : Finset ℕ) : (range i ∩ S).card ≤ (range (i+1) ∩ S).card :=
        card_le_card (fun x hx => mem_inter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_inter.mp hx).1)),(mem_inter.mp hx).2⟩)
      by_cases hi : i ∈ H
      · rw [range_add_one,insert_sdiff_of_mem _ hi,← range_add_one]
        have := mono (H \ A)
        have := mono B
        omega
      by_cases bi : i ∈ B
      · have inc : (range (i+1) ∩ B).card = (range i ∩ B).card+1 := by
          rw [range_add_one,insert_inter_of_mem bi,card_insert_of_notMem (by simp)]
        have := mono (H \ A)
        rw [range_add_one,insert_sdiff_of_notMem _ hi,card_insert_of_notMem (by simp),← range_add_one]
        omega
      obtain ⟨a,ha,ai,ad⟩ := busy i (by omega) hi bi
      let U := A.filter fun x => x < i ∧ i ≤ d x
      have pos : U.Nonempty := ⟨a,mem_filter.mpr ⟨ha,ai,ad⟩⟩
      let l := U.max' pos
      obtain ⟨hl,li,ld⟩ := mem_filter.mp (show l ∈ U from max'_mem U pos)
      have strict : i < d l := by
        by_contra! no
        have e : d l = i := by omega
        exact hi (e ▸ hit l hl (by omega))
      let W := Ioc l i
      let O := W.filter (win l)
      have occ : O ⊆ W ∩ H := by
        intro j hj
        obtain ⟨w,g⟩ := mem_filter.mp hj
        obtain ⟨u,v⟩ := mem_Ioc.mp w
        exact mem_inter.mpr ⟨w,take l hl j u (by omega) (by omega) g⟩
      have done (x) (hx : x ∈ W ∩ A) : d x < i := by
        obtain ⟨w,m⟩ := mem_inter.mp hx
        obtain ⟨u,v⟩ := mem_Ioc.mp w
        have ne : x ≠ i := fun e => hi (e ▸ sub m)
        by_contra! no
        exact (not_le.mpr u) (le_max' U x (mem_filter.mpr ⟨m,by omega,no⟩))
      have children : (W ∩ A).image d ⊆ (W ∩ H) \ O := by
        intro j hj
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
        have dx := done x hx
        obtain ⟨w,m⟩ := mem_inter.mp hx
        obtain ⟨u,v⟩ := mem_Ioc.mp w
        have := later x m
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hit x m (by omega)⟩,
          fun g => priority l hl x m u (by omega) (by omega) (mem_filter.mp g).2⟩
      have cnt := card_le_card children
      rw [card_image_of_injOn (by
        intro x hx y hy eq
        exact inj x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
          (lt_trans (done x hx) tn) eq),card_sdiff_of_subset occ] at cnt
      have width : W.card ≤ 2*O.card := half l i li tn
      have bound : (W \ H).card ≤ (W ∩ (H \ A)).card := by
        rw [show W ∩ (H \ A) = (W ∩ H) \ (W ∩ A) by ext; simp; tauto,
          card_sdiff_of_subset (show W ∩ A ⊆ W ∩ H from fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,sub (mem_inter.mp hx).2⟩)]
        have := card_sdiff_add_card_inter W H
        have := card_le_card occ
        omega
      have small := ih (l+1) (by omega) (by omega)
      have split : range (i+1) = range (l+1) ∪ W := by
        ext x
        simp [W]
        omega
      have sep : Disjoint (range (l+1)) W := by
        apply disjoint_left.mpr
        intro x h k
        exact (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp h))) (mem_Ioc.mp k).1
      rw [split,union_sdiff_distrib,card_union_of_disjoint (sep.mono sdiff_subset sdiff_subset),
        union_inter_distrib_right,card_union_of_disjoint (sep.mono inter_subset_left inter_subset_left),
        union_inter_distrib_right,card_union_of_disjoint (sep.mono inter_subset_left inter_subset_left)]
      omega

#print axioms window_count
end SumnerLowDegree.Windows
