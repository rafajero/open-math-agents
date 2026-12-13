import Front22
import SplitRestore
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem protectSet (tour : G.IsTournament) (Z : Finset V) (t : ℕ)
    (S : Finset V) (hx : S ⊆ Z) :
    ∃ H : Finset V, 2*H.card ≤ t*(t+1) ∧ ∀ v ∈ Z, v ∈ Common G.Adj univ S → ∀ z ∉ Z ∪ H, G.Adj z v → t+S.card ≤ #(inc G.Adj (Z ∪ H) v) := by
  classical
  let L := Z.filter fun v => v ∈ Common G.Adj univ S ∧ #(inc G.Adj Z v) < t+S.card
  have obtainF (v : V) : ∃ F ⊆ inc G.Adj univ v \ Z, F.card=min (t+S.card) #(inc G.Adj univ v)-#(inc G.Adj Z v) := by
    have eq : inc G.Adj univ v ∩ Z = inc G.Adj Z v := by ext; simp [inc,and_comm]
    have := card_sdiff_add_card_inter (inc G.Adj univ v) Z
    rw [eq] at this
    exact exists_subset_card_eq (by omega)
  choose F sub size using obtainF
  refine ⟨L.biUnion F,?_,?_⟩
  · have count : ∑ v ∈ L, (#(F v)+#(inc G.Adj L v)) ≤ ∑ _v ∈ L, t := by
      apply sum_le_sum
      intro v h
      obtain ⟨xv,small⟩ := (mem_filter.mp h).2
      have less : #(inc G.Adj L v) + S.card ≤ #(inc G.Adj Z v) := by
        have sep : Disjoint (inc G.Adj L v) S := by
          apply disjoint_left.mpr
          intro y hy ys
          have yl : y ∈ L := (mem_filter.mp hy).1
          exact tour.1 y (dominates (mem_filter.mp yl).2.1 y ys)
        rw [← card_union_of_disjoint sep]
        apply card_le_card
        exact union_subset (filter_subset_filter _ (filter_subset _ _))
          (fun y hy => mem_filter.mpr ⟨hx hy,dominates xv y hy⟩)
      rw [size]
      omega
    rw [sum_add_distrib,sum_const,smul_eq_mul] at count
    have total := Weighted.total (fun x y => G.Adj y x) (Reversal.reverseTour G.Adj tour) L
    change 2*(∑ v ∈ L, #(inc G.Adj L v))+L.card = L.card*L.card at total
    have cost := card_biUnion_le (s:=L) (t:=F)
    have arith : 2*(L.card*t)+L.card ≤ L.card*L.card+t*(t+1) := by
      rcases le_or_gt L.card t with h|h
      · have m := Nat.mul_le_mul_right (t-L.card) h
        rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_comm t L.card] at m
        have a := Nat.mul_le_mul_left L.card h
        have b := Nat.mul_le_mul_right t h
        rw [Nat.mul_succ]
        omega
      · have m := Nat.mul_le_mul_left (L.card-t) (show t+1 ≤ L.card by omega)
        rw [Nat.mul_succ,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm t L.card] at m
        have a := Nat.mul_le_mul_left L.card h.le
        have b := Nat.mul_le_mul_right t h.le
        rw [Nat.mul_succ]
        omega
    omega
  intro v h xv z hz arc
  have base : inc G.Adj Z v ⊆ inc G.Adj (Z ∪ L.biUnion F) v :=
    filter_subset_filter _ subset_union_left
  by_cases small : #(inc G.Adj Z v) < t+S.card
  · have extra : F v ⊆ inc G.Adj (Z ∪ L.biUnion F) v := by
      intro x hx
      exact mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨h,xv,small⟩,hx⟩),
        (mem_filter.mp (mem_sdiff.mp (sub v hx)).1).2⟩
    have sep : Disjoint (inc G.Adj Z v) (F v) := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (sub v b)).2 (mem_filter.mp a).1
    have := card_le_card (union_subset base extra)
    rw [card_union_of_disjoint sep,size] at this
    have strict : #(inc G.Adj (Z ∪ L.biUnion F) v) < #(inc G.Adj univ v) := by
      apply card_lt_card
      refine ⟨filter_subset_filter _ (subset_univ _),fun sub' => hz ?_⟩
      exact (mem_filter.mp (sub' (mem_filter.mpr ⟨mem_univ _,arc⟩))).1
    omega
  exact (le_of_not_gt small).trans (card_le_card base)
#print axioms protectSet
end SumnerLowDegree.FanChain
