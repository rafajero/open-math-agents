import DegreeCases
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
open private degree_sum_finset two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour splitCount from CopyHall
open private highExists from SelectCore
namespace Sumner.Round49
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
theorem moderateStar (hn : 11≤n) (host : Fintype.card V=2*n-2) (t : G.IsTournament) :
    ∃ b x, ∃ H : Finset V, n-1≤degreeS G b x ∧ (if 13≤n then 9 else 6)≤H.card ∧
      ∀ y∈H, (signed G b).Adj x y ∧ n-3≤degreeS G (!b) y := by
  classical
  have total (v : V) : degreeS G true v + degreeS G false v + 1=2*n-2 := by
    have z := degree_sum_finset t univ v (mem_univ v)
    rw [card_univ,host] at z
    change degreeS G true v+degreeS G false v=_ at z
    omega
  let extreme (b : Bool) := univ.filter (fun v => degreeS G (!b) v < n-3)
  have dis : Disjoint (extreme true) (extreme false) := by
    apply disjoint_left.mpr
    intro v hv hw
    have a := (mem_filter.mp hv).2
    have b := (mem_filter.mp hw).2
    change degreeS G false v<n-3 at a
    change degreeS G true v<n-3 at b
    have := total v
    omega
  have card := card_le_univ ((extreme true) ∪ (extreme false))
  rw [card_union_of_disjoint dis,host] at card
  obtain ⟨b,small⟩ : ∃ b, (extreme b).card ≤ n-1 := by
    by_cases h : (extreme true).card≤n-1
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  let A := extreme b
  by_cases empty : A=∅
  · obtain ⟨x,hx⟩ := highExists (by omega) host t b
    let H := univ.filter ((signed G b).Adj x)
    change n-1≤H.card at hx
    refine ⟨b,x,H,hx,by split <;> omega,?_⟩
    intro y hy
    refine ⟨(mem_filter.mp hy).2,?_⟩
    by_contra! bad
    have mem : y∈A := mem_filter.mpr ⟨mem_univ _,bad⟩
    simp [empty] at mem
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨x,hx,low⟩ : ∃ x∈A, 2*(A.filter ((signed G b).Adj x)).card < A.card := by
    by_contra! h
    have bound := sum_le_sum h
    have eq := two_mul_sum_outDeg_finset (tour t b) A
    rw [←mul_sum] at bound
    simp only [sum_const,nsmul_eq_mul] at bound
    have lt := Nat.mul_lt_mul_of_pos_left (show A.card-1<A.card by omega) pos
    exact (Nat.not_le_of_gt lt) (bound.trans_eq eq)
  let H := (univ\A).filter ((signed G b).Adj x)
  have split := splitCount A ((signed G b).Adj x)
  have lo := (mem_filter.mp hx).2
  change degreeS G (!b) x<n-3 at lo
  have sum := total x
  have hi : n+1≤degreeS G b x := by cases b <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega
  change H.card+_=degreeS G b x at split
  change A.card≤n-1 at small
  refine ⟨b,x,H,by omega,by split <;> omega,?_⟩
  intro y hy
  obtain ⟨hw,xy⟩ := mem_filter.mp hy
  have no := (mem_sdiff.mp hw).2
  exact ⟨xy,le_of_not_gt (fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
end Sumner.Round49
