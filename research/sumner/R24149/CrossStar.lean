import DegreeCases
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
open private degree_sum_finset two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour splitCount from CopyHall
open private highExists from SelectCore
namespace Sumner.Round49
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
theorem crossStar (hn : 11≤n) (host : Fintype.card V=2*n-2) (t : G.IsTournament) :
    ∃ b x, ∃ H : Finset V, n-1≤degreeS G b x ∧ 6≤H.card ∧
      ∀ y∈H, (signed G b).Adj x y ∧ n-1≤degreeS G (!b) y := by
  classical
  have total (v : V) : degreeS G true v + degreeS G false v + 1=2*n-2 := by
    have z := degree_sum_finset t univ v (mem_univ v)
    rw [card_univ,host] at z
    change degreeS G true v+degreeS G false v=_ at z
    omega
  have dis : Disjoint (highSet G n true) (highSet G n false) := by
    apply disjoint_left.mpr
    intro v hv hw
    have a := (mem_filter.mp hv).2
    have b := (mem_filter.mp hw).2
    change n-1≤degreeS G true v at a
    change n-1≤degreeS G false v at b
    have := total v
    omega
  have card := card_le_univ ((highSet G n true) ∪ (highSet G n false))
  rw [card_union_of_disjoint dis,host] at card
  obtain ⟨b,small⟩ : ∃ b, (highSet G n b).card ≤ n-1 := by
    by_cases h : (highSet G n true).card≤n-1
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  let A := highSet G n b
  obtain ⟨v,hv⟩ := highExists (by omega) host t b
  have pos : 0<A.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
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
  have hi := (mem_filter.mp hx).2
  change n-1≤degreeS G b x at hi
  change H.card+_=degreeS G b x at split
  change A.card≤n-1 at small
  refine ⟨b,x,H,hi,by omega,?_⟩
  intro y hy
  obtain ⟨hw,xy⟩ := mem_filter.mp hy
  have no := (mem_sdiff.mp hw).2
  have lo : ¬n-1≤degreeS G b y := fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩)
  have sum := total y
  exact ⟨xy,by cases b <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega⟩
end Sumner.Round49
