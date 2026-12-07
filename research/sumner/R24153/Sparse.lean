import HighPath
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private degree_sum_finset two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour from CopyHall
namespace Sumner.Round53
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
theorem sparseSupply (b : Bool) (t : G.IsTournament) (hn : 10≤n) (cap : n≤11)
    (host : Fintype.card V=2*n-2) (hs : semi G (n-5)) (few : (highSet G n b).card≤5) :
    6≤(univ.filter fun x => n-2≤degreeS G b x).card ∧
    3*(n-5)-3≤(univ.filter fun x => n-3≤degreeS G b x).card := by
  classical
  let d := degreeS G b
  have maxd (x : V) : d x≤n+2 := by
    have ds := degree_sum_finset (tour t b) univ x (mem_univ _)
    rw [card_univ,host] at ds
    have low : n-5≤(univ.filter fun z => (signed G b).Adj z x).card := by
      cases b <;> first | exact (hs _).1 | exact (hs _).2
    change d x+_=_ at ds
    omega
  have total := two_mul_sum_outDeg_finset (tour t b) (univ : Finset V)
  change 2*(∑ x, d x)=_ at total
  rw [card_univ,host] at total
  have count (j : ℕ) (hj : j=1 ∨ j=2) :
      (∑ x, d x)+(univ.filter (fun x => d x<n-1-j)).card*j ≤ (2*n-2)*(n-2)+20 := by
    have point (x : V) : d x+(if d x<n-1-j then j else 0)≤n-2+(if n-1≤d x then 4 else 0) := by
      have h := maxd x
      split_ifs <;> omega
    have z := sum_le_sum (s:=univ) (fun x _ => point x)
    simp only [sum_add_distrib,sum_ite,sum_const,nsmul_eq_mul,card_univ,host] at z
    simp only [Nat.mul_zero,Nat.add_zero] at z
    change (∑ x, d x)+(univ.filter (fun x => d x<n-1-j)).card*j ≤ (2*n-2)*(n-2)+(highSet G n b).card*4 at z
    exact z.trans (Nat.add_le_add_left (by omega : (highSet G n b).card*4≤20) _)
  have one := count 1 (Or.inl rfl)
  have two := count 2 (Or.inr rfl)
  have split (j : ℕ) := card_filter_add_card_filter_not (s:=univ) (fun x => d x<j)
  have a := split (n-2)
  have z := split (n-3)
  simp only [not_lt,card_univ,host] at a z
  change 6≤(univ.filter fun x => n-2≤d x).card ∧ 3*(n-5)-3≤(univ.filter fun x => n-3≤d x).card
  have casesN : n=10 ∨ n=11 := by omega
  rcases casesN with rfl|rfl <;> norm_num at * <;> omega
end Sumner.Round53
