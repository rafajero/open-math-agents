import Select20
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 1500000 in
theorem seeded (T : G.IsTournament) {k : ℕ} (x : V) (high : k ≤ #(out G.Adj univ x))
    (bad : Blocked G k) (five : 5 ≤ k) (room : k+1 ≤ Fintype.card V)
    (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (i : ℕ) (start : 3 ≤ i) (limit : 3*i ≤ k+13) :
    ∃ P : Finset V, P.card=i ∧ 2*k+3 ≤ #(Common G.Adj univ P)+i ∧
      2^i*(#(Common G.Adj univ P)+13)+2*k ≤ 2*#(out G.Adj univ x)+32+2^i*(k+2*i) := by
  induction i, start using Nat.le_induction with
  | base =>
    have mass : #(Common G.Adj univ {x}) = #(out G.Adj univ x) := by
      congr 1
      ext v
      simp [Common,out]
    have b := forceLarge T bad ∅ x (by simp [Common]) (by simpa [Common] using room) high (by simp)
    have a : #({x} : Finset V)=1 := card_singleton _
    obtain ⟨B,d,e,f⟩ := advance T bad five few {x} (by omega) b
    obtain ⟨C,g,h,j⟩ := advance T bad five few B (by omega) e
    refine ⟨C,by omega,by omega,?_⟩
    rw [show (2:ℕ)^3=8 by decide]
    omega
  | succ i hi ih =>
    obtain ⟨P,a,b,c⟩ := ih (by omega)
    obtain ⟨Q,d,e,f⟩ := advance T bad five few P (by omega) (by rwa [a])
    refine ⟨Q,by omega,by omega,?_⟩
    have step : 2*(#(Common G.Adj univ Q)+13)+(k+2*i) ≤
        (#(Common G.Adj univ P)+13)+2*(k+2*(i+1)) := by omega
    have aux := Nat.mul_le_mul_left (2^i) step
    rw [Nat.mul_add, Nat.mul_add (2^i) (#(Common G.Adj univ P)+13),
      ← Nat.mul_assoc, ← Nat.mul_assoc (2^i) 2 (k+2*(i+1))] at aux
    rw [pow_succ]
    omega
#print axioms seeded

theorem gapScore (T : G.IsTournament) {k : ℕ} (x : V) (high : k ≤ #(out G.Adj univ x))
    (bad : Blocked G k) (five : 5 ≤ k) (room : k+1 ≤ Fintype.card V)
    (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (i : ℕ) (start : 3 ≤ i) (limit : 3*i ≤ k+13) :
    2^i*(k+16-3*i)+2*k ≤ 2*#(out G.Adj univ x)+32 := by
  obtain ⟨P,_,b,c⟩ := seeded T x high bad five room few i start limit
  have aux := Nat.mul_le_mul_left (2^i)
    (show (k+16-3*i)+(k+2*i) ≤ #(Common G.Adj univ P)+13 by omega)
  rw [Nat.mul_add] at aux
  omega
#print axioms gapScore
end SumnerLowDegree.FanChain
