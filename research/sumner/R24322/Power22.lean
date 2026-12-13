import Step22
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 2500000 in
theorem power (T : G.IsTournament) {k m a : ℕ} (bad : Trapped G k m a)
    (five : 5 ≤ k) (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (S : Finset V) (size : S.card=m) (ready : Ready G m a S)
    (large : 2*k+5 ≤ #(Common G.Adj univ S))
    (i : ℕ) (start : 5 ≤ i) (limit : 3*i ≤ k+19) :
    ∃ P : Finset V, Ready G m a P ∧ P.card=m+i ∧ 2*k+5 ≤ #(Common G.Adj univ P)+i ∧
      2^i*(#(Common G.Adj univ P)+17)+k ≤ #(Common G.Adj univ S)+100+2^i*(k+2*i) := by
  induction i, start using Nat.le_induction with
  | base =>
    obtain ⟨A,ra,a1,a2,a3⟩ := grow (i:=0) T bad five few S size ready (by omega) large
    obtain ⟨B,rb,b1,b2,b3⟩ := grow (i:=1) T bad five few A (by omega) ra (by omega) a2
    obtain ⟨C,rc,c1,c2,c3⟩ := grow (i:=2) T bad five few B (by omega) rb (by omega) b2
    obtain ⟨D,rd,d1,d2,d3⟩ := grow (i:=3) T bad five few C (by omega) rc (by omega) c2
    obtain ⟨E,re,e1,e2,e3⟩ := grow (i:=4) T bad five few D (by omega) rd (by omega) d2
    refine ⟨E,re,by omega,e2,?_⟩
    rw [show (2:ℕ)^5=32 by decide]
    omega
  | succ i hi ih =>
    obtain ⟨P,rp,cnt,b,c⟩ := ih (by omega)
    obtain ⟨Q,rq,d,e,f⟩ := grow T bad five few P cnt rp (by omega) b
    refine ⟨Q,rq,by omega,e,?_⟩
    have step : 2*(#(Common G.Adj univ Q)+17)+(k+2*i) ≤
        (#(Common G.Adj univ P)+17)+2*(k+2*(i+1)) := by omega
    have aux := Nat.mul_le_mul_left (2^i) step
    rw [Nat.mul_add, Nat.mul_add (2^i) (#(Common G.Adj univ P)+17),
      ← Nat.mul_assoc, ← Nat.mul_assoc (2^i) 2 (k+2*(i+1))] at aux
    rw [pow_succ]
    omega
#print axioms power

theorem commonGap (T : G.IsTournament) {k m a : ℕ} (bad : Trapped G k m a)
    (five : 5 ≤ k) (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (space : 2*k+5+m ≤ Fintype.card V)
    (S : Finset V) (size : S.card=m)
    (safe : ∀ c ∈ S, k ≤ #(out G.Adj univ c) ∧ a+m ≤ #(inc G.Adj univ c))
    (i : ℕ) (start : 5 ≤ i) (limit : 3*i ≤ k+19) :
    2^i*(k+22-3*i)+k ≤ #(Common G.Adj univ S)+100 := by
  have big := initial T bad space S size.le safe
  obtain ⟨P,_,_,b,c⟩ := power T bad five few S size (fun v hv => Or.inr (safe v hv).2)
    (by omega) i start limit
  have aux := Nat.mul_le_mul_left (2^i)
    (show (k+22-3*i)+(k+2*i) ≤ #(Common G.Adj univ P)+17 by omega)
  rw [Nat.mul_add] at aux
  omega
#print axioms commonGap
end SumnerLowDegree.FanChain
