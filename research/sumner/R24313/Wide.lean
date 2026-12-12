import Range
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Run
open Mixed

set_option maxHeartbeats 1600000 in
theorem wide {a b c : ℕ} (ha : 2 ≤ a) (hi : a ≤ b+c) (ord : c ≤ b)
    (bal : b ≤ 2*c) (big : 148 ≤ b+c) :
    Budget7 a b c ((252*(b+c)-259)/127) 30 := by
  let m := (252*(b+c)-259)/127
  let x := m-30-(2*b-2)+1
  let y := m-30-b-(2*c-2)+1
  let z := 3*m-4*(b+c)-81
  let r := b-c
  have zx : 3*z ≤ 3*x+2*(3*y) := by unfold z x y m; omega
  have ord' : y ≤ x := by unfold x y m; omega
  have e : 2*y = 2*y-r+r := by unfold y r m; omega
  unfold Budget7
  refine ⟨ha,by omega,ord,bal,by omega,by omega,by omega,by omega,by omega,?_⟩
  change 2*(m-31)*(m-30) < 31*(x*y)
  by_cases h : x ≤ 4*y
  · have sq := product (3*x) (3*y) z (by omega) (by omega) zx
    have one : (25262)*(m-31) ≤ 33101*z := by unfold z m; omega
    have two : (25262)*(m-30) ≤ 33101*z := by unfold z m; omega
    have mul := Nat.mul_le_mul one two
    rw [show 25262*(m-31)*(25262*(m-30))=25262*25262*((m-31)*(m-30)) by
      exact Nat.mul_mul_mul_comm _ _ _ _,show 33101*z*(33101*z)=33101*33101*(z*z) by exact Nat.mul_mul_mul_comm _ _ _ _] at mul
    rw [show 3*x*(3*y)=9*(x*y) by rw [show 9=3*3 by decide]; ac_rfl] at sq
    rw [Nat.mul_assoc 2 (m-31) (m-30)]
    have : 0 < (m-31)*(m-30) := Nat.mul_pos (by unfold m; omega) (by unfold m; omega)
    omega
  have q := spread (2*x) (2*y-r) r
  rw [← e] at q
  have sql := q.resolve_right (by omega)
  have l : 2*(m-31)*(m-30) < 31*((x+r)*(2*y-r))/2 := by
    have u : 2*(m-31)*(m-30) < 31*((x+r)*((2*y-r)/2)) := by
      apply scale _ _ _ 14686 5224 33101 33101 (by unfold m; omega) (by decide)
      · unfold x r m; omega
      · unfold y r m; omega
    have v := Nat.mul_le_mul_left (31*(x+r)) (show 2*((2*y-r)/2) ≤ 2*y-r by omega)
    rw [show 31*(x+r)*(2*((2*y-r)/2))=2*(31*((x+r)*((2*y-r)/2))) by ac_rfl,
      Nat.mul_assoc 31 (x+r) (2*y-r)] at v
    omega
  rw [← Nat.mul_add, Nat.mul_assoc 2 (x+r),show 2*x*(2*y)=4*(x*y) by rw [show 4=2*2 by decide]; ac_rfl] at sql
  omega

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}
theorem dual {n m k : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (budget : Budget7 A.card B.card C.card m k) : Embeds D G := by
  classical
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  apply embeds_rev
  exact seven ih pat rev host gt plan budget

#print axioms wide
#print axioms dual
end SumnerLowDegree.Run
