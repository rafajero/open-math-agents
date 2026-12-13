import Flex
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Directed
open Triple Degrees Mixed Run

theorem cube {b c k : ℕ} (hc : 2 ≤ c) (ord : c ≤ b)
    (bd : width b c + 2*k+3 ≤ 2*(b+c))
    (cur : 17*((b+c)*(b+c)) ≤ 4*(k*(k*k))) :
    Test (width b c + 2*k+3) b c k := by
  let u := width b c+k+3
  let x := u-(2*b-2)+1
  let y := 16*(u-b-(2*c-2))-33
  have cost : width b c = max (2*b-2) (b+2*c-2) := by unfold width need; omega
  unfold Test
  rw [show width b c+2*k+3-k = u by unfold u; omega]
  refine ⟨by omega,by omega,?_⟩
  have w := Nat.mul_le_mul (show u-1 ≤ 2*(b+c) by unfold u; omega)
    (show u ≤ 2*(b+c) by unfold u; omega)
  rw [Nat.mul_mul_mul_comm 2 _ 2 _] at w
  have p := Nat.mul_le_mul (show k ≤ x by unfold x u; omega)
    (show 16*k ≤ y by unfold y u; omega)
  rw [Nat.mul_left_comm k 16 k] at p
  have z := Nat.mul_le_mul_left k p
  rw [Nat.mul_left_comm k 16 (k*k)] at z
  have xy := Nat.mul_pos (show 0 < x by unfold x u; omega)
    (show 0 < y by unfold y u; omega)
  change 17*((u-1)*u) < (k+1)*(x*y)
  rw [Nat.succ_mul k (x*y)]
  omega

theorem linear {b c : ℕ} (ord : c ≤ b) (bal : b ≤ 2*c+5) (big : 2560 ≤ b+c) :
    Test (8*(b+c)/5) b c 127 := by
  let d := b+c
  let u := 8*d/5-127
  let x := u-(2*b-2)+1
  let y := 16*(u-b-(2*c-2))-33
  have gd : 2560 ≤ d := big
  have eqd : d=b+c := rfl
  have low : 155*d ≤ 100*u := by unfold u; omega
  have high : 5*u ≤ 8*d := by unfold u; omega
  have mu : 8*d/5 = u+127 := by unfold u; omega
  unfold Test
  change 2*b-2+127 ≤ 8*d/5 ∧ b+(2*c-2)+127+3 ≤ 8*d/5 ∧ 17*((u-1)*u) < 128*(x*y)
  refine ⟨by omega, by omega, ?_⟩
  have w := Nat.mul_le_mul (show 5*(u-1) ≤ 8*d by omega) high
  rw [Nat.mul_mul_mul_comm 5 _ 5 _, Nat.mul_mul_mul_comm 8 _ 8 _] at w
  have pos := Nat.mul_pos (show 0 < d by omega) (show 0 < d by omega)
  by_cases h : 100*b ≤ 56*d
  · have v := Nat.mul_le_mul (show 43*d ≤ 100*x by unfold x; omega)
      (show 799*d ≤ 1000*y by unfold y; omega)
    rw [Nat.mul_mul_mul_comm 43 _ 799 _,Nat.mul_mul_mul_comm 100 _ 1000 _] at v
    omega
  have v := Nat.mul_le_mul (show 21*d ≤ 100*x by unfold x; omega)
    (show 175*d ≤ 100*y by unfold y; omega)
  rw [Nat.mul_mul_mul_comm 21 _ 175 _,Nat.mul_mul_mul_comm 100 _ 100 _] at v
  omega

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}
theorem scaling {n k : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout D o u v w A B C)
    (lo : 2 ≤ A.card) (hc : 2 ≤ C.card) (ord : C.card ≤ B.card)
    (bal : B.card ≤ 2*C.card+5) (band : B.card ≤ 3*C.card)
    (bd : width B.card C.card + 2*k+3 ≤ 2*(B.card+C.card))
    (cur : 17*((B.card+C.card)*(B.card+C.card)) ≤ 4*(k*(k*k)))
    (cap : 2*(A.card+B.card+C.card)+15*(width B.card C.card+2*k+3) ≤ 32*(B.card+C.card)+13) :
    Embeds D G :=
  flex ih pat tree host tour plan lo hc ord bal band (cube hc ord bd cur)
    (by omega) bd (Or.inl cap)

theorem longArm {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout D o u v w A B C)
    (lo : 2 ≤ A.card) (hi : A.card ≤ 3*(B.card+C.card)) (ord : C.card ≤ B.card)
    (bal : B.card ≤ 2*C.card+5) (big : 2560 ≤ B.card+C.card) : Embeds D G := by
  have q := linear ord bal big
  exact flex ih pat tree host tour plan lo (by omega) ord bal (by omega) q
    (by unfold width need; omega) (by omega) (Or.inl (by omega))

theorem longDual {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (lo : 2 ≤ A.card) (hi : A.card ≤ 3*(B.card+C.card)) (ord : C.card ≤ B.card)
    (bal : B.card ≤ 2*C.card+5) (big : 2560 ≤ B.card+C.card) : Embeds D G := by
  classical
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  apply embeds_rev
  exact longArm ih pat rev host gt plan lo hi ord bal big

#print axioms longDual
#print axioms cube
#print axioms linear
#print axioms scaling
#print axioms longArm
end SumnerLowDegree.Directed
