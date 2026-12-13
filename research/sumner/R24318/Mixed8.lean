import Chain8
import Short8
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Leaves
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem mixed8 {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hi : A.card ≤ B.card+C.card) (ord : C.card ≤ B.card)
    (ratio : B.card ≤ 2*C.card+8) : Embeds D G := by
  classical
  let d := B.card+C.card
  have dc : B.card+C.card=d := rfl
  have pos := card_pos.mpr (show C.Nonempty from ⟨w,plan.right⟩)
  by_cases old : B.card ≤ 2*C.card+6
  · exact Pin.mixed6 ih pat tree host tour plan ha hi ord old
  have edge : (B.card=2*C.card+7 ∨ B.card=2*C.card+8) := by omega
  by_cases one : C.card=1
  · exact chain8 (m:=2*B.card+1) ih pat tree host tour plan ha hi dc edge (Or.inl (by omega))
      (fun P h => oneFork ih pat tree tour plan ha (by omega) one P (by omega))
  by_cases big : 111 ≤ d
  · let m := (238*d-259)/120
    apply chain8 (m:=m) ih pat tree host tour plan ha hi dc edge (by unfold m;omega)
    intro P _ _ U us sz
    have size : A.card+B.card+C.card=n-1 := by
      rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
        card_erase_of_mem (mem_univ _),card_univ,pat]
    have sb : SupplyAt univ B.card (Copy D G B v) :=
      fun _ _ h => fit ih tree tour plan.mid (by omega) (by omega)
    have sc : SupplyAt univ C.card (Copy D G C w) :=
      fun _ _ h => fit ih tree tour plan.right (by omega) (by omega)
    obtain ⟨p,hp,f⟩ := Directed.directedSource G.Adj tour (subset_univ U)
      sb sc (cost edge dc big sz)
    exact ⟨p,hp,Leaves.always G.Adj tour us f⟩
  let m := if d ≤ 22 then 2*d-2 else if d ≤ 50 then 2*d-3 else 2*d-4
  have sizes : (12 ≤ d ∧ d ≤ 22 ∧ m=2*d-2) ∨ (23 ≤ d ∧ d ≤ 50 ∧ m=2*d-3) ∨
      (51 ≤ d ∧ d ≤ 110 ∧ m=2*d-4) := by unfold m; split_ifs <;> omega
  apply chain8 (m:=m) ih pat tree host tour plan ha hi dc edge (by rcases sizes with h|h|h <;> omega)
  intro P h hp U us eq
  obtain ⟨p,hu,hc⟩ := edgeFork ih pat tree tour plan ha dc edge sizes P (by omega) hp U us eq
  refine ⟨p,hu,?_⟩
  intro J _ ok
  rw [ok.resolve_right (fun h => one h.1)]
  exact hc

theorem mixed8Dual {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (ha : 2 ≤ A.card) (hi : A.card ≤ B.card+C.card) (ord : C.card ≤ B.card)
    (ratio : B.card ≤ 2*C.card+8) : Embeds D G := by
  classical
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  apply embeds_rev
  exact mixed8 ih pat rev host gt plan ha hi ord ratio

#print axioms mixed8
#print axioms mixed8Dual
end SumnerLowDegree.Leaves
