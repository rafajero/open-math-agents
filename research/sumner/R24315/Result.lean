import Lift
import Extend
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Pivot
open Triple Degrees Mixed Run
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem deleted {n s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C E : Finset W} (plan : Layout D o u v w A B C)
    (ha2 : 2 ≤ A.card) (a0 : A.card ≤ 2*s) (b0 : B.card=s) (c0 : C.card=s)
    (sizes : (6 ≤ s ∧ s ≤ 11 ∧ E.card=1) ∨ (12 ≤ s ∧ s ≤ 38 ∧ E.card=2))
    (sub : E ⊆ B ∪ C) (closed : ∀ i ∈ B ∪ C, ∀ j ∈ E, D.Adj i j → i ∈ E)
    (ve : v ∉ E) (we : w ∉ E) : Embeds D G := by
  classical
  apply finish (m:=4*s-2*E.card) ih pat tree host tour plan ha2 a0 b0 c0 (by omega)
  intro P big _ U us eq
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  apply Pivot.lift ih tree tour plan sub (by omega) (by omega) closed ve we big us
  have cc : (B ∪ C).card=B.card+C.card := card_union_of_disjoint (disjoint_union_left.mp plan.ac).2
  have ct := card_insert_le o ((B ∪ C) \ E)
  rw [card_sdiff_of_subset sub,cc] at ct
  obtain ⟨_,su,_,_,_,f,_,fm,fi,fa⟩ := fit ih tree tour
    (mem_insert_self o ((B ∪ C) \ E)) (by omega) (U:=U) (by omega)
  exact ⟨f,fun i hi => su (fm i hi),fi,fa⟩

theorem from35 {n s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha2 : 2 ≤ A.card) (a0 : A.card ≤ 2*s) (b0 : B.card=s) (c0 : C.card=s)
    (large : 35 ≤ s) : Embeds D G := by
  by_cases h : 39 ≤ s
  · exact Directed.mixed ih pat tree host tour plan ha2 (by omega) (by omega) (by omega) (by omega)
  have ar : Recycle.Test (4*s-4) s s 18 8 := by
    have e : s=35 ∨ s=36 ∨ s=37 ∨ s=38 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> unfold Recycle.Test <;> decide
  apply Recycle.extend (m:=4*s-4) (k:=18) (l:=8) ih pat tree host tour plan ha2
    (by omega) (by omega) (by omega) (by omega)
  · rw [b0,c0]; exact ar
  · unfold width need; omega
  · omega
  exact Or.inr (by omega)

theorem from35Dual {n s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (ha2 : 2 ≤ A.card) (a0 : A.card ≤ 2*s) (b0 : B.card=s) (c0 : C.card=s)
    (large : 35 ≤ s) : Embeds D G := by
  classical
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  apply embeds_rev
  exact from35 ih pat rev host gt plan ha2 a0 b0 c0 large

#print axioms deleted
#print axioms from35
#print axioms from35Dual
end SumnerLowDegree.Pivot
