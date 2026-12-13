import Universal
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem oldStar [DecidableRel G.Adj] {n s : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament) {B C : Finset W} {v w : W}
    (hv : v ∈ B) (hw : w ∈ C) (cn : C.card < n) (star : IsFan D B v) {U : Finset V}
    (b : B.card=s) (c : C.card=s) (lo : 12 ≤ s) (hi : s ≤ 38) (sz : U.card=4*s-4) :
    ∃ p ∈ U, ForkIn G.Adj (Copy D G B v) (Copy D G C w) B.card C.card U p := by
  rw [b,c]
  apply Pivot.star G.Adj tour (subset_univ U) lo hi sz
  · exact fun _ _ _ ys yc => putFan tree tour hv star ys (by omega)
  rw [← c]
  exact fun X _ h => fit (U:=X) ih tree tour hw cn (by omega)

set_option maxHeartbeats 3200000 in
theorem bandOriginal {n s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hi : A.card ≤ 2*s) (b : B.card=s) (c : C.card=s)
    (lo : 6 ≤ s) (up : s ≤ 38) : Embeds D G := by
  classical
  let r := if s ≤ 11 then 1 else 2
  have rr : (s ≤ 11 ∧ r=1) ∨ (11<s ∧ r=2) := by unfold r; split <;> omega
  apply Pivot.finish (m:=4*s-2*r) ih pat tree host tour plan ha hi b c (by omega)
  intro P big _ U us eq
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  obtain ⟨E,sub,ec,ve,we,closed,rest⟩ := peel tree plan r
  have cc : (B ∪ C).card=B.card+C.card := card_union_of_disjoint (disjoint_union_left.mp plan.ac).2
  have ct := card_insert_le o ((B ∪ C) \ E)
  rw [card_sdiff_of_subset sub,cc] at ct
  by_cases full : E.card=r
  · apply Pivot.lift ih tree tour plan sub (by omega) (by omega) closed ve we big us
    obtain ⟨_,su,_,_,_,f,_,fm,fi,fa⟩ := fit ih tree tour
      (mem_insert_self o ((B ∪ C) \ E)) (by omega) (U:=U) (by omega)
    exact ⟨f,fun i hi => su (fm i hi),fi,fa⟩
  have root := rest.resolve_left full
  by_cases cap : 2*(insert o ((B ∪ C) \ E)).card ≤ U.card+(parents D (insert o ((B ∪ C) \ E))).card+1
  · exact Pivot.lift ih tree tour plan sub (by omega) (by omega) closed ve we big us
      (outward tree tour root (by omega) cap)
  obtain ⟨small,_,high⟩ := countArms tree plan ve (by have := diff_room B E;omega)
    (by have := diff_room C E;omega) root
  have empty : E=∅ := card_eq_zero.mp (by omega)
  simp only [empty,sdiff_empty] at high
  simp only [empty,sdiff_empty,card_empty,Nat.sub_zero] at cap ct small
  have fork : ∃ p ∈ U, ForkIn G.Adj (Copy D G B v) (Copy D G C w) B.card C.card U p := by
    rcases high.resolve_left (by omega) with star|star
    · exact oldStar ih tree tour plan.mid plan.right (by omega) star b c (by omega) up (by omega)
    obtain ⟨p,hp,Z,zs,Y,ys,zc,yc,zy,pz,py,y,hy,x,hx,cy,bx,pq,px⟩ :=
      oldStar (U:=U) ih tree tour plan.right plan.mid (by omega) star c b (by omega) up (by omega)
    exact ⟨p,hp,Y,ys,Z,zs,yc,zc,zy.symm,py,pz,x,hx,y,hy,bx,cy,px,pq⟩
  obtain ⟨p,hp,copy⟩ := fork
  exact ⟨p,hp,Pivot.fixed G.Adj tour us copy⟩
#print axioms oldStar
#print axioms bandOriginal
end SumnerLowDegree.Sequence
