import Pruning
import ChainWide
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 3800000 in
theorem localFork [DecidableRel G.Adj] {n d m : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha2 : 2 ≤ A.card) (dc : B.card+C.card=d)
    (ord : C.card ≤ B.card) (ratio : B.card ≤ 2*C.card+5) (band : B.card ≤ 3*C.card+3)
    (sizes : (10 ≤ d ∧ d ≤ 22 ∧ m=2*d-2) ∨ (23 ≤ d ∧ d ≤ 50 ∧ m=2*d-3) ∨
      (51 ≤ d ∧ d ≤ 83 ∧ m=2*d-4))
    (P : Finset V) (big : 3 ≤ P.card) (_ : P.card ≤ 6)
    (U : Finset V) (us : U ⊆ Common G.Adj univ P) (eq : U.card=m) :
    ∃ p ∈ U, Can G.Adj univ P U (Copy D G B v) (Copy D G C w) B.card C.card p := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  let r := if d ≤ 22 then 1 else 2
  have rr : (d ≤ 22 ∧ r=1) ∨ (22<d ∧ r=2) := by unfold r; split <;> omega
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
  obtain ⟨small,mid,high⟩ := countArms tree plan ve (by have := diff_room B E;omega)
    (by have := diff_room C E;omega) root
  have empty : E=∅ := card_eq_zero.mp (by omega)
  simp only [empty,sdiff_empty] at mid
  simp only [empty,sdiff_empty] at high
  simp only [empty,sdiff_empty,card_empty,Nat.sub_zero] at cap ct small
  have fork : ∃ p ∈ U, ForkIn G.Adj (Copy D G B v) (Copy D G C w) B.card C.card U p := by
    by_cases low : d ≤ 50
    · have star := mid.resolve_left (by omega)
      apply starFork (k:=4) ih tree tour plan.mid plan.right (by omega) star <;> omega
    rcases high.resolve_left (by omega) with star|star
    · apply starFork (k:=7) ih tree tour plan.mid plan.right (by omega) star <;> omega
    obtain ⟨p,hp,Z,zs,Y,ys,zc,yc,zy,pz,py,y,hy,x,hx,cy,bx,pq,px⟩ :=
      starFork (k:=7) (U:=U) ih tree tour plan.right plan.mid (by omega) star
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨p,hp,Y,ys,Z,zs,yc,zc,zy.symm,py,pz,x,hx,y,hy,bx,cy,px,pq⟩
  obtain ⟨p,hp,copy⟩ := fork
  exact ⟨p,hp,Pivot.fixed G.Adj tour us copy⟩
#print axioms localFork

theorem singleFork [DecidableRel G.Adj] {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha2 : 2 ≤ A.card) (b : B.card=7) (c : C.card=1)
    (P : Finset V) (big : 3 ≤ P.card) (_ : P.card ≤ 6)
    (U : Finset V) (us : U ⊆ Common G.Adj univ P) (eq : U.card=15) :
    ∃ p ∈ U, Can G.Adj univ P U (Copy D G B v) (Copy D G C w) B.card C.card p := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  let r : ℕ := 1
  have rr : r=1 := rfl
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
  have empty : E=∅ := card_eq_zero.mp (by omega)
  apply Pivot.lift ih tree tour plan sub (by omega) (by omega) closed ve we big us
  simp only [empty,sdiff_empty,card_empty,Nat.sub_zero] at root ct ⊢
  apply outward tree tour root (by omega)
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  have bc := (disjoint_union_left.mp plan.ac).2
  let S := insert o (B ∪ C)
  have vs : v ∈ S := mem_insert_of_mem (mem_union_left _ plan.mid)
  have op : o ∈ parents D S := par.mpr ⟨root.root,v,vs,plan.exitB⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase v).card by rw [card_erase_of_mem plan.mid,b];decide)
  obtain ⟨yv,yb⟩ := mem_erase.mp hy
  have ys : y ∈ S := mem_insert_of_mem (mem_union_left _ yb)
  have yo : y ≠ o := fun e => off.1.2 (e ▸ yb)
  obtain ⟨x,hx,a⟩ := root.prev y ys yo
  have xo : x ≠ o := by
    intro e
    subst x
    rcases plan.arcs o y a with h|h|h|h|h|h
    · exact yo h.2
    · exact yv h.2
    · exact disjoint_left.mp bc yb (h.2.symm ▸ plan.right)
    · exact off.1.1 h.1
    · exact off.1.2 h.1
    exact off.2 h.1
  have xp : x ∈ parents D S := par.mpr ⟨hx,y,ys,a⟩
  have k : 1 < (parents D S).card := one_lt_card.mpr ⟨x,xp,o,op,xo⟩
  unfold S at k
  omega
#print axioms singleFork

end SumnerLowDegree.Sequence
