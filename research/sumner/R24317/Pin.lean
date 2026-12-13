import Universal
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Pin
open Triple Degrees Mixed Run Pivot Sequence
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 2200000 in
theorem pin {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (b : 2 ≤ B.card) {I O : Finset V} (sep : Disjoint I O)
    (room : 2*(A.card+C.card)+2 ≤ I.card)
    (forced : ∀ z ∈ I, ∃ Y ⊆ insert z O, Copy D G B v Y z) :
    Ready D G u v w A B C := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  let L := insert o (insert v (A ∪ C))
  have lc : L.card ≤ A.card+C.card+2 := by
    have := card_union_le A C
    have := card_insert_le v (A ∪ C)
    have := card_insert_le o (insert v (A ∪ C))
    unfold L; omega
  have ol : o ∈ L := mem_insert_self _ _
  have vl : v ∈ L := mem_insert_of_mem (mem_insert_self _ _)
  have al : A ⊆ L := subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))
  have cl : C ⊆ L := subset_union_right.trans ((subset_insert _ _).trans (subset_insert _ _))
  obtain ⟨_,su,_,q,_,f,fo,fm,fi,fa⟩ := fit ih tree tour ol (by omega) (U:=I) (by omega)
  have inI (i : W) (hi : i ∈ L) := su (fm i hi)
  obtain ⟨Y,ys,byc⟩ := forced (f v) (inI v vl)
  have avoidY (i : W) (hi : i ∈ L) (ne : i ≠ v) : f i ∉ Y := by
    intro hy
    rcases mem_insert.mp (ys hy) with e|e
    · exact ne (fi i hi v vl e)
    exact disjoint_left.mp sep (inI i hi) e
  obtain ⟨_,_,qx,ax⟩ := inside al off.1.1 fo fi fa ol plan.left
  obtain ⟨_,_,qz,cz⟩ := inside cl off.2 fo fi fa ol plan.right
  have ac := (disjoint_union_left.mp plan.ac).1
  have bc := (disjoint_union_left.mp plan.ac).2
  subst q
  refine ⟨A.image f,Y,C.image f,?_,?_,?_,f u,f v,f w,f o,ax,byc,cz,qx,
    avoidY o ol (fun e => off.1.2 (e.symm ▸ plan.mid)),qz,fa u (al plan.left) o ol plan.enter,
    fa o ol v vl plan.exitB,fa o ol w (cl plan.right) plan.exitC⟩
  · apply disjoint_left.mpr
    intro _ m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact avoidY i (al hi) (fun e => disjoint_left.mp plan.ab hi (e.symm ▸ plan.mid))
  · apply disjoint_left.mpr
    intro _ i j
    obtain ⟨s,hs,rfl⟩ := mem_image.mp i
    obtain ⟨t,ht,e⟩ := mem_image.mp j
    exact disjoint_left.mp ac hs ((fi t (cl ht) s (al hs) e) ▸ ht)
  apply disjoint_right.mpr
  intro _ m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact avoidY i (cl hi) (fun e => disjoint_left.mp bc plan.mid (e ▸ hi))

set_option maxHeartbeats 2000000 in
theorem threshold [DecidableRel G.Adj] {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (bal : 2*C.card+3 ≤ B.card) (p : V)
    (critical : (out G.Adj univ p).card + 3 = 2*B.card) :
    Ready D G u v w A B C := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  let I := inc G.Adj univ p
  let O := out G.Adj univ p
  change O.card + 3 = 2*B.card at critical
  have tot : O.card+I.card+1=2*n-2 := (Degrees.split G.Adj tour (mem_univ p)).trans
    (by rw [card_univ,host])
  have sep : Disjoint I O := by
    apply disjoint_left.mpr
    intro x h g
    by_cases e : x=p
    · subst x; exact tour.1 p (mem_filter.mp h).2
    exact (tour.2 x p e).mp (mem_filter.mp h).2 (mem_filter.mp g).2
  have op : p ∉ O := fun h => tour.1 p (mem_filter.mp h).2
  have ip : p ∉ I := fun h => tour.1 p (mem_filter.mp h).2
  have pos := card_pos.mpr (show C.Nonempty from ⟨w,plan.right⟩)
  by_contra bad
  apply bad
  apply pin ih pat tree tour plan (by omega) sep (by omega)
  intro z hz
  have zo := disjoint_left.mp sep hz
  obtain ⟨Y,ys,yc,x,hx,bx⟩ := fit ih tree tour plan.mid (by omega)
    (U:=insert z O) (by rw [card_insert_of_notMem zo];omega)
  rcases mem_insert.mp (ys hx) with e|xo
  · subst x; exact ⟨Y,ys,bx⟩
  exfalso
  apply bad
  obtain ⟨X,xs,_,r,hr,ax⟩ := fit ih tree tour plan.left (by omega)
    (U:=I.erase z) (by rw [card_erase_of_mem hz];omega)
  obtain ⟨Z,zs,_,s,hs,cz⟩ := fit ih tree tour plan.right (by omega)
    (U:=O \ Y) (by have := diff_room O Y;omega)
  have xi : X ⊆ I := xs.trans (erase_subset _ _)
  have so : Z ⊆ O := zs.trans sdiff_subset
  refine ⟨X,Y,Z,?_,sep.mono xi so,
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (zs b)).2 a,r,x,s,p,ax,bx,cz,
    fun h => ip (xi h),?_,fun h => op (so h),(mem_filter.mp (xi hr)).2,
    (mem_filter.mp xo).2,(mem_filter.mp (so hs)).2⟩
  · apply disjoint_left.mpr
    intro _ h g
    exact (mem_insert.mp (ys g)).elim (mem_erase.mp (xs h)).1 (disjoint_left.mp sep (xi h))
  intro h
  exact (mem_insert.mp (ys h)).elim (fun e => ip (e.symm ▸ hz)) op
#print axioms pin
#print axioms threshold
end SumnerLowDegree.Pin
