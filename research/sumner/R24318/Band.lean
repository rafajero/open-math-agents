import Sink
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches Degrees Triple
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 4300000 in
theorem band [DecidableRel G.Adj] {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o v : W} {A B C : Finset W} (plan : Plan D o A B C)
    (hv : v ∈ B) (only : ∀ i ∈ B, D.Adj o i → i=v) (cn : C.Nonempty)
    (p : V) (high : B.card+max 1 (2*C.card-2) ≤ (out G.Adj univ p).card)
    (low : (out G.Adj univ p).card+2 < 2*B.card)
    (gap : 2*B.card ≤ (out G.Adj univ p).card+5) : Embeds D G := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  have ac := (disjoint_union_left.mp plan.ac).1
  have bc := (disjoint_union_left.mp plan.ac).2
  let I := inc G.Adj univ p
  let O := out G.Adj univ p
  change B.card+max 1 (2*C.card-2) ≤ O.card at high
  change O.card+2 < 2*B.card at low
  change 2*B.card ≤ O.card+5 at gap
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
  let L := insert o (A ∪ C)
  have lc : L.card=A.card+C.card+1 := by
    rw [show L=insert o (A ∪ C) from rfl,card_insert_of_notMem (by simp [off.1.1,off.2]),
      card_union_of_disjoint ac]
  have ol : o ∈ L := mem_insert_self _ _
  have al : A ⊆ L := subset_union_left.trans (subset_insert _ _)
  have cl : C ⊆ L := subset_union_right.trans (subset_insert _ _)
  obtain ⟨s,cs,sink⟩ := (Sequence.boundary tree cn).2
  have ne : s ≠ o := fun e => off.2 (e ▸ cs)
  have st (j : W) (hj : j ∈ L) (h : D.Adj s j) : False := by
    rcases plan.arcs s j h with a|a|a|a|a|a
    · exact disjoint_left.mp ac a.1 cs
    · exact ne a.1
    · exact ne a.1
    · exact disjoint_left.mp ac a.1 cs
    · exact disjoint_left.mp bc a.1 cs
    exact sink j a.2 h
  let k := 2*B.card-2-O.card
  obtain ⟨Z,zb,zc⟩ := exists_subset_card_eq (s:=B) (show k ≤ B.card by unfold k;omega)
  have dz : Disjoint L Z := by
    apply disjoint_left.mpr
    intro i hi zi
    rcases mem_insert.mp hi with e|h
    · exact off.1.2 (e ▸ zb zi)
    exact (mem_union.mp h).elim (fun a => disjoint_left.mp plan.ab a (zb zi))
      (fun c => disjoint_left.mp bc (zb zi) c)
  unfold k at zc
  obtain ⟨f,⟨fi,fa⟩,fm,K,ki,kc,ko,avoid⟩ := relocate ih tree tour ol (cl cs) ne st dz
    (by omega) (p:=p) (I:=I) (fun _ h => (mem_filter.mp h).2) (by omega)
  have ok : Disjoint O K := sep.symm.mono_right ki
  obtain ⟨Y,ys,yc,x,hx,g,gv,gm,gi,ge⟩ := fit ih tree tour hv (by omega) (U:=O ∪ K)
    (by rw [card_union_of_disjoint ok]; omega)
  have gy : B.image g ⊆ Y := image_subset_iff.mpr gm
  have bg : MapOn D G B g := ⟨gi,ge⟩
  rcases mem_union.mp (ys hx) with xo|xk
  · obtain ⟨_,xs,_,_,_,r,_,rm,ri,ra⟩ := fit ih tree tour plan.pos.choose_spec (by omega)
      (U:=I \ K) (by rw [card_sdiff_of_subset ki];omega)
    obtain ⟨_,zs,_,_,_,t,_,tm,ti,ta⟩ := fit ih tree tour cs (by omega)
      (U:=O \ Y) (by have := diff_room O Y;omega)
    have xr : A.image r ⊆ I \ K := image_subset_iff.mpr fun i hi => xs (rm i hi)
    have zt : C.image t ⊆ O \ Y := image_subset_iff.mpr fun i hi => zs (tm i hi)
    apply join plan p (f:=r) (g:=g) (h:=t) ⟨ri,ra⟩ bg ⟨ti,ta⟩
    · exact disjoint_left.mpr fun _ a b => (mem_union.mp (ys (gy b))).elim
        (disjoint_left.mp sep (mem_sdiff.mp (xr a)).1) (mem_sdiff.mp (xr a)).2
    · exact sep.mono (xr.trans sdiff_subset) (zt.trans sdiff_subset)
    · exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (zt b)).2 (gy a)
    · exact fun h => ip (mem_sdiff.mp (xr h)).1
    · exact fun h => (mem_union.mp (ys (gy h))).elim op (fun l => ip (ki l))
    · exact fun h => op (mem_sdiff.mp (zt h)).1
    · exact fun i hi _ => (mem_filter.mp (mem_sdiff.mp (xs (rm i hi))).1).2
    · intro i hi a
      rw [only i hi a,gv]
      exact (mem_filter.mp xo).2
    exact fun i hi _ => (mem_filter.mp (mem_sdiff.mp (zs (tm i hi))).1).2
  have notY (i : W) (hi : i ∈ L) (h : f i ∈ B.image g) : False := by
    rcases mem_union.mp (ys (gy h)) with z|z
    · exact (mem_insert.mp (fm i hi)).elim (fun e => op (e ▸ z)) (fun a => disjoint_left.mp sep a z)
    exact avoid i hi z
  apply join plan (f o) (f:=f) (g:=g) (h:=f)
    ⟨fun i hi j hj => fi i (al hi) j (al hj),fun i hi j hj => fa i (al hi) j (al hj)⟩
    bg ⟨fun i hi j hj => fi i (cl hi) j (cl hj),fun i hi j hj => fa i (cl hi) j (cl hj)⟩
  · apply disjoint_left.mpr
    intro _ m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact notY i (al hi)
  · apply disjoint_left.mpr
    intro _ a b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    obtain ⟨j,hj,e⟩ := mem_image.mp b
    exact disjoint_left.mp ac hi ((fi j (cl hj) i (al hi) e) ▸ hj)
  · apply disjoint_right.mpr
    intro _ m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact notY i (cl hi)
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact off.1.1 ((fi i (al hi) o ol e) ▸ hi)
  · exact notY o ol
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact off.2 ((fi i (cl hi) o ol e) ▸ hi)
  · exact fun i hi => fa i (al hi) o ol
  · intro i hi a
    rw [only i hi a,gv]
    exact ko x xk
  exact fun i hi => fa o ol i (cl hi)
#print axioms band
end SumnerLowDegree.Leaves
