import SinkCut
import Center8
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches Degrees Triple
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem budget {a b c n u i l z r : ℕ}
    (size : a+b+c=n-1) (high : b+c+(c-2) ≤ u) (low : u+2<2*b)
    (gap : 2*b ≤ u+5+2*r) (tot : u+i+1=2*n-2) (lc : l=a+c+1)
    (bound : r ≤ l) (zc : z=2*b-2-u) :
    l+z ≤ n ∧ max 1 (2*(l-r+z)-4) ≤ i ∧ l+r+z ≤ i+2 ∧
    b<n ∧ max 1 (2*b-2) ≤ u+z ∧ a<n ∧ max 1 (2*a-2) ≤ i-z ∧ c<n := by
  have e : i=2*a+2*c+1+z := by omega
  have y : z ≤ 3+2*r := by omega
  refine ⟨by omega,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  clear gap size high low tot zc
  omega
#print axioms budget

set_option maxHeartbeats 2500000 in
theorem wide [DecidableRel G.Adj] {n r : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o v : W} {A B C : Finset W} (plan : Plan D o A B C)
    (hv : v ∈ B) (only : ∀ i ∈ B, D.Adj o i → i=v) (cut : Cut D o (insert o (A ∪ C)) r)
    (p : V) (high : B.card+C.card+(C.card-2) ≤ (out G.Adj univ p).card)
    (low : (out G.Adj univ p).card+2 < 2*B.card)
    (gap : 2*B.card ≤ (out G.Adj univ p).card+5+2*r) : Embeds D G := by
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
  change B.card+C.card+(C.card-2) ≤ O.card at high
  change O.card+2 < 2*B.card at low
  change 2*B.card ≤ O.card+5+2*r at gap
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
  change Cut D o L r at cut
  have bound : r ≤ L.card := by
    obtain ⟨_,_,_,_,R,rl,rc,_⟩ := cut.data
    rw [← rc];exact card_le_card rl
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
  obtain ⟨lt,room,room2,bn,br,an,ar,cn⟩ := budget size high low gap tot lc bound zc
  obtain ⟨f,⟨fi,fa⟩,fm,K,ki,kc,ko,avoid⟩ := splitSink ih tree tour ol cut dz
    lt (p:=p) (I:=I) (fun _ h => (mem_filter.mp h).2) room room2
  clear room room2 bound gap
  have ok : Disjoint O K := sep.symm.mono_right ki
  obtain ⟨Y,ys,yc,x,hx,g,gv,gm,gi,ge⟩ := fit ih tree tour hv bn (U:=O ∪ K)
    (by rw [card_union_of_disjoint ok,kc];exact br)
  have gy : B.image g ⊆ Y := image_subset_iff.mpr gm
  have bg : MapOn D G B g := ⟨gi,ge⟩
  rcases mem_union.mp (ys hx) with xo|xk
  · obtain ⟨_,xs,_,_,_,r,_,rm,ri,ra⟩ := fit ih tree tour plan.pos.choose_spec an
      (U:=I \ K) (by rw [card_sdiff_of_subset ki,kc];exact ar)
    have cc : FanResidual.HasSmallPieces D C C.card := by
      intro J js jn
      exact ⟨J,Subset.rfl,jn,card_le_card js,fun _ _ _ h => ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim⟩
    obtain ⟨t,ct,tm⟩ := Branches.pack ih tree tour cn cc p
      (U:=O \ Y) (by have := diff_room O Y;omega)
    have xr : A.image r ⊆ I \ K := image_subset_iff.mpr fun i hi => xs (rm i hi)
    have zt : C.image t ⊆ O \ Y := image_subset_iff.mpr tm
    apply join plan p (f:=r) (g:=g) (h:=t) ⟨ri,ra⟩ bg ct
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
    exact fun i hi _ => (mem_filter.mp (mem_sdiff.mp (tm i hi)).1).2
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
#print axioms wide
end SumnerLowDegree.Leaves
