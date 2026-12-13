import MixedCenter
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Branches
open Triple Degrees Mixed FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 2200000 in
theorem pinForest {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o v : W} {A B C : Finset W} (plan : Plan D o A B C)
    (hv : v ∈ B) (only : ∀ i ∈ B, D.Adj o i → i=v)
    (b : 2 ≤ B.card) {I O : Finset V} (sep : Disjoint I O)
    (room : 2*(A.card+C.card)+2 ≤ I.card)
    (forced : ∀ z ∈ I, ∃ Y ⊆ insert z O, Copy D G B v Y z) :
    Embeds D G := by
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
  have ac := (disjoint_union_left.mp plan.ac).1
  have bc := (disjoint_union_left.mp plan.ac).2
  obtain ⟨g,gv,gm,gi,ge⟩ := byc
  have gy : B.image g ⊆ Y := image_subset_iff.mpr gm
  apply join plan (f o) (f:=f) (g:=g) (h:=f)
    ⟨fun i hi j hj => fi i (al hi) j (al hj),fun i hi j hj => fa i (al hi) j (al hj)⟩
    ⟨gi,ge⟩
    ⟨fun i hi j hj => fi i (cl hi) j (cl hj),fun i hi j hj => fa i (cl hi) j (cl hj)⟩
  · apply disjoint_left.mpr
    intro _ m h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact avoidY i (al hi) (fun e => disjoint_left.mp plan.ab hi (e.symm ▸ hv)) (gy h)
  · apply disjoint_left.mpr
    intro _ i j
    obtain ⟨s,hs,rfl⟩ := mem_image.mp i
    obtain ⟨t,ht,e⟩ := mem_image.mp j
    exact disjoint_left.mp ac hs ((fi t (cl ht) s (al hs) e) ▸ ht)
  · apply disjoint_right.mpr
    intro _ m h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact avoidY i (cl hi) (fun e => disjoint_left.mp bc hv (e ▸ hi)) (gy h)
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact off.1.1 ((fi i (al hi) o ol e) ▸ hi)
  · exact fun h => avoidY o ol (fun e => off.1.2 (e.symm ▸ hv)) (gy h)
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact off.2 ((fi i (cl hi) o ol e) ▸ hi)
  · exact fun i hi => fa i (al hi) o ol
  · intro i hi a
    rw [only i hi a,gv]
    exact fa o ol v vl ((only i hi a) ▸ a)
  exact fun i hi => fa o ol i (cl hi)
#print axioms pinForest
end SumnerLowDegree.Branches
