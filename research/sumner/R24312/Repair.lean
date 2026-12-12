import Glue
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Mixed
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 2200000 in
theorem embeds {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (budget : Budget A.card B.card C.card) : Embeds D G := by
  classical
  apply glue plan
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  have sz : (univ : Finset V).card=2*n-2 := by rw [card_univ,host]
  have ha := card_pos.mpr (show A.Nonempty from ⟨u,plan.left⟩)
  have hb := card_pos.mpr (show B.Nonempty from ⟨v,plan.mid⟩)
  have hc := card_pos.mpr (show C.Nonempty from ⟨w,plan.right⟩)
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  obtain ⟨cap,alt⟩ := budget
  let I (p : V) := inc G.Adj univ p
  let O (p : V) := out G.Adj univ p
  have total (p : V) : (O p).card+(I p).card+1=2*n-2 :=
    (Degrees.split G.Adj tour (mem_univ p)).trans sz
  have sep (p : V) : Disjoint (I p) (O p) := by
    apply disjoint_left.mpr
    intro x h g
    by_cases e : x=p
    · subst x; exact tour.1 p (mem_filter.mp h).2
    exact (tour.2 x p e).mp (mem_filter.mp h).2 (mem_filter.mp g).2
  have ip (p : V) : p ∉ I p := fun h => tour.1 p (mem_filter.mp h).2
  have op (p : V) : p ∉ O p := fun h => tour.1 p (mem_filter.mp h).2
  have forward (p r : V) (X : Finset V) (ax : Copy D G A u X r)
      (px : p ∉ X) (rp : G.Adj r p) (room : width B.card C.card ≤ (O p \ X).card) :
      Ready D G u v w A B C := by
    unfold width at room
    obtain ⟨Y,ys,yc,x,hx,bx⟩ := fit ih tree tour plan.mid (by omega)
      (U:=O p \ X) (le_trans (le_max_left _ _) room)
    obtain ⟨Z,zs,_,y,hy,cy⟩ := fit ih tree tour plan.right (by omega)
      (U:=(O p \ X) \ Y) (by
        change need C.card ≤ _
        have := diff_room (O p \ X) Y
        omega)
    have yo := ys.trans (show O p \ X ⊆ O p from sdiff_subset)
    have zo := zs.trans (show (O p \ X) \ Y ⊆ O p from sdiff_subset.trans sdiff_subset)
    exact ⟨X,Y,Z,disjoint_left.mpr fun _ i j => (mem_sdiff.mp (ys j)).2 i,
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_sdiff.mp (zs j)).1).2 i,
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (zs j)).2 i,r,x,y,p,ax,bx,cy,px,
      fun h => op p (yo h),fun h => op p (zo h),rp,(mem_filter.mp (yo hx)).2,(mem_filter.mp (zo hy)).2⟩
  have back (p x y : V) (Y Z : Finset V) (bx : Copy D G B v Y x) (cy : Copy D G C w Z y)
      (py : p ∉ Y) (pz : p ∉ Z) (yz : Disjoint Y Z) (px : G.Adj p x) (pq : G.Adj p y)
      (room : need A.card ≤ ((I p \ Y) \ Z).card) : Ready D G u v w A B C := by
    obtain ⟨X,xs,_,r,hr,ar⟩ := fit ih tree tour plan.left (by omega) room
    have xi := xs.trans (show (I p \ Y) \ Z ⊆ I p from sdiff_subset.trans sdiff_subset)
    exact ⟨X,Y,Z,disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_sdiff.mp (xs i)).1).2 j,
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (xs i)).2 j,yz,r,x,y,p,ar,bx,cy,
      fun h => ip p (xi h),py,pz,(mem_filter.mp (xi hr)).2,px,pq⟩
  by_cases direct : ∃ p, need A.card ≤ (I p).card ∧ width B.card C.card ≤ (O p).card
  · obtain ⟨p,h,g⟩ := direct
    obtain ⟨X,xs,_,r,m,ar⟩ := fit ih tree tour plan.left (by omega) h
    apply forward p r X ar (fun k => ip p (xs k)) (mem_filter.mp (xs m)).2
    exact g.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨hz,fun k => disjoint_left.mp (sep p) (xs k) hz⟩)
  let H := univ.filter fun p => (I p).card < need A.card
  by_cases big : 2*A.card ≤ H.card
  · have ca : (insert o A).card=A.card+1 := card_insert_of_notMem off.1.1
    have m := mem_insert_self o A
    obtain ⟨_,sub,_,p,hp,f,fo,_,fi,fe⟩ := fit ih tree tour m (by omega) (U:=H) (by omega)
    have a : A ⊆ insert o A := subset_insert _ _
    obtain ⟨xc,hr,px,ar⟩ := inside a off.1.1 fo fi fe m plan.left
    have rp := fe u (a plan.left) o m plan.enter
    rw [fo] at rp
    apply forward p (f u) (A.image f) ar px rp
    have low := (mem_filter.mp (sub hp)).2
    have miss : f u ∉ O p := fun h => disjoint_left.mp (sep p)
      (mem_filter.mpr ⟨mem_univ _,rp⟩) h
    have := avoid hr miss
    have := total p
    omega
  have bc := (disjoint_union_left.mp plan.ac).2
  have cb : (insert o (B ∪ C)).card=B.card+C.card+1 := by
    rw [card_insert_of_notMem (by simp [off.1.2,off.2]),card_union_of_disjoint bc]
  have large := card_sdiff_add_card_eq_card (subset_univ H)
  have m := mem_insert_self o (B ∪ C)
  obtain ⟨_,sub,_,p,hp,f,fo,_,fi,fe⟩ := fit ih tree tour m (by omega) (U:=univ \ H) (by omega)
  have low : (O p).card < width B.card C.card := by
    by_contra! g
    exact direct ⟨p,le_of_not_gt fun z => (mem_sdiff.mp (sub hp)).2 (mem_filter.mpr ⟨mem_univ _,z⟩),g⟩
  have b : B ⊆ insert o (B ∪ C) := subset_union_left.trans (subset_insert _ _)
  have c : C ⊆ insert o (B ∪ C) := subset_union_right.trans (subset_insert _ _)
  obtain ⟨yc,hx,py,bx⟩ := inside b off.1.2 fo fi fe m plan.mid
  have px := fe o m v (b plan.mid) plan.exitB
  rw [fo] at px
  let Y := B.image f
  have ix : f v ∉ I p := fun h => disjoint_left.mp (sep p) h (mem_filter.mpr ⟨mem_univ _,px⟩)
  have tot := total p
  have rem : need A.card ≤ (I p \ Y).card := by
    have := avoid hx ix
    unfold Y
    omega
  by_cases enough : need C.card ≤ (O p \ Y).card
  · obtain ⟨Z,zs,_,y,hy,cy⟩ := fit ih tree tour plan.right (by omega) enough
    have zo := zs.trans (show O p \ Y ⊆ O p from sdiff_subset)
    apply back p (f v) y Y Z bx cy py (fun k => op p (zo k))
      (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (zs j)).2 i) px (mem_filter.mp (zo hy)).2
    exact rem.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨hz,fun k =>
      disjoint_left.mp (sep p) (mem_sdiff.mp hz).1 (zo k)⟩)
  obtain ⟨zc,hy,pz,cy⟩ := inside c off.2 fo fi fe m plan.right
  have pq := fe o m w (c plan.right) plan.exitC
  rw [fo] at pq
  have yz : Disjoint Y (C.image f) := by
    apply disjoint_left.mpr
    intro z i j
    obtain ⟨s,hs,rfl⟩ := mem_image.mp i
    obtain ⟨t,ht,e⟩ := mem_image.mp j
    exact disjoint_left.mp bc hs ((fi t (c ht) s (b hs) e) ▸ ht)
  apply back p (f v) (f w) Y (C.image f) bx cy py pz yz px pq
  have iy : f w ∉ I p \ Y := fun h => disjoint_left.mp (sep p) (mem_sdiff.mp h).1
    (mem_filter.mpr ⟨mem_univ _,pq⟩)
  have := avoid hy iy
  have free : (O p \ Y).card + (I p \ Y).card + 1 = (univ \ Y).card := by
    have q := Degrees.split G.Adj tour (mem_sdiff.mpr ⟨mem_univ p,py⟩)
    have left : O p \ Y = out G.Adj (univ \ Y) p := by
      ext x; simp [O,out,and_comm]
    have right : I p \ Y = inc G.Adj (univ \ Y) p := by
      ext x; simp [I,inc,and_comm]
    rw [left,right]
    exact q
  have used := card_sdiff_add_card_eq_card (subset_univ Y)
  change Y.card = B.card at yc
  omega

#print axioms embeds
end SumnerLowDegree.Mixed
