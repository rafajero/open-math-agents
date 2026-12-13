import Seven
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

omit [Fintype V] [DecidableEq V] in
theorem subCommon (R : V → V → Prop) [DecidableRel R] (S P : Finset V) :
    Common R S P ⊆ S := filter_subset _ _


set_option maxHeartbeats 11000000 in
theorem chain [DecidableRel G.Adj] {n d m : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha2 : 2 ≤ A.card) (a0 : A.card ≤ d) (dc : B.card+C.card=d) (hc2 : 2 ≤ C.card ∨ (B.card=7 ∧ C.card=1))
    (ord : C.card ≤ B.card) (ratio : B.card ≤ 2*C.card+5)
    (sizes : (d=8 ∧ m=15) ∨ (10 ≤ d ∧ d ≤ 22 ∧ m=2*d-2) ∨ (23 ≤ d ∧ d ≤ 50 ∧ m=2*d-3) ∨ (51 ≤ d ∧ d ≤ 83 ∧ m=2*d-4))
    (late : ∀ P : Finset V, 3 ≤ P.card → P.card ≤ 6 →
      ∀ U ⊆ Common G.Adj univ P, U.card=m → ∃ p ∈ U,
        Can G.Adj univ P U (Copy D G B v) (Copy D G C w) B.card C.card p) : Embeds D G := by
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
  have wcost : width B.card C.card = max (2*B.card-2) (B.card+2*C.card-2) := by
    unfold width need
    omega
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

  let S : Finset V := univ
  let AA := Copy D G A u
  let BB := Copy D G B v
  let CC := Copy D G C w
  let t := width B.card C.card
  have sa : SupplyAt S A.card AA := fun _ _ h => fit ih tree tour plan.left (by omega) (by omega)
  have all (U : Finset V) (_us : U ⊆ S) (sz : U.card=2*d) :
      ∃ p ∈ U, ForkIn G.Adj BB CC B.card C.card U p := by
    have bc := (disjoint_union_left.mp plan.ac).2
    have cb : (insert o (B ∪ C)).card=B.card+C.card+1 := by
      rw [card_insert_of_notMem (by simp [off.1.2,off.2]),card_union_of_disjoint bc]
    have mo := mem_insert_self o (B ∪ C)
    obtain ⟨_,sub,_,p,hp,f,fo,fm,fi,fe⟩ := fit ih tree tour mo (by omega) (U:=U) (by omega)
    have b : B ⊆ insert o (B ∪ C) := subset_union_left.trans (subset_insert _ _)
    have c : C ⊆ insert o (B ∪ C) := subset_union_right.trans (subset_insert _ _)
    obtain ⟨yc,hx,py,bx⟩ := inside b off.1.2 fo fi fe mo plan.mid
    obtain ⟨zc,hy,pz,cy⟩ := inside c off.2 fo fi fe mo plan.right
    have px := fe o mo v (b plan.mid) plan.exitB
    have pq := fe o mo w (c plan.right) plan.exitC
    rw [fo] at px pq
    refine ⟨p,sub hp,B.image f,?_,C.image f,?_,yc,zc,?_,py,pz,f v,hx,f w,hy,bx,cy,px,pq⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact sub (fm j (b hj))
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact sub (fm j (c hj))
    apply disjoint_left.mpr
    intro z i j
    obtain ⟨s,hs,rfl⟩ := mem_image.mp i
    obtain ⟨t,ht,e⟩ := mem_image.mp j
    exact disjoint_left.mp bc hs ((fi t (c ht) s (b hs) e) ▸ ht)
  have low (p : V) (_ : p ∈ S) (F : ForkIn G.Adj BB CC B.card C.card S p)
      (few : (O p).card < t) : Done G.Adj AA BB CC := by
    obtain ⟨Y,_,Z,_,yc,zc,yz,py,pz,x,hx,y,hy,bx,cy,px,pq⟩ := F
    have ix : x ∉ I p := fun h => disjoint_left.mp (sep p) h (mem_filter.mpr ⟨mem_univ _,px⟩)
    have tot := total p
    have rem : need A.card ≤ (I p \ Y).card := by
      have := avoid hx ix
      unfold t at few
      unfold need
      omega
    by_cases enough : need C.card ≤ (O p \ Y).card
    · obtain ⟨Z',zs,_,y',hy',cy'⟩ := fit ih tree tour plan.right (by omega) enough
      have zo := zs.trans (show O p \ Y ⊆ O p from sdiff_subset)
      apply back p x y' Y Z' bx cy' py (fun h => op p (zo h))
        (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (zs j)).2 i) px (mem_filter.mp (zo hy')).2
      exact rem.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨hz,fun h =>
        disjoint_left.mp (sep p) (mem_sdiff.mp hz).1 (zo h)⟩)
    apply back p x y Y Z bx cy py pz yz px pq
    have iy : y ∉ I p \ Y := fun h => disjoint_left.mp (sep p) (mem_sdiff.mp h).1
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
    unfold need at enough ⊢
    omega
  have early (P : Finset V) (ps : P ⊆ S) (few : P.card ≤ 2) (big : 2*d ≤ (Common G.Adj S P).card)
      (no : ¬Ready D G u v w A B C) :=
    step7 G.Adj tour (a:=A.card) (t:=t) (m:=2*d) (by unfold S; omega) ha2 sa
      (fun U us eq => by
        obtain ⟨p,hp,g⟩ := all U (us.trans (subCommon G.Adj S P)) eq
        exact ⟨p,hp,Pivot.fixed G.Adj tour us g⟩)
      (fun X _ r ax p _ => forward p r X ax) low
      (by unfold t; omega) (by unfold t; omega) no ps (Or.inl (by omega)) big
  have run (P : Finset V) (ps : P ⊆ S) (start : 3 ≤ P.card)
      (few : P.card ≤ 3 ∨ (P.card ≤ 4 ∧ 15 ≤ d) ∨ (P.card ≤ 6 ∧ 32 ≤ d)) (big : m ≤ (Common G.Adj S P).card)
      (no : ¬Ready D G u v w A B C) :=
    step7 G.Adj tour (a:=A.card) (t:=t) (by unfold S; omega) ha2 sa (late P start (by omega))
      (fun X _ r ax p _ => forward p r X ax) low
      (by unfold t; omega) (by unfold t; omega) no ps (by omega) big
  by_contra no
  have start : Common G.Adj S ∅ = S := by ext; simp [Common]
  have card : S.card=2*n-2 := sz
  obtain ⟨P,ps,pc,h1,i1⟩ := early ∅ (empty_subset S) (by simp) (by rw [start]; omega) no
  rw [start] at i1
  rw [card_empty] at pc
  obtain ⟨Q,qs,qc,h2,i2⟩ := early P ps (by omega) (by omega) no
  obtain ⟨J,js,jc,h3,i3⟩ := early Q qs (by omega) (by omega) no
  obtain ⟨K,ks,kc,h4,i4⟩ := run J js (by omega) (by omega) (by omega) no
  obtain ⟨L,ls,lc,h5,i5⟩ := run K ks (by omega) (by omega) (by omega) no
  obtain ⟨M,ms,mc,h6,i6⟩ := run L ls (by omega) (by omega) (by omega) no
  obtain ⟨N,_,nc,h7,i7⟩ := run M ms (by omega) (by omega) (by omega) no
  omega
#print axioms subCommon
#print axioms chain
end SumnerLowDegree.Sequence
