import PinForest
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Branches
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}


open Mixed FanResidual

set_option maxHeartbeats 4500000 in
theorem sidePlus {n k : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o : W} {A B C : Finset W} (plan : Plan D o A B C)
    (small : HasSmallPieces D A k)
    (rest : HasSmallPieces D C B.card) (ka : k ≤ A.card)
    (cap : k-2+B.card ≤ A.card+2*C.card+4)
    [DecidableRel G.Adj] (U : Finset V) (big : 2*(B ∪ C).card ≤ U.card)
    (good : ∀ p ∈ U, A.card+(k-2) ≤ (inc G.Adj univ p).card) : Embeds D G := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  have sz : (univ : Finset V).card=2*n-2 := by rw [card_univ,host]
  have ha := card_pos.mpr plan.pos
  obtain ⟨v,hv,ov⟩ := plan.hit
  have hb := card_pos.mpr (show B.Nonempty from ⟨v,hv⟩)
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  have bc := (disjoint_union_left.mp plan.ac).2
  have sum := card_union_of_disjoint bc
  have cb : (insert o (B ∪ C)).card=B.card+C.card+1 := by
    rw [card_insert_of_notMem (by simp [off.1.2,off.2]),sum]
  have m := mem_insert_self o (B ∪ C)
  obtain ⟨_,sub,_,p,hp,f,fo,_,fi,fe⟩ := fit ih tree tour m (by omega) (U:=U) (by omega)
  let I := inc G.Adj univ p
  let O := out G.Adj univ p
  have total : O.card+I.card+1=2*n-2 := (Degrees.split G.Adj tour (mem_univ p)).trans sz
  have sep : Disjoint I O := by
    apply disjoint_left.mpr
    intro x h g
    by_cases e : x=p
    · subst x; exact tour.1 p (mem_filter.mp h).2
    exact (tour.2 x p e).mp (mem_filter.mp h).2 (mem_filter.mp g).2
  have ip : p ∉ I := fun h => tour.1 p (mem_filter.mp h).2
  have op : p ∉ O := fun h => tour.1 p (mem_filter.mp h).2
  have finish (g h : W → V) (bg : MapOn D G B g) (ch : MapOn D G C h)
      (py : p ∉ B.image g) (pz : p ∉ C.image h) (yz : Disjoint (B.image g) (C.image h))
      (ps : ∀ i ∈ B, D.Adj o i → G.Adj p (g i)) (pt : ∀ i ∈ C, D.Adj o i → G.Adj p (h i))
      (room : A.card+(k-2) ≤ ((I \ B.image g) \ C.image h).card) : Embeds D G := by
    obtain ⟨r,ar,rs⟩ := pack ih tree tour (by omega) small p room
    have ri : A.image r ⊆ (I \ B.image g) \ C.image h := image_subset_iff.mpr rs
    exact join plan p ar bg ch
      (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_sdiff.mp (ri i)).1).2 j)
      (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (ri i)).2 j) yz
      (fun i => ip (mem_sdiff.mp (mem_sdiff.mp (ri i)).1).1) py pz
      (fun i hi _ => (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (rs i hi)).1).1).2) ps pt
  have dis (g : W → V) (gi : ∀ i ∈ B ∪ C, ∀ j ∈ B ∪ C, g i = g j → i=j) :
      Disjoint (B.image g) (C.image g) := by
    apply disjoint_left.mpr
    intro z i j
    obtain ⟨s,hs,rfl⟩ := mem_image.mp i
    obtain ⟨t,ht,e⟩ := mem_image.mp j
    exact disjoint_left.mp bc hs ((gi t (mem_union_right _ ht) s (mem_union_left _ hs) e) ▸ ht)
  have b : B ⊆ insert o (B ∪ C) := subset_union_left.trans (subset_insert _ _)
  have c : C ⊆ insert o (B ∪ C) := subset_union_right.trans (subset_insert _ _)
  have bg : MapOn D G B f := ⟨fun i hi j hj => fi i (b hi) j (b hj),
    fun i hi j hj => fe i (b hi) j (b hj)⟩
  have ps (i : W) (hi : i ∈ B) (e : D.Adj o i) : G.Adj p (f i) := fo ▸ fe o m i (b hi) e
  obtain ⟨yc,hx,py,_⟩ := inside b off.1.2 fo fi fe m hv
  let Y := B.image f
  have ix : f v ∉ I := fun h => disjoint_left.mp sep h (mem_filter.mpr ⟨mem_univ _,ps v hv ov⟩)
  by_contra bad
  have rem : A.card+(k-2) ≤ (I \ Y).card := by
    by_contra! low
    change Y.card=B.card at yc
    change f v ∈ Y at hx
    have av := avoid hx ix
    change I.card+1 ≤ (I \ Y).card+Y.card at av
    have high : B.card+2*C.card+1 ≤ O.card := by omega
    have left : 2*B.card ≤ O.card+3 := by omega
    have room := good p (sub hp)
    change A.card+(k-2) ≤ I.card at room
    have bo (g : W → V) (bg' : MapOn D G B g) (py' : p ∉ B.image g)
        (ps' : ∀ i ∈ B, D.Adj o i → G.Adj p (g i))
        (ok : A.card+(k-2) ≤ (I \ B.image g).card) : Embeds D G := by
      have cc : HasSmallPieces D C C.card := by
        intro J js jn
        exact ⟨J,Subset.rfl,jn,card_le_card js,fun _ _ _ h => ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim⟩
      obtain ⟨h,ch,hs⟩ := pack ih tree tour (by omega) cc p (U:=O \ B.image g)
        (by have := diff_room O (B.image g); have := card_image_le (s:=B) (f:=g); omega)
      have zs : C.image h ⊆ O \ B.image g := image_subset_iff.mpr hs
      apply finish g h bg' ch py' (fun e => op (mem_sdiff.mp (zs e)).1)
        (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (zs j)).2 i) ps'
        (fun i hi _ => (mem_filter.mp (mem_sdiff.mp (hs i hi)).1).2)
      exact ok.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨hz,fun e =>
        disjoint_left.mp sep (mem_sdiff.mp hz).1 (mem_sdiff.mp (zs e)).1⟩)
    by_cases enough : 2*B.card ≤ O.card+2
    · apply bad
      obtain ⟨_,gs,_,_,_,g,_,gm,gi,ge⟩ := fit ih tree tour hv (by omega) (U:=O) (by omega)
      have go : B.image g ⊆ O := image_subset_iff.mpr fun i hi => gs (gm i hi)
      apply bo g ⟨gi,ge⟩ (fun h => op (go h)) (fun i hi _ => (mem_filter.mp (gs (gm i hi))).2)
      exact room.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨hz,fun h => disjoint_left.mp sep hz (go h)⟩)
    have only (i : W) (hi : i ∈ B) (a : D.Adj o i) : i=v := by
      by_contra ne
      have yi : f i ∈ Y.erase (f v) := mem_erase.mpr
        ⟨fun e => ne (fi i (b hi) v (b hv) e),mem_image_of_mem f hi⟩
      have ni : f i ∉ I := fun h => disjoint_left.mp sep h (mem_filter.mpr ⟨mem_univ _,ps i hi a⟩)
      have u := avoid yi ni
      have z : I \ Y.erase (f v) = I \ Y := by
        ext t
        by_cases ht : t=f v
        · subst t; simp [ix]
        simp [ht]
      rw [z,card_erase_of_mem hx] at u
      omega
    apply bad
    apply pinForest ih pat tree tour plan hv only (by omega) sep (by omega)
    intro z hz
    obtain ⟨K,ks,_,x,hx',bx⟩ := fit ih tree tour hv (by omega)
      (U:=insert z O) (by rw [card_insert_of_notMem (disjoint_left.mp sep hz)];omega)
    rcases mem_insert.mp (ks hx') with e|xo
    · subst x; exact ⟨K,ks,bx⟩
    obtain ⟨g,gv,gm,gi,ge⟩ := bx
    have gk : B.image g ⊆ K := image_subset_iff.mpr gm
    exfalso
    apply bad
    apply bo g ⟨gi,ge⟩ (fun h => (mem_insert.mp (ks (gk h))).elim (fun e => ip (e.symm ▸ hz)) op)
      (fun i hi a => by rw [only i hi a,gv]; exact (mem_filter.mp xo).2)
    have sub' : I.erase z ⊆ I \ B.image g := by
      intro t ht
      obtain ⟨ne,m⟩ := mem_erase.mp ht
      exact mem_sdiff.mpr ⟨m,fun h => (mem_insert.mp (ks (gk h))).elim ne (disjoint_left.mp sep m)⟩
    have := card_le_card sub'
    rw [card_erase_of_mem hz] at this
    omega
  apply bad
  by_cases enough : C.card+(B.card-2) ≤ (O \ Y).card
  · obtain ⟨h,ch,hs⟩ := pack ih tree tour (by omega) rest p enough
    have zs : C.image h ⊆ O \ Y := image_subset_iff.mpr hs
    apply finish f h bg ch py (fun e => op (mem_sdiff.mp (zs e)).1)
      (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (zs j)).2 i) ps
      (fun i hi _ => (mem_filter.mp (mem_sdiff.mp (hs i hi)).1).2)
    exact rem.trans (card_le_card fun z hz => mem_sdiff.mpr ⟨hz,fun e =>
      disjoint_left.mp sep (mem_sdiff.mp hz).1 (mem_sdiff.mp (zs e)).1⟩)
  have pz : p ∉ C.image f := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact off.2 ((fi i (c hi) o m (e.trans fo.symm)) ▸ hi)
  have j : B ∪ C ⊆ insert o (B ∪ C) := subset_insert _ _
  apply finish f f bg ⟨fun i hi t ht => fi i (c hi) t (c ht),fun i hi t ht => fe i (c hi) t (c ht)⟩
    py pz (dis f (fun i hi t ht => fi i (j hi) t (j ht))) ps
    (fun i hi e => fo ▸ fe o m i (c hi) e)
  have free : (O \ Y).card + (I \ Y).card + 1 = (univ \ Y).card := by
    have q := Degrees.split G.Adj tour (mem_sdiff.mpr ⟨mem_univ p,py⟩)
    have left : O \ Y = out G.Adj (univ \ Y) p := by ext x; simp [O,out,and_comm]
    have right : I \ Y = inc G.Adj (univ \ Y) p := by ext x; simp [I,inc,and_comm]
    rw [left,right]
    exact q
  have used := card_sdiff_add_card_eq_card (subset_univ Y)
  change Y.card = B.card at yc
  have := diff_room (I \ Y) (C.image f)
  have := card_image_le (s:=C) (f:=f)
  change _ ≤ ((I \ Y) \ C.image f).card
  omega

#print axioms sidePlus
end SumnerLowDegree.Branches
