import Price

open Finset
namespace SumnerLowDegree.Recycle
open Run Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

theorem cover [DecidableRel R] (T : Tour R) (G : Finset V) :
    ∃ K ⊆ G, 8*K.card ≤ G.card+17 ∧
      ∀ y ∈ G, y ∉ K → ∃ p ∈ K, R p y := by
  by_cases small : G.card ≤ 6
  · obtain ⟨C,sub,sz,L,_,e,h⟩ := Frontier.innerSharp R T G 2
    have le : L = ∅ := by
      rcases e with e|e
      · exact e
      rw [← card_eq_zero]
      change 4*(L.card+1) ≤ G.card+1 at e
      omega
    exact ⟨C,sub,by omega,fun y hy => h y hy (by simp [le])⟩
  obtain ⟨C,sub,sz,L,ls,e,h⟩ := Frontier.innerSharp R T G 3
  refine ⟨C ∪ L,union_subset sub ls,?_,?_⟩
  · have := card_union_le C L
    rcases e with e|e
    · subst L; simp; omega
    change 8*(L.card+1) ≤ G.card+1 at e
    omega
  intro y hy no
  obtain ⟨p,hp,q⟩ := h y hy (fun m => no (mem_union_right _ m)) (fun m => no (mem_union_left _ m))
  exact ⟨p,mem_union_left _ hp,q⟩

set_option maxHeartbeats 1500000 in
theorem reclaim (T : Tour R) {S U : Finset V} (us : U ⊆ S) {b c k l : ℕ}
    {B C : Finset V → V → Prop} (sb : SupplyAt S b B) (sc : SupplyAt S c C)
    (test : Test U.card b c k l) : ∃ p ∈ U, ForkIn R B C b c U p := by
  classical
  have more := test.2.1
  obtain ⟨P,pu,pc,cap⟩ := Recycle.choose R T test
  let f (x : V) := ∑ y ∈ U, due R P x y
  let g (x : V) := ∑ y ∈ U, due R P y x
  obtain ⟨Y,ys,yc,x,hx,bx⟩ := sb _ ((filter_subset _ _).trans (sdiff_subset.trans us)) cap
  obtain ⟨a,ne⟩ := mem_filter.mp (ys hx)
  obtain ⟨xu,xp⟩ := mem_sdiff.mp a
  let D := back R P x
  have dp : D ⊆ P := filter_subset _ _
  have lo : 8*f x + g x < 8*(U.card-k-b-(2*c-2))-9+8*D.card := ne
  let F := U.filter fun y => 0 < due R P x y
  let G := ((U \ P) \ Y).filter fun y => 0 < due R P y x
  have fc : F.card ≤ f x := heavy (due R P x) 0 _ (by simp only [zero_add,mul_one]; exact Nat.lt_succ_of_le (le_refl _))
  have gc : G.card ≤ g x := by
    apply le_trans (card_le_card (filter_subset_filter _ (show (U \ P) \ Y ⊆ U from sdiff_subset.trans sdiff_subset)))
    exact heavy (fun y => due R P y x) 0 _ (by simp only [zero_add,mul_one]; exact Nat.lt_succ_of_le (le_refl _))
  obtain ⟨K,kg,kc,hit⟩ := cover R T G
  let W := (U \ P) \ Y
  have wu : W ⊆ U := sdiff_subset.trans sdiff_subset
  have kw : K ⊆ W := kg.trans (filter_subset _ _)
  have zroom := diff_room W (F ∪ K)
  have wh : (U \ P).card ≤ W.card + Y.card := diff_room _ _
  rw [card_sdiff_of_subset pu] at wh
  let A := W \ (F ∪ K)
  have ap (z : V) (hz : z ∈ A) : z ∉ P :=
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hz).1).1).2
  have ad : Disjoint A D := disjoint_left.mpr fun z i j => ap z i (dp j)
  have space : 2*c-2 ≤ (A ∪ D).card := by
    rw [card_union_of_disjoint ad]
    have := card_union_le F K
    unfold A
    omega
  have au : A ∪ D ⊆ U := union_subset (sdiff_subset.trans wu) (dp.trans pu)
  obtain ⟨Z,zs,zc,y,hy,cy⟩ := sc (A ∪ D) (au.trans us) space
  have ys' : Y ⊆ U \ P := ys.trans (filter_subset _ _)
  have yz : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro z i j
    rcases mem_union.mp (zs j) with hz|hz
    · exact (mem_sdiff.mp (mem_sdiff.mp hz).1).2 i
    exact (mem_sdiff.mp (ys' i)).2 (dp hz)
  have xy : x ≠ y := fun e => disjoint_left.mp yz hx (e.symm ▸ hy)
  have yu := au (zs hy)
  have common : ∃ p ∈ P ∪ K, R p x ∧ R p y := by
    rcases mem_union.mp (zs hy) with ha|hd
    · have yp := ap y ha
      have yfree := (mem_sdiff.mp ha).2
      by_cases ok : ∃ p ∈ P, R p x ∧ R p y
      · obtain ⟨p,hp,q⟩ := ok
        exact ⟨p,mem_union_left _ hp,q⟩
      by_cases r : R x y
      · have positive : 0 < due R P x y := by
          have z : lone R P x y y := ⟨xp,r,r,by rintro ⟨p,hp,i,j,_⟩; exact ok ⟨p,hp,i,j⟩⟩
          simp [due,yp,mark,z]
        exact (yfree (mem_union_left _ (mem_filter.mpr ⟨yu,positive⟩))).elim
      have r' := (T.2 y x xy.symm).mpr r
      have pos : 0 < due R P y x := by
        have z : lone R P y x x := ⟨yp,r',r',by rintro ⟨p,hp,i,j,_⟩; exact ok ⟨p,hp,j,i⟩⟩
        simp [due,xp,mark,z]
      obtain ⟨p,hp,q⟩ := hit y (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,pos⟩) (fun a => yfree (mem_union_right _ a))
      have e := (mem_filter.mp (kg hp)).2
      simp only [due,if_neg xp,mark] at e
      split at e
      · rename_i l
        exact ⟨p,mem_union_right _ hp,l.2.1,q⟩
      omega
    obtain ⟨p,hp,h⟩ := (mem_filter.mp hd).2.2
    exact ⟨p,mem_union_left _ hp,h⟩
  obtain ⟨p,hp,u,v⟩ := common
  refine ⟨p,union_subset pu (kw.trans wu) hp,Y,ys'.trans sdiff_subset,Z,zs.trans au,yc,zc,yz,?_,?_,x,hx,y,hy,bx,cy,u,v⟩
  · intro i
    rcases mem_union.mp hp with j|j
    · exact (mem_sdiff.mp (ys' i)).2 j
    exact (mem_sdiff.mp (kw j)).2 i
  intro i
  rcases mem_union.mp (zs i) with h|h
  · rcases mem_union.mp hp with j|j
    · exact ap p h j
    exact (mem_sdiff.mp h).2 (mem_union_right _ j)
  exact (T.2 x p (fun e => xp (e.symm ▸ dp h))).mp (mem_filter.mp h).2.1 u

#print axioms cover
#print axioms reclaim
end SumnerLowDegree.Recycle
