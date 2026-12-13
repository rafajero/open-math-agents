import Four
import SharpCover

open Finset
namespace SumnerLowDegree.Directed
open Run Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

theorem weightedPool (T : Tour R) (S : Finset V) (k : ℕ) (hk : k ≤ S.card) :
    ∃ P ⊆ S, P.card=k ∧
    (k+1)*(∑ x ∈ S, (16*(∑ y ∈ S, due R P x y) + ∑ y ∈ S, due R P y x)) ≤
      17*((S.card-k-1)*(S.card-k)) := by
  obtain ⟨P,ps,pc,cap⟩ := pool R T S k hk
  refine ⟨P,ps,pc,?_⟩
  have flip : (∑ x ∈ S, ∑ y ∈ S, due R P y x) = ∑ x ∈ S, ∑ y ∈ S, due R P x y := sum_comm
  simp only [fee,sum_add_distrib,flip,← two_mul] at cap
  rw [Nat.mul_assoc 2, Nat.mul_left_comm (k+1) 2] at cap
  rw [sum_add_distrib, ← mul_sum, flip, ← Nat.succ_mul, Nat.mul_left_comm (k+1) 17]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cover [DecidableRel R] (T : Tour R) (G : Finset V) :
    ∃ K ⊆ G, 16*K.card ≤ G.card+49 ∧
      ∀ y ∈ G, y ∉ K → ∃ p ∈ K, R p y := by
  by_cases small : G.card ≤ 14
  · obtain ⟨C,sub,sz,L,_,e,h⟩ := Frontier.innerSharp R T G 3
    have le : L = ∅ := by
      rcases e with e|e
      · exact e
      rw [← card_eq_zero]
      change 8*(L.card+1) ≤ G.card+1 at e
      omega
    exact ⟨C,sub,by omega,fun y hy => h y hy (by simp [le])⟩
  obtain ⟨C,sub,sz,L,ls,e,h⟩ := Frontier.innerSharp R T G 4
  refine ⟨C ∪ L,union_subset sub ls,?_,?_⟩
  · have := card_union_le C L
    rcases e with e|e
    · subst L; simp; omega
    change 16*(L.card+1) ≤ G.card+1 at e
    omega
  intro y hy no
  obtain ⟨p,hp,q⟩ := h y hy (fun m => no (mem_union_right _ m)) (fun m => no (mem_union_left _ m))
  exact ⟨p,mem_union_left _ hp,q⟩

def Test (m b c k : ℕ) :=
  2*b-2+k ≤ m ∧ b+(2*c-2)+k+3 ≤ m ∧
  17*((m-k-1)*(m-k)) < (k+1)*((m-k-(2*b-2)+1)*(16*(m-k-b-(2*c-2))-33))

set_option maxHeartbeats 1500000 in
theorem directedSource (T : Tour R) {S U : Finset V} (us : U ⊆ S) {b c k : ℕ}
    {B C : Finset V → V → Prop} (sb : SupplyAt S b B) (sc : SupplyAt S c C)
    (test : Test U.card b c k) : ∃ p ∈ U, ForkIn R B C b c U p := by
  classical
  obtain ⟨room,more,avg⟩ := test
  obtain ⟨P,pu,pc,cap⟩ := weightedPool R T U k (by omega)
  let f (x : V) := ∑ y ∈ U, due R P x y
  let g (x : V) := ∑ y ∈ U, due R P y x
  let cost (x : V) := 16*f x + g x
  let h := 16*(U.card-k-b-(2*c-2))-34
  let E := U.filter fun x => h < cost x
  have cheap : E.card ≤ U.card-k-(2*b-2) := by
    apply heavy cost h
    rw [show h+1 = 16*(U.card-k-b-(2*c-2))-33 by unfold h; omega]
    exact Nat.lt_of_mul_lt_mul_left (cap.trans_lt avg)
  have free := diff_room (U \ P) E
  rw [card_sdiff_of_subset pu] at free
  obtain ⟨Y,ys,yc,x,hx,bx⟩ := sb ((U \ P) \ E) (sdiff_subset.trans (sdiff_subset.trans us)) (by omega)
  obtain ⟨a,ne⟩ := mem_sdiff.mp (ys hx)
  obtain ⟨xu,xp⟩ := mem_sdiff.mp a
  have lo : 16*f x + g x ≤ h := le_of_not_gt fun q => ne (mem_filter.mpr ⟨xu,q⟩)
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
  have space : 2*c-2 ≤ (W \ (F ∪ K)).card := by
    have := card_union_le F K
    unfold h at lo
    omega
  obtain ⟨Z,zs,zc,y,hy,cy⟩ := sc (W \ (F ∪ K)) (sdiff_subset.trans (wu.trans us)) space
  have zw := zs.trans (show W \ (F ∪ K) ⊆ W from sdiff_subset)
  have ys' : Y ⊆ U \ P := ys.trans sdiff_subset
  have yz : Disjoint Y Z := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (zw j)).2 i
  have xy : x ≠ y := fun e => disjoint_left.mp yz hx (e.symm ▸ hy)
  have yu := wu (zw hy)
  have yp := (mem_sdiff.mp (mem_sdiff.mp (zw hy)).1).2
  have yfree := (mem_sdiff.mp (zs hy)).2
  have common : ∃ p ∈ P ∪ K, R p x ∧ R p y := by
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
    obtain ⟨p,hp,q⟩ := hit y (mem_filter.mpr ⟨zw hy,pos⟩) (fun a => yfree (mem_union_right _ a))
    have e := (mem_filter.mp (kg hp)).2
    simp only [due,if_neg xp,mark] at e
    split at e
    · rename_i l
      exact ⟨p,mem_union_right _ hp,l.2.1,q⟩
    omega
  obtain ⟨p,hp,u,v⟩ := common
  refine ⟨p,union_subset pu (kw.trans wu) hp,Y,ys'.trans sdiff_subset,Z,zw.trans wu,yc,zc,yz,?_,?_,x,hx,y,hy,bx,cy,u,v⟩
  · intro i
    rcases mem_union.mp hp with j|j
    · exact (mem_sdiff.mp (ys' i)).2 j
    exact (mem_sdiff.mp (kw j)).2 i
  intro i
  rcases mem_union.mp hp with j|j
  · exact (mem_sdiff.mp (mem_sdiff.mp (zw i)).1).2 j
  exact (mem_sdiff.mp (zs i)).2 (mem_union_right _ j)

#print axioms weightedPool
#print axioms cover
#print axioms directedSource
end SumnerLowDegree.Directed
