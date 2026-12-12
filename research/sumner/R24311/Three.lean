import Select
open Finset
namespace SumnerLowDegree.Triple
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

theorem three (T : Degrees.Tour R) (S : Finset V) {a b c : ℕ}
    (big : 18*4373 ≤ S.card) (small : 4*a ≤ S.card+2) (large : S.card ≤ 6*a)
    (mass : S.card = 2*(a+b+c))
    {A B C : Finset V → V → Prop}
    (sa : Supply S a A) (sb : Supply S b B) (sc : Supply S c C) :
    ∃ X Y Z : Finset V, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      ∃ r x y p : V, A X r ∧ B Y x ∧ C Z y ∧ p ∉ X ∧ p ∉ Y ∧ p ∉ Z ∧
        R p r ∧ R p x ∧ R p y := by
  classical
  obtain ⟨P,ps,pc,U,us,uc,good⟩ := first R T S a big small
  obtain ⟨X,xu,xc,r,rx,ar⟩ := sa U (us.trans sdiff_subset) uc
  have r0 := mem_sdiff.mp (us (xu rx))
  let deg (x : V) := ∑ y ∈ S, cost R P r x y
  let H := S.filter fun x => S.card/36 < deg x
  have hc : H.card ≤ S.card/18 := heavy deg _ _ (good r (xu rx))
  let W := S \ (P ∪ X ∪ H)
  have room : 2*b+2*c+2*(S.card/36) ≤ W.card := by
    have i : S.card ≤ W.card + (P ∪ X ∪ H).card := diff_room _ _
    have j := (card_union_le (P ∪ X) H).trans (Nat.add_le_add_right (card_union_le P X) H.card)
    omega
  have ws : W ⊆ S := sdiff_subset
  have free (x : V) (hx : x ∈ W) : x ∉ P ∧ x ∉ X ∧ r ≠ x ∧ deg x ≤ S.card/36 := by
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    simp only [mem_union,not_or] at j
    exact ⟨j.1.1,j.1.2,fun e => j.1.2 (e ▸ rx),
      le_of_not_gt fun k => j.2 (mem_filter.mpr ⟨i,k⟩)⟩
  let bad := fun x y => x ≠ y ∧ fail R P r x y
  have sym : ∀ x y, bad x y → bad y x := by
    rintro x y ⟨d,s,k⟩
    refine ⟨Ne.symm d,s.symm,?_⟩
    rintro ⟨z,mem,i,j,l⟩
    exact k ⟨z,mem,i,l,j⟩
  have thin (x : V) (hx : x ∈ W) :
      ∃ E : Finset V, E.card ≤ S.card/36 ∧ ∀ y ∈ W, bad x y → y ∈ E := by
    let E := W.filter (fun y => bad x y)
    refine ⟨E,?_,fun y hy k => mem_filter.mpr ⟨hy,k⟩⟩
    have t : ∑ _y ∈ E, 1 ≤ ∑ y ∈ E, cost R P r x y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      exact priced R T r0.2 (free _ hx).1 (free _ m).1 (free _ hx).2.2.1 (free _ m).2.2.1 e.1 e.2
    rw [sum_const,smul_eq_mul,mul_one] at t
    have i : ∑ y ∈ E, cost R P r x y ≤ deg x := sum_le_sum_of_subset ((filter_subset _ _).trans ws)
    exact t.trans (i.trans (free _ hx).2.2.2)
  have sb' : Supply W b B := fun _ h => sb _ (h.trans ws)
  have sc' : Supply W c C := fun _ h => sc _ (h.trans ws)
  obtain ⟨Y,yw,Z,zw,yz,x,m,y,n,bx,cy,col,none⟩ := pair sb' sc' (R r) bad sym thin room
  have xy : x ≠ y := fun e => disjoint_left.mp yz m (e.symm ▸ n)
  have found : ∃ p ∈ P, R p r ∧ R p x ∧ R p y := by
    by_contra h
    exact none ⟨xy,col,h⟩
  obtain ⟨p,hp,h⟩ := found
  exact ⟨X,Y,Z,disjoint_left.mpr fun _ i j => (free _ (yw j)).2.1 i,
    disjoint_left.mpr fun _ i j => (free _ (zw j)).2.1 i,yz,r,x,y,p,ar,bx,cy,
    fun i => (mem_sdiff.mp (us (xu i))).2 hp,fun i => (free _ (yw i)).1 hp,
    fun i => (free _ (zw i)).1 hp,h⟩

#print axioms three
end SumnerLowDegree.Triple
