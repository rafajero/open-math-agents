import Star
import Trace
namespace SumnerLowDegree.Pivot
open Finset Triple Degrees Run Windows

theorem fixed {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (T : Tour R) {S P U : Finset V} {p : V} {b c : ℕ}
    {B C : Finset V → V → Prop} (us : U ⊆ Common R S P)
    (copy : ForkIn R B C b c U p) : Can R S P U B C b c p := by
  obtain ⟨Y,ys,Z,zs,yc,zc,yz,py,pz,x,hx,y,hy,bx,cy,px,pp⟩ := copy
  let F := Y.erase x ∪ Z.erase y
  have sub : U ⊆ S := us.trans (filter_subset _ _)
  have fs : F ⊆ S := union_subset ((erase_subset _ _).trans (ys.trans sub))
    ((erase_subset _ _).trans (zs.trans sub))
  have sz := card_union_le (Y.erase x) (Z.erase y)
  have yx := card_erase_add_one hx
  have zy := card_erase_add_one hy
  refine ⟨F,fs,by unfold F; omega,?_⟩
  intro q hq
  let K := insert p P ∪ out R U p ∪ F
  have sy : Y ⊆ K := by
    intro z h
    by_cases e : z=x
    · subst z; exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ys hx,px⟩))
    exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨e,h⟩))
  have sz' : Z ⊆ K := by
    intro z h
    by_cases e : z=y
    · subst z; exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨zs hy,pp⟩))
    exact mem_union_right _ (mem_union_right _ (mem_erase.mpr ⟨e,h⟩))
  rcases mem_insert.mp hq with rfl|old
  · exact ⟨Y,sy,Z,sz',yc,zc,yz,py,pz,x,hx,y,hy,bx,cy,px,pp⟩
  have beat (z : V) (hz : z ∈ U) := (mem_filter.mp (us hz)).2 q old
  exact ⟨Y,sy,Z,sz',yc,zc,yz,fun h => T.1 q (beat q (ys h)),
    fun h => T.1 q (beat q (zs h)),x,hx,y,hy,bx,cy,beat x (ys hx),beat y (zs hy)⟩

theorem median {N s e a : ℕ} {H A : Finset ℕ} {d owner : ℕ → ℕ}
    {win : ℕ → ℕ → Prop} [DecidableRel win]
    (T : Trace N 1 {0} H A d owner win)
    (half : ∀ l i, l < i → i < N →
      (Ioc l i).card ≤ 2 * ((Ioc l i).filter (win l)).card)
    (cases : (6 ≤ s ∧ N=4*s-2 ∧ e=0 ∧ 3 ≤ a) ∨
      (12 ≤ s ∧ N=4*s-4 ∧ ((e=1 ∧ 3 ≤ a) ∨ (e=0 ∧ 5 ≤ a))))
    (loss : (∃ x ∈ A, d x=N) →
      H.card < 2*s+1-e ∧ (H \ A).card + a < 2*s+1-e) :
    ¬ ∃ x ∈ A, d x=N := by
  exact pass_complete T half (2*s+1-e) a (by rw [card_singleton]; omega) loss

#print axioms fixed
#print axioms median
end SumnerLowDegree.Pivot
