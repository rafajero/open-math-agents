import ThreeLeafPin
import Cut
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Pendant
open Degrees HallCut

theorem restore_two {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}
    (plan : LeafPlan D L) (two : L.card = 2) (sink : ∀ l, plan.sink l = true)
    (f : ThreeLeafPin.Copy D L G) (inj : Function.Injective f)
    (T : Tour G.Adj) (v : V) (inside : ∀ i, G.Adj (f i) v)
    (common : ∀ x, G.Adj x v → ∃ z, G.Adj v z ∧ G.Adj x z) : Embeds D G := by
  classical
  have c : (univ : Finset ↥L).card = 2 := by simpa using two
  obtain ⟨a,_,b,_,ne⟩ := one_lt_card.mp (show 1 < (univ : Finset ↥L).card by omega)
  have pair : ({a,b} : Finset ↥L) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [ne,two])
  obtain ⟨z,vz,bz⟩ := common _ (inside (plan.parent b))
  have nz : v ≠ z := by rintro rfl; exact T.1 v vz
  let g : ↥L → V := fun l => if l = a then v else z
  have cases2 (l : ↥L) : l = a ∨ l = b := by
    have h := mem_univ l
    rw [← pair] at h
    simpa using h
  apply extends_core_matching plan f inj g
  · intro l k
    rcases cases2 l with rfl|rfl <;> rcases cases2 k with rfl|rfl <;> simp [g,ne.symm,nz,nz.symm]
  · have free (w : V) (h : ¬ G.Adj w v) : w ∈ (coreImage (fun i => f i))ᶜ := by
      apply mem_compl.mpr
      intro used
      obtain ⟨i,_,rfl⟩ := mem_image.mp used
      exact h (inside i)
    intro l
    simp only [slots,label,sink,if_true]
    rcases cases2 l with rfl|rfl
    · simp only [g,if_true]
      exact mem_filter.mpr ⟨free v (T.1 v),inside _⟩
    · simp only [g,if_neg ne.symm]
      exact mem_filter.mpr ⟨free z ((T.2 _ _ nz).mp vz),bz⟩

theorem pivot_budget (b m plus minus kp km mixed : ℕ)
    (cut : plus+minus+mixed=b+1) (hp : 3 ≤ plus) (hm : 1 ≤ minus)
    (tips : kp+km ≤ mixed+3) (many : 3 ≤ kp)
    (small : 2*b ≤ m+9) (order : 5 ≤ b) (rest : 1 ≤ m) :
    ((plus-2)+(kp-2)-1)+(minus+km-1) ≤ b-2 ∧
    2*(2*(b-2)-4) ≤ m+2*(b-2)-3 ∧
    2*(m+b-3)-2 ≤ 2*(m+b)-7 := by omega
#print axioms restore_two
#print axioms pivot_budget
end SumnerLowDegree.Pendant
