import TurnBound
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

/-- A request at the very first path vertex rules out long sparse spines
    in the test with the closing edge missing. -/
theorem lastLoad (u : Fin d → Fin c) (test : TurnTest true u)
    (z : Fin d) (last : (u z).val+1=c) : c ≤ 2*d+3 := by
  rcases test {z} (singleton_nonempty _) with ⟨i,hi,w⟩|⟨s,sub,g⟩
  · rw [image_singleton,mem_singleton] at hi
    rw [hi,card_singleton] at w
    omega
  rw [image_singleton] at sub
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have eq : s={u z} := Subset.antisymm sub (singleton_subset_iff.mpr
      ((mem_singleton.mp (sub hi)) ▸ hi))
    subst s
    let a : Fin c := ⟨0,by omega⟩
    let b : Fin c := ⟨(u z).val-1,by omega⟩
    have ss : lost true {u z} (u z) ⊆ {a,b} := by
      intro j hj
      rcases (mem_filter.mp hj).2 with e|⟨_,_,e⟩
      · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext (by dsimp [b];omega)))
      exact mem_insert.mpr (.inl (Fin.ext e))
    have bound : (lost true {u z} (u z)).card ≤ 2 :=
      (card_le_card ss).trans ((card_insert_le _ _).trans (by simp))
    simp only [Gain,sum_singleton,card_singleton,one_mul] at g
    omega
  rw [not_nonempty_iff_eq_empty.mp ne] at g
  simp [Gain] at g

theorem fromTest (T : Digraph (Fin k)) (e : Fin k ≃ (Fin c ⊕ Fin d))
    (u : Fin d → Fin c) (hc : 0 < c) (test : TurnTest true u)
    (arcs : ∀ x y, T.Adj x y → CombEdge u (e x) (e y)) : Turns T := by
  refine ⟨c,d,e,u,hc,test,?_,arcs⟩
  by_cases bulk : c ≤ 2*d+3
  · exact .inl bulk
  let a : Fin c := ⟨0,hc⟩
  have eq : turn a ∘ u = u := by funext z;apply Fin.ext;simp [turn,a]
  refine .inr ⟨a,?_⟩
  rw [eq]
  intro J ne
  rcases test J ne with t|⟨s,sub,b⟩
  · exact .inl t
  refine .inr ⟨s,sub,?_⟩
  have same : (∑ i ∈ s, (lost true s i).card) = ∑ i ∈ s, (lost false s i).card := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp (sub hi)
    have n : (u z).val+1 ≠ c := fun h => bulk (lastLoad u test z h)
    simp [lost,n]
  unfold Gain at b ⊢
  rwa [← same]

namespace SharedLimit
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Rotate the very same nine vertices. Only the leaf assignment is new. -/
theorem samePathSet :
    let h := p ∘ turn 5
    univ.image h = univ.image p ∧
    (∀ i j : Fin 9, i.val+1=j.val → A (h j) (h i)) ∧
    ∃ g : Fin 4 → W, Function.Injective (Sum.elim h g) ∧ ∀ z, A (g z) (h (u z)) := by
  let h := p ∘ turn 5
  let g := fun z : Fin 4 => if z.val=0 then (12 : W) else (⟨8+z.val,by omega⟩ : W)
  have hi : Function.Injective h := (show Function.Injective p from
    fun x y e => Fin.ext (congrArg (fun w : W => w.val) e)).comp (turnInj _)
  have gi : Function.Injective g := by
    intro i j e
    have t := congrArg Fin.val e
    dsimp [g] at t
    split_ifs at t <;> exact Fin.ext (by dsimp at t;omega)
  have sep (i z) : h i ≠ g z := by
    intro e
    have t := congrArg Fin.val e
    change (turn 5 i).val=(g z).val at t
    unfold g at t
    split at t <;> dsimp at t <;> omega
  refine ⟨?_,by decide, g,Thirteen.joinInj hi gi sep,?_⟩
  · exact le_antisymm (by intro i hi; obtain ⟨x,_,rfl⟩ := mem_image.mp hi; exact mem_image_of_mem p (mem_univ _))
      (by decide)
  · unfold g;decide
end SharedLimit
#print axioms lastLoad
#print axioms fromTest
#print axioms SharedLimit.samePathSet
end BurrP1.Twin.Spine
