import Contract
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex.
   Extension to the deleted side when at hz ⊢most one contact is absent. -/
namespace E628.Return
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X Y S : Finset V}

theorem putBack (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (aw : A ⊆ W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (dis : Disjoint A B) (high : 7 ≤ rk G (W \ A))
    (yw : Y ⊆ W) (few : ((W \ (A ∪ B)) \ Y).card ≤ 1) (low : rk G Y ≤ 5) :
    rk G (A ∪ Y) ≤ 5 := by
  let I := (W \ (A ∪ B)) \ Y
  have st : Stable G I := by
    intro x hx y hy e
    exact e.ne (card_le_one.mp few x hx y hy)
  have b := StableCut.lowAdd G ns sdiff_subset high st
  have h3 : 3 ≤ rk G (W \ Y) := by
    have cover : W ⊆ (W \ Y) ∪ Y := by
      intro x hx
      simp only [mem_union,mem_sdiff]
      tauto
    have u := (rmono G cover).trans (runion G _ _)
    omega
  have cl : G.IsClique (↑((W \ Y) \ (A ∪ B)) : Set V) := by
    have inc : (W \ Y) \ (A ∪ B) ⊆ I := by
      intro z hz
      simp only [I,mem_sdiff] at hz ⊢
      tauto
    intro x hx y hy n
    exact False.elim (n (card_le_one.mp few x (inc hx) y (inc hy)))
  rcases Cut.cliqueSide G (by decide : 2 ≤ 3) h3 dis anti cl with h|h
  · have inc : (W \ Y) \ B ⊆ W \ ((W \ A) \ I) := by
      intro z hz
      simp only [I,mem_sdiff,mem_union] at hz ⊢
      tauto
    have n := h.trans ((rmono G inc).trans b)
    omega
  · have inc : A ∪ Y ⊆ W \ ((W \ Y) \ A) := by
      intro z hz
      rcases mem_union.mp hz with za|zy
      · exact mem_sdiff.mpr ⟨aw za,fun m => (mem_sdiff.mp m).2 za⟩
      · exact mem_sdiff.mpr ⟨yw zy,fun m => (mem_sdiff.mp (mem_sdiff.mp m).1).2 zy⟩
    exact (rmono G inc).trans (Nat.le_of_lt_succ
      (lowOutside G ns (sdiff_subset.trans sdiff_subset) h))

#print axioms putBack
end E628.Return
