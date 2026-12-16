import Return
import Palette
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Point
open Finset E628.Block E628.Eight E628.Wide E628.Merge
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W X S : Finset V} {b : V}

omit [Fintype V] in
theorem twoReady (flex : Flex G X S) : Ready G X S 2 := by
  intro Y sy yx low
  obtain ⟨f,hf,hc⟩ := flex Y yx low (by rw [sdiff_eq_empty_iff_subset.mpr sy]; simp)
  exact ⟨f,hf,0,fun x hx => hc x (mem_inter.mpr ⟨hx,sy hx⟩)⟩

theorem pointReady (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (bw : b ∈ W) (high : 7 ≤ rk G (W \ {b}))
    (flex : Flex G (W \ {b}) (nb G W b)) (small : (nb G W b).card ≤ 10) :
    Ready G (W \ {b}) (nb G W b) 5 := by
  intro Y sy yx low
  let B := (W \ {b}) \ nb G W b
  have dis : Disjoint ({b} : Finset V) B :=
    disjoint_left.mpr fun _ a d => (mem_sdiff.mp (mem_sdiff.mp d).1).2 a
  have anti : ∀ u ∈ ({b} : Finset V), ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv e
    rw [mem_singleton.mp hu] at e
    exact (mem_sdiff.mp hv).2 ((nbMem G).mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1,e⟩)
  have few : ((W \ ({b} ∪ B)) \ Y).card ≤ 1 := by
    have inc : W \ ({b} ∪ B) ⊆ Y := by
      intro x hx
      apply sy
      simp only [B,mem_sdiff,mem_union] at hx
      tauto
    rw [sdiff_eq_empty_iff_subset.mpr inc]
    simp
  have r := Return.putBack G rank ns (singleton_subset_iff.mpr bw) anti dis high
    (yx.trans sdiff_subset) few low
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 5) univ (S:={b} ∪ Y)
    (by rw [card_univ,Fintype.card_fin]; exact r)
  have absent : (nb G W b).image f ⊆ univ.erase (f b) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨(hf b (by simp) x (mem_union_right _ (sy hx))
      ((nbMem G).mp hx).2).symm,mem_univ _⟩
  have bound := card_le_card absent
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  exact Palette.uniformize G flex sy yx (Or.inr ⟨small,bound⟩)
    (TihanySeparator.restrict G hf subset_union_right)

theorem pointFull (rank : rk G W = 8)
    (f : V → Fin 7) (hf : TihanySeparator.Proper G (W \ {b}) f) :
    ((nb G W b).image f).card = 7 := by
  have up := card_le_univ ((nb G W b).image f)
  rw [Fintype.card_fin] at up
  by_contra bad
  have anti : ∀ u ∈ ({b} : Finset V), ∀ v ∈ W \ nb G W b, ¬ G.Adj u v := by
    intro u hu v hv e
    rw [mem_singleton.mp hu] at e
    exact (mem_sdiff.mp hv).2 ((nbMem G).mpr ⟨(mem_sdiff.mp hv).1,e⟩)
  have sub : W \ ({b} ∪ (W \ nb G W b)) ⊆ nb G W b := by
    intro x hx
    simp only [mem_sdiff,mem_union] at hx
    tauto
  have small := card_le_card (image_subset_image (f:=f) sub)
  have one : rk G {b} ≤ 1 := stableLow G (by
    intro x hx y hy e
    exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
  have low : rk G W ≤ 7 := TihanySeparator.fresh_boundary G (by decide) hf anti
    (by change rk G {b} + _ ≤ 7; omega)
  omega
#print axioms twoReady
#print axioms pointReady
#print axioms pointFull
end E628.Point
