import Second
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.StarFour
open Finset E628.Block E628.Eight E628.Wide E628.Merge
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W X Y S : Finset V} {b : V}

theorem four (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (bw : b ∈ W) (high : 7 ≤ rk G (W \ {b}))
    (sy : nb G W b ⊆ Y) (yx : Y ⊆ W \ {b}) (low : rk G Y ≤ 5) :
    ∃ f : V → Fin 5, TihanySeparator.Proper G Y f ∧ ((nb G W b).image f).card ≤ 4 := by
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
  exact ⟨f,TihanySeparator.restrict G hf subset_union_right,by omega⟩

def Safe (X S : Finset V) : Prop :=
  ∀ Q ⊆ X \ S, G.IsClique (Q : Set V) → (∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) → Q.card ≤ 3

theorem dilemma (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (bw : b ∈ W) (st : Stable G (nb G W b)) :
    ¬ Safe G (W \ {b}) (nb G W b) ∨ ¬ Ready G (W \ {b}) (nb G W b) 5 := by
  by_cases safe : Safe G (W \ {b}) (nb G W b)
  · have full := Point.pointFull G (b:=b) rank
    have m2 := Point.twoReady G (Wide.byPoint G ns bw full)
    have low := smallerCritical G rank ns cap mn b bw
    rw [← sdiff_singleton_eq_erase] at low
    have sx : nb G W b ⊆ W \ {b} := by
      intro x hx
      obtain ⟨xw,e⟩ := (nbMem G).mp hx
      exact mem_sdiff.mpr ⟨xw,fun h => e.ne.symm (mem_singleton.mp h)⟩
    have d := minDegree G (D:=W) (b:=8)
      ⟨rank,fun x h => (smallerCritical G rank ns cap mn x h).trans_eq rank⟩ bw
    exact Or.inr (Contract.eliminate G ns cap mn sdiff_subset sx (by omega) (by omega) st full safe m2)
  · exact Or.inl safe
#print axioms four
#print axioms dilemma
end E628.StarFour
