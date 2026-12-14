import FivePath
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
def Five (T : Digraph (Fin k)) :=
  ∃ d : ℕ, ∃ e : Fin k ≃ (Fin 5 ⊕ Fin d), ∃ u : Fin d → Fin 5,
    ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

set_option maxHeartbeats 900000 in
theorem five (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Five T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨d,e,u,arcs⟩ := shape
  have sz : k = 5+d := by simpa using Fintype.card_congr e
  by_cases zero : ∃ z, (u z).val=0
  · apply comb D hk chi T
    refine ⟨5,d,e,u,by decide,?_,arcs⟩
    obtain ⟨w,hw⟩ := zero
    intro z
    have := card_le_univ (univ.filter fun v => (u z).val ≤ (u v).val)
    rw [Fintype.card_fin] at this
    by_cases h : (u z).val=0
    · omega
    have sub : (univ.filter fun v => (u z).val ≤ (u v).val) ⊆ univ.erase w := by
      intro v hv
      have := (mem_filter.mp hv).2
      apply mem_erase.mpr
      exact ⟨fun eq => by subst v;omega,mem_univ _⟩
    have := card_le_card sub
    rw [card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin] at this
    have := w.isLt
    omega
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega];exact chi
  obtain ⟨p,pi,edge,free⟩ := readyFive E.Adj ori (d:=d) (by
    rw [show d+3=k-2 by omega];exact ch)
  let L := fun z => inc E.Adj univ (p (u z)) \ univ.image p
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have m : J.card ≤ d := by simpa using card_le_univ J
      have q : d ≤ (L z).card := free (u z) (Nat.pos_of_ne_zero (fun a => zero ⟨z,a⟩))
      exact (m.trans q).trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have sep (i z) : p i ≠ g z := fun v => (mem_sdiff.mp (gl z)).2
    (mem_image.mpr ⟨i,mem_univ _,v⟩)
  let f := Sum.elim p g
  have copy : ∀ x y, CombEdge u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|w) h <;> simp only [CombEdge] at h
    · exact edge j i h
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj pi gi sep).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem fiveDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Five (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := five (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem reduceFive (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ Comb T → ¬ Comb (rev T) →
      ¬ Four T → ¬ Four (rev T) → ¬ Five T → ¬ Five (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduce
  intro k hk W inst D chi T tree mixed far f g a b i j
  by_cases x : Five T
  · exact five D hk chi T x
  by_cases y : Five (rev T)
  · exact fiveDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b i j x y
#print axioms five
#print axioms fiveDual
#print axioms reduceFive
end BurrP1.Twin.Spine
