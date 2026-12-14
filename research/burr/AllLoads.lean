import StagePath
import TurnBound
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

def AllLoads (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Fin c ⊕ Fin d), ∃ u : Fin d → Fin c,
    0 < c ∧ ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

set_option maxHeartbeats 900000 in
theorem allLoads (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : AllLoads T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨c,d,e,u,hc,arcs⟩ := shape
  have sz : k = c+d := by simpa using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega];exact chi
  obtain ⟨p,pi,edge,slots⟩ := stocked E.Adj ori hc (by omega) ch
  let L := fun z => inc E.Adj univ (p (u z)) \ univ.image p
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have m : J.card ≤ d := by simpa using card_le_univ J
      have q : d ≤ (L z).card := by unfold L;have := slots (u z);omega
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

theorem allLoadsDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : AllLoads (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := allLoads (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem coversTurns (T : Digraph (Fin k)) (h : Turns T) : AllLoads T := by
  obtain ⟨c,d,e,u,hc,_,_,arcs⟩ := h
  exact ⟨c,d,e,u,hc,arcs⟩

theorem coversFour (T : Digraph (Fin k)) (h : Four T) : AllLoads T := by
  obtain ⟨d,e,u,arcs⟩ := h
  exact ⟨4,d,e,u,by decide,arcs⟩

theorem coversFive (T : Digraph (Fin k)) (h : Five T) : AllLoads T := by
  obtain ⟨d,e,u,arcs⟩ := h
  exact ⟨5,d,e,u,by decide,arcs⟩

omit [Fintype V] in
theorem coversLocal (D : Digraph V) (T : Digraph (Fin k)) (h : LocalComb D T) :
    AllLoads T := by
  obtain ⟨c,d,e,u,hc,_,arcs⟩ := h
  exact ⟨c,d,e,u,hc,arcs⟩

theorem reduceAllLoads (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduceTurns
  intro k hk W inst D chi T tree mixed far f g _ _ _ _ _ _ _ _
  by_cases x : AllLoads T
  · exact allLoads D hk chi T x
  by_cases y : AllLoads (rev T)
  · exact allLoadsDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g x y
#print axioms allLoads
#print axioms allLoadsDual
#print axioms coversTurns
#print axioms coversFour
#print axioms coversFive
#print axioms coversLocal
#print axioms reduceAllLoads
end BurrP1.Twin.Spine
