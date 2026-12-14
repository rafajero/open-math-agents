import Broom
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
def Four (T : Digraph (Fin k)) :=
  ∃ d : ℕ, ∃ e : Fin k ≃ (Fin 4 ⊕ Fin d), ∃ u : Fin d → Fin 4,
    ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

set_option maxHeartbeats 900000 in
theorem four (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Four T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨d,e,u,arcs⟩ := shape
  have sz : k = 4+d := by simpa using Fintype.card_congr e
  by_cases zero : ∃ z, (u z).val=0
  · apply comb D hk chi T
    refine ⟨4,d,e,u,by decide,?_,arcs⟩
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
  obtain ⟨p,pi,edge,free⟩ := ready E.Adj ori (d:=d) (by
    rw [show d+2=k-2 by omega];exact ch)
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

theorem fourDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Four (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := four (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem threeLeaves (D : Digraph V)
    (chi : ((12 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ p : Fin 4 → V, ∃ g : Fin 3 → V, Function.Injective (Sum.elim p g) ∧
      (∀ i j, i.val+1=j.val → D.Adj (p j) (p i)) ∧ ∀ z, D.Adj (g z) (p 3) := by
  classical
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  rw [← eq] at chi
  obtain ⟨p,pi,edge,free⟩ := ready E.Adj ori (d:=3) chi
  let L := fun _ : Fin 3 => inc E.Adj univ (p 3) \ univ.image p
  have hall (J : Finset (Fin 3)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have m : J.card ≤ 3 := by simpa using card_le_univ J
      have q : 3 ≤ (L z).card := free 3 (by decide)
      exact (m.trans q).trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have sep (i z) : p i ≠ g z := fun v => (mem_sdiff.mp (gl z)).2
    (mem_image.mpr ⟨i,mem_univ _,v⟩)
  exact ⟨p,g,Thirteen.joinInj pi gi sep,fun i j h => sub _ _ (edge i j h),
    fun z => sub _ _ (mem_filter.mp (mem_sdiff.mp (gl z)).1).2⟩

theorem reduce (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ Comb T → ¬ Comb (rev T) →
      ¬ Four T → ¬ Four (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply viaResidual
  intro k hk W inst D chi T tree mixed far f g a b
  by_cases x : Four T
  · exact four D hk chi T x
  by_cases y : Four (rev T)
  · exact fourDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b x y
#print axioms four
#print axioms fourDual
#print axioms threeLeaves
#print axioms reduce
end BurrP1.Twin.Spine
