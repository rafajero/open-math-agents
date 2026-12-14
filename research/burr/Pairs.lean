import Spectrum
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k c d : ℕ}

/-- At most one of 3 and 4, at most one of 5 and 6, and so on,
    at each vertex separately. Only pairs up to the spine size matter. -/
def Paired (D : Digraph V) (c : ℕ) :=
  ∀ v : V, ∀ t : ℕ, 2*t+4 ≤ c → CycleAt D v (2*t+3) → ¬ CycleAt D v (2*t+4)

omit [Fintype V] in
theorem pairBound (D : Digraph V) (good : Paired D c) (i : Fin c) (v : V) :
    (lengths D v i.val).card ≤ i.val/2 := by
  let f := fun n : ℕ => (n-3)/2
  have lim (n) (h : n ∈ lengths D v i.val) : 3 ≤ n ∧ n ≤ i.val+1 := by
    obtain ⟨u,r,p,_,_,a,b,_,s,_,e⟩ := mem_filter.mp h
    have := mem_range.mp u
    omega
  have sub : (lengths D v i.val).image f ⊆ range (i.val/2) := by
    intro y h
    obtain ⟨n,u,rfl⟩ := mem_image.mp h
    have := lim n u
    apply mem_range.mpr
    unfold f
    omega
  have cross (x y) (a : x ∈ lengths D v i.val) (b : y ∈ lengths D v i.val)
      (e : f x=f y) (lt : x<y) : False := by
    have := lim x a
    have := lim y b
    unfold f at e
    have s : CycleAt D v (2*((x-3)/2)+3) := by
      rw [show 2*((x-3)/2)+3=x by omega];exact (mem_filter.mp a).2
    have t : CycleAt D v (2*((x-3)/2)+4) := by
      rw [show 2*((x-3)/2)+4=y by omega];exact (mem_filter.mp b).2
    exact good v _ (by omega) s t
  have inj : Set.InjOn f (lengths D v i.val) := by
    intro x a y b e
    exact le_antisymm (le_of_not_gt (cross y x b a e.symm)) (le_of_not_gt (cross x y a b e))
  have := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at this

theorem pairedComb (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (e : Fin k ≃ (Fin c ⊕ Fin d)) (u : Fin d → Fin c)
    (hc : 0 < c) (good : Paired D c)
    (arcs : ∀ x y, T.Adj x y → CombEdge u (e x) (e y)) : ContainsSubdigraph D T := by
  apply spectrum D hk chi T
  refine ⟨c,d,e,u,hc,?_,arcs⟩
  intro z v
  have h := card_le_univ (univ.filter fun w => (u z).val ≤ (u w).val)
  rw [Fintype.card_fin] at h
  have := pairBound D good (u z) v
  omega

theorem reduceSpectrum (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ Comb T → ¬ Comb (rev T) →
      ¬ Four T → ¬ Four (rev T) → ¬ Five T → ¬ Five (rev T) →
      ¬ LocalComb D T → ¬ LocalComb (rev D) (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduceFive
  intro k hk W inst D chi T tree mixed far f g a b i j l m
  by_cases x : LocalComb D T
  · exact spectrum D hk chi T x
  by_cases y : LocalComb (rev D) (rev T)
  · exact spectrumDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b i j l m x y
#print axioms pairBound
#print axioms pairedComb
#print axioms reduceSpectrum
end BurrP1.Twin.Spine
