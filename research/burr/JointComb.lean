import TailTest
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

def JointComb (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Fin c ⊕ Fin d), ∃ u : Fin d → Fin c,
    0 < c ∧ JointTest u ∧ ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

set_option maxHeartbeats 900000 in
theorem joint (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : JointComb T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨c,d,e,u,hc,sp,arcs⟩ := shape
  have sz : k = c+d := by simpa using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega];exact chi
  obtain ⟨p,pi,rank,path⟩ := backwards E.Adj hc (by omega) ch
  have edge : ∀ i j, i.val+1=j.val → E.Adj (p j) (p i) := path
  let L := fun z => inc E.Adj univ (p (u z)) \ univ.image p
  have sizes (i : Fin c) : 2*(c+d) ≤ 2*(inc E.Adj univ (p i)).card+i.val+3 := by
    have h := (rank i).2
    change 2*(k-2)+1 ≤ 2*(inc E.Adj univ (p i)).card+i.val at h
    omega
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card :=
    jointly E.Adj ori u sp p pi edge sizes J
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

theorem jointDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : JointComb (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := joint (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

theorem occupiedBound {c d : ℕ} (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (e : Fin k ≃ (Fin c ⊕ Fin d)) (u : Fin d → Fin c)
    (hc : 0 < c) (many : 2*c ≤ 3*(univ.image u).card)
    (arcs : ∀ x y, T.Adj x y → CombEdge u (e x) (e y)) : ContainsSubdigraph D T :=
  joint D hk chi T ⟨c,d,e,u,hc,twoThirds u many,arcs⟩

theorem subsumes (T : Digraph (Fin k)) (old : Comb T) : JointComb T := by
  obtain ⟨c,d,e,u,hc,sp,arcs⟩ := old
  exact ⟨c,d,e,u,hc,(tails u).mp (fun z => .inl (by
    have := sp z;omega)),arcs⟩

theorem reduceJoint (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ JointComb T → ¬ JointComb (rev T) →
      ¬ Four T → ¬ Four (rev T) → ¬ Five T → ¬ Five (rev T) →
      ¬ LocalComb D T → ¬ LocalComb (rev D) (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply reduceSpectrum
  intro k hk W inst D chi T tree mixed far f g a b i j l m v w
  by_cases x : JointComb T
  · exact joint D hk chi T x
  by_cases y : JointComb (rev T)
  · exact jointDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g x y i j l m v w
#print axioms joint
#print axioms jointDual
#print axioms occupiedBound
#print axioms subsumes
#print axioms reduceJoint
end BurrP1.Twin.Spine
