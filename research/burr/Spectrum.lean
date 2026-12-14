import Five

namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k c d : ℕ}

/-- A segment of an injective path, closed by one arc. The length counts that arc. -/
def CycleAt (D : Digraph V) (v : V) (n : ℕ) : Prop :=
  ∃ r : ℕ, ∃ p : Fin r → V, Function.Injective p ∧
    (∀ i j, i.val+1=j.val → D.Adj (p j) (p i)) ∧
    ∃ i j, v=p i ∧ j.val+1 < i.val ∧ D.Adj (p j) (p i) ∧ n=i.val-j.val+1

noncomputable def lengths (D : Digraph V) (v : V) (i : ℕ) :=
  (range (i+2)).filter (CycleAt D v)

set_option maxHeartbeats 900000 in
theorem countBack (D E : Digraph V) [DecidableRel E.Adj]
    (ori : ∀ x y, E.Adj x y → ¬ E.Adj y x)
    (sub : ∀ x y, E.Adj x y → D.Adj x y)
    (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j, i.val+1=j.val → E.Adj (p j) (p i)) (i : Fin c) :
    (inc E.Adj univ (p i)).card + i.val + 1 ≤
      (inc E.Adj univ (p i) \ univ.image p).card + c + (lengths D (p i) i.val).card := by
  let I := inc E.Adj univ (p i)
  let J := univ.filter (fun j : Fin c => j.val>i.val)
  let K := univ.filter (fun j : Fin c => j.val < i.val ∧ E.Adj (p j) (p i))
  have up : J.card + i.val + 1 ≤ c := by
    let g := fun j : Fin c => j.val-(i.val+1)
    have gj : Set.InjOn g J := by
      intro a ha b hb e
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      unfold g at e
      exact Fin.ext (by omega)
    have s : J.image g ⊆ range (c-(i.val+1)) := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      have := (mem_filter.mp hj).2
      apply mem_range.mpr
      unfold g
      omega
    have := card_le_card s
    rw [card_image_of_injOn gj,card_range] at this
    omega
  let f := fun j : Fin c => i.val-j.val+1
  have fk : Set.InjOn f K := by
    intro a ha b hb e
    have := (mem_filter.mp ha).2.1
    have := (mem_filter.mp hb).2.1
    unfold f at e
    exact Fin.ext (by omega)
  have s : K.image f ⊆ lengths D (p i) i.val := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,a⟩ := (mem_filter.mp hj).2
    have ne : j.val+1 ≠ i.val := fun h => ori _ _ a (path j i h)
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold f;omega),
      c,p,pi,(fun x y e => sub _ _ (path x y e)),i,j,rfl,by omega,sub _ _ a,rfl⟩
  have kl := card_le_card s
  rw [card_image_of_injOn fk] at kl
  have t : I ∩ univ.image p ⊆ (J ∪ K).image p := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    have e := (mem_filter.mp a).2
    have ne : j.val ≠ i.val := by
      intro q
      rw [Fin.ext q] at e
      exact ori _ _ e e
    refine mem_image.mpr ⟨j,?_,rfl⟩
    by_cases l : i.val < j.val
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,e⟩)
  have := (card_le_card t).trans (card_image_le.trans (card_union_le J K))
  have := card_sdiff_add_card_inter I (univ.image p)
  change I.card+i.val+1 ≤ (I \ univ.image p).card+c+_
  omega

def Sparse (D : Digraph V) (u : Fin d → Fin c) : Prop :=
  ∀ z : Fin d, ∀ v : V, (lengths D v (u z).val).card +
    (univ.filter (fun w => (u z).val ≤ (u w).val)).card ≤ d + (u z).val/2

def LocalComb (D : Digraph V) (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Fin c ⊕ Fin d), ∃ u : Fin d → Fin c,
    0 < c ∧ Sparse D u ∧ ∀ x y, T.Adj x y → CombEdge u (e x) (e y)

set_option maxHeartbeats 900000 in
theorem spectrum (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : LocalComb D T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨c,d,e,u,hc,sp,arcs⟩ := shape
  have sz : k = c+d := by simpa using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega];exact chi
  obtain ⟨p,pi,rank,path⟩ := backwards E.Adj hc (by omega) ch
  have edge : ∀ i j, i.val+1=j.val → E.Adj (p j) (p i) := path
  let L := fun z => inc E.Adj univ (p (u z)) \ univ.image p
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,small⟩ := J.exists_min_image (fun w => (u w).val) ne
      have s : J ⊆ univ.filter (fun w => (u z).val ≤ (u w).val) :=
        fun w h => mem_filter.mpr ⟨mem_univ _,small w h⟩
      have := card_le_card s
      have := sp z (p (u z))
      have cap := (rank (u z)).2
      change 2*(k-2)+1 ≤ 2*(inc E.Adj univ (p (u z))).card+(u z).val at cap
      have := countBack D E ori sub p pi edge (u z)
      have lower : J.card ≤ (L z).card := by
        unfold L
        omega
      exact lower.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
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

theorem spectrumDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : LocalComb (rev D) (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := spectrum (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩
#print axioms countBack
#print axioms spectrum
#print axioms spectrumDual
end BurrP1.Twin.Spine
