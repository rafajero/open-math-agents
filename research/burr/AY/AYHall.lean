import AYBottom
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
theorem sorted (ori : ∀ x y,A x y → ¬ A y x)
    {Q : Finset V} (b : Loose A f s r p w)
    (st : Stock A f r p w t Q) (tt : (tips u).card=t)
    (L : Fin d → ℕ)
    (paid : ∀ z i, u z=Sum.inl i →
      d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + L z ∧
      L z≤((univ \ tips u).filter fun j => L j<L z).card) :
    Trio.FitsHere A r u := by
  let U := insert w (univ.image p)
  let S := univ \ tips u
  let B := U ∪ Q
  let F := fun z => Sum.elim (fun i => inc A univ (p i) \ B) (fun _ : Unit => Q) (u z)
  let C := fun z => F z ∪ Q
  have get (z) (h : z∈S) : ∃ i, u z=Sum.inl i := by
    cases a : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr v => exact False.elim ((mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,a⟩))
  have same (z) (h : z∈tips u) : C z=Q := by simp [C,F,(mem_filter.mp h).2]
  have slots (z) (h : z∈S) : d ≤ (C z).card + L z := by
    obtain ⟨i,e⟩ := get z h
    have dis : Disjoint (F z) Q := by
      simp only [F,e,Sum.elim_inl]
      exact Finset.disjoint_left.mpr fun _ a x => (mem_sdiff.mp a).2 (mem_union_right _ x)
    unfold C;rw [card_union_of_disjoint dis,st.size]
    simp only [F,e,Sum.elim_inl]
    exact (paid z i e).1
  have rank (z) (h : z∈S) : L z ≤ (S.filter fun j => L j<L z).card := by
    obtain ⟨i,e⟩ := get z h;exact (paid z i e).2
  have rest (J : Finset (Fin d)) (dis : Disjoint J S) : J.card ≤ (J.biUnion C).card := by
    have sub : J⊆tips u := by
      intro z hz
      by_contra h
      exact Finset.disjoint_left.mp dis hz (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    by_cases h : J.Nonempty
    · obtain ⟨z,hz⟩ := h
      have a : (C z).card=t := (congrArg Finset.card (same z (sub hz))).trans st.size
      have := card_le_card sub
      exact le_trans (by omega : J.card≤(C z).card) (card_le_card (subset_biUnion_of_mem C hz))
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨l,li,le⟩ := Ascent.restore C S L slots rank rest
  have cover : (tips u).image l=Q := eq_of_subset_of_card_le (by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [← same i hi];exact le i) (by rw [card_image_of_injective _ li,tt,st.size])
  refine ⟨p,w,l,Function.Injective.of_comp b.inj,b.sep,b.path,b.br,li,fun z => ?_⟩
  cases e : u z with
  | inl i =>
    have a := le z
    have out : l z∉Q := by
      rw [← cover];intro h
      obtain ⟨j,hj,v⟩ := mem_image.mp h
      have := (mem_filter.mp hj).2
      rw [li v,e] at this;contradiction
    have h := (mem_union.mp a).resolve_right out
    simp only [F,e,Sum.elim_inl] at h
    exact sdiff_subset_sdiff Subset.rfl (show U⊆B from subset_union_left) h
  | inr v =>
    have lq : l z∈Q := by rw [←cover];exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    have arc := st.send _ lq
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,fun h => ?_⟩
    rcases mem_insert.mp h with a|a
    · rw [a] at arc;exact ori _ _ arc arc
    obtain ⟨i,_,eq⟩ := mem_image.mp a
    exact st.fresh _ lq i (congrArg f eq.symm)

#print axioms sorted

end BurrP1.Twin.Spine.Rebook
