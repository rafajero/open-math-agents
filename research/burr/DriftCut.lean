import DriftMax
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Choose the t tip leaves after the reserve threshold q is known.
-- Old hits of rank at most q cost nothing against the fork's reserve.
theorem cut (A : V → V → Prop) [DecidableRel A] (g : Fin n → V) (w : V)
    (f : V → ℕ) (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+R)
    (pos : 2 ≤ R) (paid : j ≤ 2*t+R-2) (mass : t ≤ (hits A w g j).card)
    (early : ∀ v ≤ j, v ≤ 2*(hits A w g v).card+3*R-3)
    (q : ℕ) (lim : q < R+j+R) :
    ∃ U ⊆ hits A w g j, U.card=t ∧ 2*(U ∩ pool f q).card+q ≤ 2*t+4*R-3 := by
  let v := min j (q-R)
  let W := hits A w g v
  have le : v ≤ j := min_le_left _ _
  have sub : W ⊆ hits A w g j := hits_mono A w g le
  have low (x) (h : x ∈ W) : x ∉ pool f q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    have lt : i.val < v := (mem_filter.mp hi).2
    have := cap i
    intro mem
    have := (mem_filter.mp mem).2
    unfold v at lt;omega
  by_cases enough : t ≤ W.card
  · obtain ⟨U,ss,eq⟩ := exists_subset_card_eq enough
    have dis : Disjoint U (pool f q) := Finset.disjoint_left.mpr fun x hx => low x (ss hx)
    exact ⟨U,ss.trans sub,eq,by rw [disjoint_iff_inter_eq_empty.mp dis,card_empty];omega⟩
  obtain ⟨U,su,hu,eq⟩ := exists_subsuperset_card_eq sub (le_of_not_ge enough) mass
  have vq : v=q-R := by
    by_cases ge : j ≤ q-R
    · exfalso;exact enough (by simpa only [W,v,min_eq_left ge] using mass)
    exact min_eq_right (le_of_not_ge ge)
  have small : U ∩ pool f q ⊆ U \ W := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨a,fun h => low x h b⟩
  have := card_le_card small
  have := card_sdiff_of_subset su
  have prior : v ≤ 2*W.card+3*R-3 := early v le
  exact ⟨U,hu,eq,by omega⟩
#print axioms cut

end BurrP1.Twin.Spine.Drift
