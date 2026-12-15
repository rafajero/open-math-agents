import BurrP1B

/-!
Unpublished lemmas for Burr, 2026-12-15.
Attribution: last-leaf reservation and Hall completion inspired by
@zxcipo753, lefttosolve2/open-math-agents PR #290001 (`extend`, `complete`).
Opposite-direction exclusion inspired by @rafajero, PR #287158 (`blocked`).
This file abstracts the mixed-direction extension; it does not prove the
existence of a suitable core at chromatic number 2*k-2.
-/

namespace BurrMixedReserve
open Finset
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- If B is a set of occupied vertices excluded from N, only C \ B
can consume the candidates of N. -/
theorem freeBudget (N C B : Finset V) (hB : B ⊆ C)
    (hdis : Disjoint N B) :
    N.card + B.card ≤ (N \ C).card + C.card := by
  have hsub : N ⊆ (N \ C) ∪ (C \ B) := by
    intro v hv
    by_cases hc : v ∈ C
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
        ⟨hc, fun hb => (Finset.disjoint_left.mp hdis hv hb)⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hv, hc⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have hc := card_sdiff_of_subset hB
  have hb := card_le_card hB
  omega

/-- All proper nonempty subfamilies satisfy Hall if every leaf has at
least m-1 choices. Only the full family requires a separate test. -/
theorem hallAlmost (C : I → Finset V)
    (hsmall : ∀ i, Fintype.card I - 1 ≤ (C i).card)
    (hfull : Fintype.card I ≤ (univ.biUnion C).card) :
    ∀ L : Finset I, L.card ≤ (L.biUnion C).card := by
  intro L
  by_cases he : L.Nonempty
  · obtain ⟨i, hi⟩ := he
    by_cases hf : L = univ
    · subst L
      simpa using hfull
    · have hlt : L.card < Fintype.card I := by
        rw [← card_univ (α := I)]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hf⟩)
      have hs : C i ⊆ L.biUnion C := by
        intro v hv
        exact mem_biUnion.mpr ⟨i, hi, hv⟩
      have hc := card_le_card hs
      have hm := hsmall i
      omega
  · have hz : L = ∅ := not_nonempty_iff_eq_empty.mp he
    simp [hz]

/-- A designated last leaf with m choices is sufficient, independently
of the directions of any of the remaining leaves. -/
theorem reserveOne (C : I → Finset V) (z : I)
    (hsmall : ∀ i, Fintype.card I - 1 ≤ (C i).card)
    (hz : Fintype.card I ≤ (C z).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ C i := by
  have hs : C z ⊆ univ.biUnion C := by
    intro v hv
    exact mem_biUnion.mpr ⟨z, mem_univ _, hv⟩
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' C).mp
    (hallAlmost C hsmall (hz.trans (card_le_card hs)))

/-- More generally the union, not an individual reserved leaf, can
supply the final vacancy. -/
theorem reserveUnion (C : I → Finset V)
    (hsmall : ∀ i, Fintype.card I - 1 ≤ (C i).card)
    (hfull : Fintype.card I ≤ (univ.biUnion C).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ C i :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' C).mp
    (hallAlmost C hsmall hfull)

/-- Two nonempty opposite-direction candidate families at the same parent
are disjoint in an oriented host. This supplies the full-family Hall test
when m ≥ 2 and each family has at least m-1 external candidates. -/
theorem oppositeUnion (C : I → Finset V) (i j : I)
    (hm : 2 ≤ Fintype.card I)
    (hsmall : ∀ t, Fintype.card I - 1 ≤ (C t).card)
    (hd : Disjoint (C i) (C j)) :
    ∃ f : I → V, Function.Injective f ∧ ∀ t, f t ∈ C t := by
  apply reserveUnion C hsmall
  have hs : C i ∪ C j ⊆ univ.biUnion C := by
    intro v hv
    rcases mem_union.mp hv with hi | hj
    · exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
    · exact mem_biUnion.mpr ⟨j, mem_univ _, hj⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  have hi := hsmall i
  have hj := hsmall j
  omega

/-- Distinct lists suffice even at different parents with overlapping lists. -/
theorem hallDifferent (C : I → Finset V) (i j : I)
    (hsmall : ∀ t, Fintype.card I - 1 ≤ (C t).card)
    (diff : C i ≠ C j) :
    ∀ s : Finset I, s.card ≤ (s.biUnion C).card := by
  apply hallAlmost C hsmall
  by_contra! h
  have eq (t : I) : C t = univ.biUnion C := by
    apply eq_of_subset_of_card_le
    · exact fun _ hv => mem_biUnion.mpr ⟨t,mem_univ _,hv⟩
    · have := hsmall t
      omega
  exact diff ((eq i).trans (eq j).symm)

open BurrP1 OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
/-- B07 applied to a mixed pair at a common parent. -/
theorem mixedCore {k : ℕ} {W : Type} [Fintype W]
    (D : Digraph W) (T : Digraph (Fin k)) (L : Set (Fin k)) (f : Fin k → W)
    (orient : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (indep : ∀ i ∈ L, ∀ j ∈ L, ¬ T.Adj i j)
    (fi : Set.InjOn f Lᶜ)
    (fe : ∀ i ∉ L, ∀ j ∉ L, T.Adj i j → D.Adj (f i) (f j))
    (i j : ↥L) (p : Fin k) (hp : p ∉ L)
    (hi : T.Adj i.val p) (hj : T.Adj p j.val)
    (hm : 2 ≤ Fintype.card ↥L)
    (hs : ∀ t, Fintype.card ↥L - 1 ≤ (free D T L f t).card) :
    ∃ g : Fin k → W, Function.Injective g ∧
      (∀ a b, T.Adj a b → D.Adj (g a) (g b)) ∧ (∀ a ∉ L, g a = f a) := by
  apply (extend_iff_hall D T L f indep fi fe).mpr
  apply hallDifferent _ i j hs
  intro eq
  have h := hs i
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (free D T L f i).card by omega)
  have hy' : y ∈ free D T L f j := eq ▸ hy
  exact orient y (f p) (((mem_filter.mp hy).2.2 p hp).1 hi)
    (((mem_filter.mp hy').2.2 p hp).2 hj)

#print axioms freeBudget
#print axioms hallAlmost
#print axioms reserveOne
#print axioms reserveUnion
#print axioms oppositeUnion
#print axioms hallDifferent
#print axioms mixedCore

/-- Exact obstruction under the one-slot bound, including the empty case. -/
theorem failureIff (C : I → Finset V)
    (hs : ∀ t, Fintype.card I - 1 ≤ (C t).card) :
    (¬ ∃ f : I → V, Function.Injective f ∧ ∀ t, f t ∈ C t) ↔
      ∃ B : Finset V, B.card + 1 = Fintype.card I ∧ ∀ t, C t = B := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' C]
  constructor
  · intro bad
    have lt : (univ.biUnion C).card < Fintype.card I :=
      lt_of_not_ge fun h => bad (hallAlmost C hs h)
    have eq (t : I) : C t = univ.biUnion C := by
      apply eq_of_subset_of_card_le
      · exact fun _ hv => mem_biUnion.mpr ⟨t,mem_univ _,hv⟩
      · have := hs t
        omega
    obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have h := hs t
    rw [eq t] at h
    exact ⟨univ.biUnion C,by omega,eq⟩
  · rintro ⟨B,hB,e⟩ hall
    have sub : univ.biUnion C ⊆ B := by
      intro v hv
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hv
      rwa [e t] at ht
    have h := (hall univ).trans (card_le_card sub)
    rw [card_univ] at h
    omega
#print axioms failureIff

/-- F4: the t requests at the tip have one common list. Path lists
may each be short by one. These two inequalities are exact. -/
theorem tipIff (C : I → Finset V) (A : Finset I) (B : Finset V)
    (tip : ∀ i ∈ A, C i = B)
    (path : ∀ i ∉ A, Fintype.card I - 1 ≤ (C i).card) :
    (∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ C i) ↔
      A.card ≤ B.card ∧ Fintype.card I ≤ (univ.biUnion C).card := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' C]
  constructor
  · intro h
    refine ⟨(h A).trans (card_le_card ?_),by simpa using h univ⟩
    intro v hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    rwa [tip i hi] at vi
  rintro ⟨ht,hu⟩ s
  by_cases full : s = univ
  · simpa [full] using hu
  by_cases sub : s ⊆ A
  · by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      apply ((card_le_card sub).trans ht).trans
      apply card_le_card
      rw [← tip i (sub hi)]
      exact fun _ hv => mem_biUnion.mpr ⟨i,hi,hv⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨i,hi,na⟩ := Finset.not_subset.mp sub
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,full⟩)
  rw [card_univ] at lt
  have bound : s.card ≤ Fintype.card I - 1 := by omega
  apply (bound.trans (path i na)).trans
  exact card_le_card fun _ hv => mem_biUnion.mpr ⟨i,hi,hv⟩
#print axioms tipIff
end BurrMixedReserve
