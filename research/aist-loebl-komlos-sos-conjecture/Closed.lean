import Slots

/-!
# LKS-14. Deletion of sets containing high vertices

@rafajero with Codex. The reindexing step is LKS-12's `restrict_failure`.
-/

open SimpleGraph Finset LKS_H2
open LKS.Minimal (high highNeighbors IsMinimal restrict_failure)
open LKS.Contacts (contact)

namespace LKS.Closed

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}

/-- The high vertices touched by a deleted set, including its own highs. -/
noncomputable def highClosure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  (A ∩ high G k) ∪ highNeighbors G k A

/-- The deletion count includes any high vertices in the deleted set and
the full slack in the median inequality. -/
theorem deletion_bound (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (proper : A ≠ univ) :
    A.card + 2 * (high G k).card < n + 2 * (highClosure G k A).card := by
  classical
  let H := high G k
  let S := highClosure G k A
  let R : Finset (Fin n) := univ \ A
  let K := H \ S
  have Ssub : S ⊆ H := union_subset inter_subset_right (filter_subset _ _)
  have Rne : R.Nonempty := sdiff_nonempty.mpr (fun all =>
    proper (Subset.antisymm (subset_univ A) all))
  have Ksub : K ⊆ R := by
    intro x hx
    obtain ⟨xh, xs⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun xa =>
      xs (mem_union_left _ (mem_inter.mpr ⟨xa, xh⟩))⟩
  have nbr (x : Fin n) (hx : x ∈ K) : G.neighborFinset x ⊆ R := by
    intro y hy
    obtain ⟨xh, xs⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun ya => xs (mem_union_right _
      (mem_filter.mpr ⟨xh, y, ya, ((G.mem_neighborFinset _ _).mp hy).symm⟩))⟩
  have rCard : R.card + A.card = n := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ A)
  have kCard : K.card + S.card = H.card := card_sdiff_add_card_eq_card Ssub
  have pos := card_pos.mpr nonempty
  have small : R.card < n := by omega
  by_contra! deficit
  change n + 2 * S.card ≤ A.card + 2 * H.card at deficit
  have median : R.card ≤ 2 * K.card := by omega
  exact minimal.2 R.card small
    (restrict_failure R K Rne Ksub nbr
      (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2) median minimal.1.2.2)

/-- For a nonempty low set, all the loss of high vertices comes from its
neighbors. The slack permits reserving that many additional Hall slots. -/
theorem low_expansion_with_slack (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (low : A ⊆ (high G k)ᶜ) :
    A.card + (2 * (high G k).card - n) < 2 * (highNeighbors G k A).card := by
  classical
  have host : 0 < n := minimal.1.1
  have median : n ≤ 2 * (high G k).card := minimal.1.2.1
  have highNe : (high G k).Nonempty := card_pos.mp (by omega)
  obtain ⟨v, vh⟩ := highNe
  have proper : A ≠ univ := fun eq => (mem_compl.mp (low (eq.symm ▸ mem_univ v))) vh
  have dis : Disjoint A (high G k) := disjoint_left.mpr
    (fun _ yA yH => (mem_compl.mp (low yA)) yH)
  have del := deletion_bound minimal A nonempty proper
  rw [highClosure, disjoint_iff_inter_eq_empty.mp dis, empty_union] at del
  omega

/-- If the used high set is proper and every contact stays in that set,
the degree and the median slack must fit the blocking budget. -/
theorem blocked_proper (minimal : IsMinimal T G) (S B : Finset (Fin n))
    (sub : S ⊆ high G k) (proper : S ≠ high G k) {x : Fin n} (xin : x ∈ S)
    (blocked : ∀ z ∈ high G k \ S, ¬ contact G G.Adj ((high G k)ᶜ \ B) x z) :
    k + 3 + (2 * (high G k).card - n) ≤
      3 * S.card + ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card := by
  classical
  let H := high G k
  let N := G.neighborFinset x
  let L := N ∩ Hᶜ
  let A := insert x (L \ B)
  have xh : x ∈ H := sub xin
  have xlow : x ∉ L \ B := fun hx =>
    (mem_compl.mp ((mem_inter.mp (mem_sdiff.mp hx).1).2)) xh
  have cardA : A.card = (L \ B).card + 1 := card_insert_of_notMem xlow
  have properA : A ≠ univ := by
    obtain ⟨z, zh, zs⟩ : ∃ z, z ∈ H ∧ z ∉ S := by
      by_contra! all
      exact proper (Subset.antisymm sub all)
    intro eq
    have za : z ∈ A := eq.symm ▸ mem_univ z
    rcases mem_insert.mp za with rfl | low
    · exact zs xin
    · exact (mem_compl.mp (mem_inter.mp (mem_sdiff.mp low).1).2) zh
  have highAdj (z : Fin n) (zh : z ∈ H) (adj : G.Adj x z) : z ∈ S := by
    by_contra zs
    exact blocked z (mem_sdiff.mpr ⟨zh, zs⟩) (.inl adj)
  have closure : highClosure G k A ⊆ S := by
    intro z hz
    rcases mem_union.mp hz with highIn | adjIn
    · obtain ⟨za, zh⟩ := mem_inter.mp highIn
      rcases mem_insert.mp za with rfl | low
      · exact xin
      · exact ((mem_compl.mp (mem_inter.mp (mem_sdiff.mp low).1).2) zh).elim
    · obtain ⟨zh, y, ya, yz⟩ := mem_filter.mp adjIn
      rcases mem_insert.mp ya with rfl | low
      · exact highAdj z zh yz
      · by_contra zs
        obtain ⟨yl, yb⟩ := mem_sdiff.mp low
        obtain ⟨yn, ylow⟩ := mem_inter.mp yl
        exact blocked z (mem_sdiff.mpr ⟨zh, zs⟩)
          (.inr ⟨y, mem_sdiff.mpr ⟨ylow, yb⟩, (G.mem_neighborFinset _ _).mp yn, yz.symm⟩)
  have del := deletion_bound minimal A (insert_nonempty _ _) properA
  have cap := card_le_card closure
  have highNbr : N ∩ H ⊆ S.erase x := by
    intro z hz
    obtain ⟨zn, zh⟩ := mem_inter.mp hz
    have adj := (G.mem_neighborFinset _ _).mp zn
    exact mem_erase.mpr ⟨adj.ne.symm, highAdj z zh adj⟩
  have highCount := card_le_card highNbr
  have erase := card_erase_add_one xin
  have lowSplit := card_sdiff_add_card_inter L B
  have split := degIn_union_of_disjoint G (show Disjoint H Hᶜ from disjoint_compl_right) x
  rw [union_compl, degIn_univ] at split
  change G.degree x = (N ∩ H).card + L.card at split
  have large : k ≤ G.degree x := (mem_filter.mp xh).2
  have median : n ≤ 2 * H.card := minimal.1.2.1
  change A.card + 2 * H.card < n + 2 * (highClosure G k A).card at del
  change k + 3 + (2 * H.card - n) ≤ 3 * S.card + (L ∩ B).card
  omega

/-- The same blocking bound holds if the host has at least two high
vertices. For the full high set this follows from the degree bound. -/
theorem blocked (minimal : IsMinimal T G) (S B : Finset (Fin n))
    (sub : S ⊆ high G k) {x : Fin n} (xin : x ∈ S)
    (two : 2 ≤ (high G k).card)
    (none : ∀ z ∈ high G k \ S, ¬ contact G G.Adj ((high G k)ᶜ \ B) x z) :
    k + 3 + (2 * (high G k).card - n) ≤
      3 * S.card + ((G.neighborFinset x ∩ (high G k)ᶜ) ∩ B).card := by
  by_cases h : S = high G k
  · subst S
    have large : k ≤ G.degree x := (mem_filter.mp xin).2
    have limit : G.degree x < n := by simpa using G.degree_lt_card_verts x
    have median := minimal.1.2.1
    omega
  · exact blocked_proper minimal S B sub h xin none

/-- With `k ≥ 2`, a used set of at most `(k+2)/3` high vertices leaves
a contact to a fresh high vertex. This also includes `3 * S.card = k+2`. -/
theorem contact_out (minimal : IsMinimal T G) (S : Finset (Fin n))
    (sub : S ⊆ high G k) {x : Fin n} (xin : x ∈ S)
    (largeK : 2 ≤ k) (room : 3 * S.card ≤ k + 2) :
    ∃ z ∈ high G k \ S, contact G G.Adj (high G k)ᶜ x z := by
  classical
  have large : k ≤ G.degree x := (mem_filter.mp (sub xin)).2
  have limit : G.degree x < n := by simpa using G.degree_lt_card_verts x
  have median := minimal.1.2.1
  have two : 2 ≤ (high G k).card := by omega
  by_contra! none
  have cost := blocked minimal S ∅ sub xin two (by simpa using none)
  rw [inter_empty, card_empty, Nat.add_zero] at cost
  omega

/-- A single assignment can respect any prescribed list of unavailable
slots, up to one more than the slack in the median inequality. -/
theorem reserve (minimal : IsMinimal T G) (B : Finset (Fin n × Fin 2))
    (budget : B.card ≤ 2 * (high G k).card - n + 1) :
    ∃ f : ↥((high G k)ᶜ : Finset (Fin n)) → Fin n × Fin 2,
      Function.Injective f ∧ ∀ y,
      (f y).1 ∈ high G k ∧ G.Adj y.val (f y).1 ∧ f y ∉ B := by
  classical
  let L := (high G k)ᶜ
  let valid (y : ↥L) : Finset (Fin n × Fin 2) :=
    (((high G k).filter fun h => G.Adj y.val h) ×ˢ (univ : Finset (Fin 2))) \ B
  obtain ⟨f, finj, fm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' valid).mp (by
      intro S
      by_cases hempty : S = ∅
      · simp [hempty]
      let Y := S.image (fun y : ↥L => y.val)
      have cardY : Y.card = S.card := card_image_of_injective _ Subtype.val_injective
      have hY : Y.Nonempty := card_pos.mp (by
        rw [cardY]
        exact card_pos.mpr (nonempty_iff_ne_empty.mpr hempty))
      have lowY : Y ⊆ (high G k)ᶜ := by
        intro y hy
        obtain ⟨v, _, rfl⟩ := mem_image.mp hy
        exact v.property
      have strict := low_expansion_with_slack minimal Y hY lowY
      let P := highNeighbors G k Y ×ˢ (univ : Finset (Fin 2))
      have cardP : P.card = 2 * (highNeighbors G k Y).card := by
        simp [P, card_product, Nat.mul_comm]
      have sub : P \ B ⊆ S.biUnion valid := by
        intro p hp
        obtain ⟨inP, ne⟩ := mem_sdiff.mp hp
        obtain ⟨nh, _⟩ := mem_product.mp inP
        obtain ⟨hh, y, hy, adj⟩ := mem_filter.mp nh
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨v, hv, mem_sdiff.mpr
          ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hh, adj⟩, mem_univ _⟩, ne⟩⟩
      have partition := card_sdiff_add_card_inter P B
      have lost : (P ∩ B).card ≤ B.card := card_le_card inter_subset_right
      exact le_trans (by omega) (card_le_card sub))
  refine ⟨f, finj, fun y => ?_⟩
  obtain ⟨h, ne⟩ := mem_sdiff.mp (fm y)
  obtain ⟨hh, adj⟩ := mem_filter.mp (mem_product.mp h).1
  exact ⟨hh, adj, ne⟩

end LKS.Closed
