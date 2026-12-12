import Lock

open Finset

namespace SumnerLowDegree.Retention

variable {I V : Type} [DecidableEq I] [DecidableEq V]

/-- The host positions after the last parent of a nonempty family of sink-leaf
requests. The later positions split into core vertices, central vacancies, and the
right suffix. The omitted requests count those with a strictly later parent. -/
structure RequestCut (f : I → Finset V) (S : Finset I)
    (central spent : Finset V) (Q δ : ℕ) where
  later : Finset V
  core : Finset V
  suffix : Finset V
  wins : Finset V
  omitted : ℕ
  later_eq : later = (core ∪ (central ∩ later)) ∪ suffix
  core_disjoint : Disjoint core central
  suffix_disjoint : Disjoint (core ∪ central) suffix
  suffix_card : suffix.card = 2 * Q + δ
  wins_subset : wins ⊆ later
  majority : later.card ≤ 2 * wins.card
  available : (wins \ core) \ spent ⊆ S.biUnion f
  request_bound : S.card + omitted ≤ Q
  tail_bound : core.card ≤ 2 * omitted + δ

omit [DecidableEq I] in
private theorem RequestCut.later_card {f : I → Finset V} {S : Finset I}
    {central spent : Finset V} {Q δ : ℕ} (cut : RequestCut f S central spent Q δ) :
    cut.later.card = cut.core.card + (central ∩ cut.later).card + (2 * Q + δ) := by
  have hcore : Disjoint cut.core (central ∩ cut.later) :=
    cut.core_disjoint.mono_right inter_subset_left
  have hsuffix : Disjoint (cut.core ∪ (central ∩ cut.later)) cut.suffix :=
    cut.suffix_disjoint.mono_left (union_subset_union (Subset.rfl) inter_subset_left)
  conv_lhs =>
    rw [cut.later_eq]
  rw [card_union_of_disjoint hsuffix, card_union_of_disjoint hcore, cut.suffix_card]

omit [DecidableEq I] in
private theorem RequestCut.wins_bound {f : I → Finset V} {S : Finset I}
    {central spent : Finset V} {Q δ : ℕ} (cut : RequestCut f S central spent Q δ) :
    cut.wins.card ≤
      (S.biUnion f ∩ cut.later).card + cut.core.card + (spent ∩ cut.later).card := by
  have cover : cut.wins ⊆ ((S.biUnion f ∩ cut.later) ∪ cut.core) ∪ (spent ∩ cut.later) := by
    intro x hx
    have later := cut.wins_subset hx
    by_cases used : x ∈ spent
    · exact mem_union_right _ (mem_inter.mpr ⟨used, later⟩)
    by_cases core : x ∈ cut.core
    · exact mem_union_left _ (mem_union_right _ core)
    have available := cut.available (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, core⟩, used⟩)
    exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨available, later⟩))
  exact (card_le_card cover).trans <|
    (card_union_le _ _).trans <| Nat.add_le_add_right (card_union_le _ _) _

omit [DecidableEq I] in
/-- Without any positions spent, the cut estimates establish initial feasibility. -/
theorem initial_hall (f : I → Finset V) (central : Finset V) {Q δ : ℕ}
    (cuts : ∀ S : Finset I, S.Nonempty → Nonempty (RequestCut f S central ∅ Q δ)) :
    ∀ S : Finset I, S.card ≤ (S.biUnion f).card := by
  intro S
  obtain rfl | nonempty := S.eq_empty_or_nonempty
  · simp
  obtain ⟨cut⟩ := cuts S nonempty
  have wins := cut.wins_bound
  simp only [empty_inter, card_empty, Nat.add_zero] at wins
  have later := cut.later_card
  have majority := cut.majority
  have tail := cut.tail_bound
  have requests := cut.request_bound
  have options : (S.biUnion f ∩ cut.later).card ≤ (S.biUnion f).card :=
    card_le_card inter_subset_left
  omega

/-- The positions whose individual deletion breaks the residual Hall condition
are no more numerous than the already consumed central positions. -/
theorem blocked_le_spent (f : I → Finset V)
    (hall : ∀ S : Finset I, S.card ≤ (S.biUnion f).card)
    (central spent blocked : Finset V) (spent_central : spent ⊆ central)
    (blocked_central : blocked ⊆ central) (disjoint : Disjoint blocked spent)
    (bad : ∀ x ∈ blocked, ∃ S : Finset I, ((S.biUnion f).erase x).card < S.card)
    {Q δ : ℕ}
    (cuts : ∀ S : Finset I, S.Nonempty → Nonempty (RequestCut f S central spent Q δ)) :
    blocked.card ≤ spent.card := by
  obtain rfl | nonempty := blocked.eq_empty_or_nonempty
  · simp
  obtain ⟨S, tight, covered⟩ := Lock.common_tight f hall blocked bad
  have S_nonempty : S.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty
    obtain ⟨i, hi, _⟩ := mem_biUnion.mp (covered hx)
    exact ⟨i, hi⟩
  obtain ⟨cut⟩ := cuts S S_nonempty
  have disjoint_later : Disjoint blocked (spent ∩ cut.later) :=
    disjoint.mono_right inter_subset_left
  have cover : blocked ∪ (spent ∩ cut.later) ⊆
      (S.biUnion f \ cut.later) ∪ (central ∩ cut.later) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · by_cases later : x ∈ cut.later
      · exact mem_union_right _ (mem_inter.mpr ⟨blocked_central hx, later⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨covered hx, later⟩)
    · obtain ⟨used, later⟩ := mem_inter.mp hx
      exact mem_union_right _ (mem_inter.mpr ⟨spent_central used, later⟩)
  have cover_bound := (card_le_card cover).trans (card_union_le _ _)
  rw [card_union_of_disjoint disjoint_later] at cover_bound
  have majority := cut.majority
  rw [cut.later_card] at majority
  have wins := cut.wins_bound
  have split := card_sdiff_add_card_inter (S.biUnion f) cut.later
  have requests := cut.request_bound
  exact Lock.locks_paid
    (Q := Q) (δ := δ) (t := cut.core.card) (g := (central ∩ cut.later).card)
    (e := cut.omitted) (v := (spent ∩ cut.later).card)
    (w := cut.wins.card) (z := (S.biUnion f \ cut.later).card)
    cut.tail_bound (by omega) (by omega) cover_bound (card_le_card inter_subset_left)

/-- The residual Hall condition and the cut estimates rule out the numerical
failure bound for the incoming greedy pass. -/
theorem incoming_failure_impossible (f : I → Finset V)
    (hall : ∀ S : Finset I, S.card ≤ (S.biUnion f).card)
    (central spent blocked : Finset V) (spent_central : spent ⊆ central)
    (blocked_central : blocked ⊆ central) (disjoint : Disjoint blocked spent)
    (bad : ∀ x ∈ blocked, ∃ S : Finset I, ((S.biUnion f).erase x).card < S.card)
    {P c a k δ L Q : ℕ}
    (cuts : ∀ S : Finset I, S.Nonempty → Nonempty (RequestCut f S central spent Q δ))
    (width : L + k + δ = 2 * P + c - 1) (parents : k + δ ≤ a) :
    ¬ (L + a + 2 + spent.card ≤ 2 * P + c + blocked.card) :=
  Lock.incoming_fits width parents
    (blocked_le_spent f hall central spent blocked spent_central blocked_central disjoint bad cuts)

#print axioms initial_hall
#print axioms blocked_le_spent
#print axioms incoming_failure_impossible

end SumnerLowDegree.Retention
