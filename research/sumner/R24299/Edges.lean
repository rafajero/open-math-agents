import Strip
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Strip
open Degrees
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
  {P Q : ℕ} {C U J B : Finset V} {r : V → ℤ}

theorem left_bound (bal : Balanced G r) (cen : Central r C P Q)
    (sub : U ⊆ C) (ne : U.Nonempty) (ok : ∀ x ∈ U, inc G.Adj Cᶜ x ⊆ B) :
    2*P + U.card ≤ 2*B.card + C.card := by
  obtain ⟨u,hu,lo⟩ := exists_min_image U r ne
  have off : Disjoint (before r u) U := disjoint_left.mpr fun x h m =>
    (not_lt.mpr (lo x m)) (mem_filter.mp h).2
  have yes : inc G.Adj (before r u) u \ C ⊆ B := by
    intro x h
    obtain ⟨m,k⟩ := mem_sdiff.mp h
    exact ok u hu (mem_filter.mpr ⟨mem_compl.mpr k,(mem_filter.mp m).2⟩)
  exact single sub off (cen u (sub hu)).1 (bal.left u) (filter_subset _ _) yes

theorem right_bound (bal : Balanced G r) (cen : Central r C P Q)
    (sub : J ⊆ C) (ne : J.Nonempty) (ok : ∀ x ∈ J, out G.Adj Cᶜ x ⊆ B) :
    2*Q + J.card ≤ 2*B.card + C.card := by
  obtain ⟨v,hv,hi⟩ := exists_max_image J r ne
  have apart : Disjoint (after r v) J := disjoint_left.mpr fun x h m =>
    (not_lt.mpr (hi x m)) (mem_filter.mp h).2
  have good : out G.Adj (after r v) v \ C ⊆ B := by
    intro x h
    obtain ⟨m,k⟩ := mem_sdiff.mp h
    exact ok v hv (mem_filter.mpr ⟨mem_compl.mpr k,(mem_filter.mp m).2⟩)
  exact single sub apart (cen v (sub hv)).2 (bal.right v) (filter_subset _ _) good

theorem mixed_bound (bal : Balanced G r) (cen : Central r C P Q)
    (size : Fintype.card V = 2*(P+Q+C.card)-2) (pos : 1 ≤ C.card)
    (sub : U ⊆ C) (ne : U.Nonempty) (ok : ∀ x ∈ U, inc G.Adj Cᶜ x ⊆ B)
    (sub' : J ⊆ C) (ne' : J.Nonempty) (ok' : ∀ x ∈ J, out G.Adj Cᶜ x ⊆ B)
    (sep : Disjoint U J) :
    2*(P+Q)+U.card+J.card ≤ 2*B.card+2*C.card := by
  obtain ⟨u,hu,lo⟩ := exists_min_image U r ne
  have off : Disjoint (before r u) U := disjoint_left.mpr fun x h m =>
    (not_lt.mpr (lo x m)) (mem_filter.mp h).2
  have yes : inc G.Adj (before r u) u \ C ⊆ B := by
    intro x h
    obtain ⟨m,k⟩ := mem_sdiff.mp h
    exact ok u hu (mem_filter.mpr ⟨mem_compl.mpr k,(mem_filter.mp m).2⟩)
  obtain ⟨v,hv,hi⟩ := exists_max_image J r ne'
  have apart : Disjoint (after r v) J := disjoint_left.mpr fun x h m =>
    (not_lt.mpr (hi x m)) (mem_filter.mp h).2
  have good : out G.Adj (after r v) v \ C ⊆ B := by
    intro x h
    obtain ⟨m,k⟩ := mem_sdiff.mp h
    exact ok' v hv (mem_filter.mpr ⟨mem_compl.mpr k,(mem_filter.mp m).2⟩)
  have l := cen u (sub hu)
  have h := cen v (sub' hv)
  apply both pos size sub sub' sep off apart l.1 h.2 (bal.left u) (bal.right v)
    (filter_subset _ _) (filter_subset _ _) yes good
  · have d : Disjoint (before r u ∪ U) (after r u \ C) := by
      apply disjoint_left.mpr
      intro x hx m
      obtain ⟨k,n⟩ := mem_sdiff.mp m
      rcases mem_union.mp hx with p|p
      · exact (not_lt.mpr (le_of_lt (mem_filter.mp k).2)) (mem_filter.mp p).2
      · exact n (sub p)
    have t := card_le_univ ((before r u ∪ U) ∪ (after r u \ C))
    rw [card_union_of_disjoint d,card_union_of_disjoint off] at t
    omega
  · have d : Disjoint (after r v ∪ J) (before r v \ C) := by
      apply disjoint_left.mpr
      intro x hx m
      obtain ⟨k,n⟩ := mem_sdiff.mp m
      rcases mem_union.mp hx with p|p
      · exact (not_lt.mpr (le_of_lt (mem_filter.mp k).2)) (mem_filter.mp p).2
      · exact n (sub' p)
    have t := card_le_univ ((after r v ∪ J) ∪ (before r v \ C))
    rw [card_union_of_disjoint d,card_union_of_disjoint apart] at t
    omega
  · rcases le_or_gt (r u) (r v) with e|e
    · left
      exact disjoint_left.mpr fun x p q => (not_lt.mpr e)
          (lt_trans (mem_filter.mp q).2 (mem_filter.mp p).2)
    · right
      refine ⟨eq_univ_of_forall (fun x => ?_),?_,?_⟩
      · by_cases k : r x < r u
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,k⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le e (le_of_not_gt k)⟩)
      · exact fun x k => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le e (lo x k)⟩
      · exact fun x k => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (hi x k) e⟩

#print axioms left_bound
#print axioms right_bound
#print axioms mixed_bound
end SumnerLowDegree.Strip
