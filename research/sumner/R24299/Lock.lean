import GreedyPool
open Finset
namespace SumnerLowDegree.Lock
variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- Tight families are closed under union for a feasible finite system. -/
theorem tight_union (f : I → Finset V) (hall : ∀ S : Finset I, S.card ≤ (S.biUnion f).card)
    {S T : Finset I} (s : (S.biUnion f).card = S.card) (t : (T.biUnion f).card = T.card) :
    ((S ∪ T).biUnion f).card = (S ∪ T).card := by
  have sub : (S ∩ T).biUnion f ⊆ S.biUnion f ∩ T.biUnion f := by
    intro v h
    obtain ⟨i,m,k⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp m).1,k⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp m).2,k⟩⟩
  have bound := (hall (S ∩ T)).trans (card_le_card sub)
  have a := card_union_add_card_inter S T
  have b := card_union_add_card_inter (S.biUnion f) (T.biUnion f)
  have c := hall (S ∪ T)
  rw [union_biUnion] at c ⊢
  omega

/-- All positions whose deletion breaks Hall are covered by one tight family. -/
theorem common_tight (f : I → Finset V) (hall : ∀ S : Finset I, S.card ≤ (S.biUnion f).card)
    (B : Finset V) (bad : ∀ x ∈ B, ∃ S : Finset I, ((S.biUnion f).erase x).card < S.card) :
    ∃ S : Finset I, (S.biUnion f).card = S.card ∧ B ⊆ S.biUnion f := by
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,by simp,empty_subset _⟩
  | @insert x B nx ih =>
    obtain ⟨S,s,h⟩ := ih (fun y m => bad y (mem_insert_of_mem m))
    obtain ⟨T,t⟩ := bad x (mem_insert_self _ _)
    have m : x ∈ T.biUnion f := by
      by_contra n
      rw [erase_eq_of_notMem n] at t
      exact (not_lt.mpr (hall T)) t
    rw [card_erase_of_mem m] at t
    have := hall T
    refine ⟨S ∪ T,tight_union f hall s (by omega),?_⟩
    rw [union_biUnion]
    exact insert_subset (mem_union_right _ m) (h.trans subset_union_left)

/-- At a tight set, the number of forbidden central sites is at most
the number already occupied by the incoming pass. -/
theorem locks_paid {Q δ t g e u v b w z : ℕ}
    (tail : t ≤ 2*e+δ) (median : 2*Q+δ+t+g ≤ 2*w)
    (tight : w+z+e ≤ Q+t+v) (cover : b+v ≤ z+g) (used : v ≤ u) :
    b ≤ u := by omega

theorem incoming_fits {P c a k δ L b u : ℕ}
    (width : L+k+δ = 2*P+c-1) (parents : k+δ ≤ a)
    (paid : b ≤ u) : ¬ (L+a+2+u ≤ 2*P+c+b) := by omega

#print axioms tight_union
#print axioms common_tight
#print axioms locks_paid
#print axioms incoming_fits
end SumnerLowDegree.Lock
