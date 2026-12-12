import Half
import FanReservoir
open Finset
namespace SumnerLowDegree.Bridge
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- A universal set of extra positions for whichever connector is finally selected. -/
theorem protect (T : Tour R) (S P : Finset V) (k : ℕ)
    (avail : ∀ x ∈ P, k ≤ (inc R S x).card) :
    ∃ H ⊆ S, H.card ≤ k*(2*k-1) ∧ ∀ x ∈ P, k ≤ (inc R (P ∪ H) x).card := by
  classical
  let E := P.filter fun x => (inc R P x).card < k
  have few : E.card ≤ 2*k-1 := by
    by_cases pos : 0 < k
    · have h : E.card < 2*k := FanReservoir.low_score_card_lt_on
        (fun x y => R y x) (Reversal.reverseTour R T) P pos
      omega
    have h : E=∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := (mem_filter.mp hx).2
      omega
    rw [h,card_empty]
    omega
  have ex (x : V) : ∃ U : Finset V, U ⊆ S ∧ U.card ≤ k ∧
      (x ∈ E → U ⊆ inc R S x ∧ U.card=k) := by
    by_cases h : x ∈ E
    · obtain ⟨U,u,c⟩ := exists_subset_card_eq (avail x (mem_filter.mp h).1)
      exact ⟨U,u.trans (filter_subset _ _),c.le,fun _ => ⟨u,c⟩⟩
    exact ⟨∅,empty_subset _,by simp,fun m => (h m).elim⟩
  choose f sub cap high using ex
  refine ⟨E.biUnion f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,m⟩ := mem_biUnion.mp hx
    exact sub v m
  · have h := (card_biUnion_le (s:=E) (t:=f)).trans (sum_le_card_nsmul E (fun x => (f x).card) k
      (fun x _ => cap x))
    rw [smul_eq_mul,mul_comm] at h
    exact h.trans (Nat.mul_le_mul_left _ few)
  intro x hx
  by_cases h : k ≤ (inc R P x).card
  · exact h.trans (card_le_card (filter_subset_filter _ subset_union_left))
  have m : x ∈ E := mem_filter.mpr ⟨hx,not_le.mp h⟩
  obtain ⟨u,c⟩ := high x m
  rw [← c]
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨x,m,hv⟩),(mem_filter.mp (u hv)).2⟩

#print axioms protect
end SumnerLowDegree.Bridge
