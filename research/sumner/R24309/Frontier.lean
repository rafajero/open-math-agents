import Weighted
open Finset
namespace SumnerLowDegree.Frontier
open Degrees

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem lowIn (T : Tour R) (Q : Finset V) (e : ℕ) :
    (Q.filter fun r => (inc R Q r).card ≤ e).card ≤ 2*e+1 := by
  let E := Q.filter fun r => (inc R Q r).card ≤ e
  have sub : E ⊆ Q := filter_subset _ _
  have bal : (∑ v ∈ E, (out R E v).card) = ∑ v ∈ E, (inc R E v).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have cap : (∑ v ∈ E, (inc R E v).card) ≤ E.card * e := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v hv =>
      (card_le_card (filter_subset_filter _ sub)).trans (mem_filter.mp hv).2
  have tot := Weighted.total R T E
  rw [bal] at tot
  change E.card ≤ 2*e+1
  by_contra! small
  have h := Nat.mul_le_mul_left E.card (show 2*e+2 ≤ E.card by omega)
  grind

/-- The exceptions are successors of r with few common predecessors in K. -/
def missed (S K : Finset V) (e : ℕ) (r : V) :=
  S.filter fun x => R r x ∧ (inc R (inc R K x) r).card ≤ e

theorem incidences (T : Tour R) (S K : Finset V) (e : ℕ) :
    (∑ r ∈ K, (missed R S K e r).card) ≤ S.card*(2*e+1) := by
  have eq : (∑ r ∈ K, (missed R S K e r).card) =
      ∑ x ∈ S, ((inc R K x).filter fun r => (inc R (inc R K x) r).card ≤ e).card := by
    simp only [missed, inc, filter_filter, card_filter]
    exact sum_comm
  rw [eq,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => lowIn R T _ _

theorem chooseCenter (T : Tour R) (S K : Finset V) (e : ℕ) (ne : K.Nonempty) :
    ∃ r ∈ K, 2*K.card*((missed R S K e r).card + (inc R K r).card) + K.card ≤
      2*(S.card*(2*e+1)) + K.card*K.card := by
  obtain ⟨r,hr,best⟩ := exists_min_image K
    (fun y => (missed R S K e y).card + (inc R K y).card) ne
  refine ⟨r,hr,?_⟩
  have h := sum_le_sum best
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  have bal : (∑ v ∈ K, (out R K v).card) = ∑ v ∈ K, (inc R K v).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have tot := Weighted.total R T K
  rw [bal] at tot
  have cap := incidences R T S K e
  rw [Nat.mul_assoc 2 K.card]
  omega

omit [DecidableEq V] in
theorem common (K S : Finset V) (e : ℕ) (x r : V) (hx : x ∈ S)
    (arc : R r x) (ok : x ∉ missed R S K e r) :
    e < (inc R (inc R K x) r).card := by
  exact lt_of_not_ge fun h => ok (mem_filter.mpr ⟨hx,arc,h⟩)

/-- Five candidates suffice for the central two-arm calculation. -/
theorem five (N m a loss rest : ℕ) (big : 61 ≤ N)
    (half : m = (N-1)/2) (size : a+m+1=N)
    (avg : 2*5*loss+5 ≤ 2*(2*N)+5*5) (inner : 64*rest ≤ 2*N-1-m) :
    1+m+loss+6+rest+(2*a-2) ≤ 2*N := by
  omega

theorem candidates (N m j : ℕ) (big : 61 ≤ N)
    (half : m = (N-1)/2) (branch : 1 ≤ j) (sub : j ≤ m) :
    let b := max j (2*j-2)
    let f := max (m-j) (2*(m-j)-2)
    (f=0 ∧ 5 ≤ 2*N-2*b+1) ∨ 2*f+9 ≤ 2*N-2*b+1 := by
  dsimp
  omega

#print axioms lowIn
#print axioms incidences
#print axioms chooseCenter
#print axioms common
#print axioms five
#print axioms candidates
end SumnerLowDegree.Frontier
