import TwentySeven
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

/-- An exterior contact of maximum load d must have at least 14-d
partners, and each partner can carry at most 17-d. -/
theorem load (D : Finset V) (sz : D.card = 12) (f : V → ℕ)
    (top : ∀ x ∈ D, f x ≤ 10) (many : ∀ x ∈ D, 14 ≤ f x + (nb G D x).card)
    (pair : ∀ x ∈ D, ∀ y ∈ nb G D x, f x + f y ≤ 17) :
    ∑ x ∈ D, f x ≤ 108 := by
  obtain ⟨z,zd,m⟩ := exists_max_image D f (card_pos.mp (by omega))
  by_cases b : f z ≤ 9
  · have s := sum_le_sum (fun x i => (m x i).trans b)
    rw [sum_const,smul_eq_mul,sz] at s
    exact s
  have d := top z zd
  have n := many z zd
  have s : ∑ x ∈ nb G D z, f x ≤ ∑ _ ∈ nb G D z, 7 := by
    apply sum_le_sum
    intro x i
    have j := pair z zd x i
    omega
  have t : ∑ x ∈ D \ nb G D z, f x ≤ ∑ _ ∈ D \ nb G D z, 10 :=
    sum_le_sum (fun _ j => top _ (mem_sdiff.mp j).1)
  have a := Nat.add_le_add s t
  rw [← sum_union sdiff_disjoint.symm,union_sdiff_of_subset (included G),sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_sdiff_of_subset (included G),sz] at a
  have u := card_le_card (included G (u:=z) (R:=D))
  omega

omit [DecidableEq V] in
theorem incidences (A B : Finset V) :
    ∑ a ∈ A, (nb G B a).card = ∑ b ∈ B, (nb G A b).card := by
  classical
  have row (x : V) (T : Finset V) : (nb G T x).card =
      ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    have eq : T.filter (fun y => G.Adj x y) = nb G T x := by
      ext y;rw [mem_filter,nbMem]
    rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [show G.Adj a b ↔ G.Adj b a from G.adj_comm a b]

theorem loadBarrier (D : Finset V) (sz : D.card = 12) (sr : R.card = 14)
    (top : ∀ w ∈ D, (nb G R w).card ≤ 10)
    (many : ∀ w ∈ D, 14 ≤ (nb G R w).card + (nb G D w).card)
    (pair : ∀ w ∈ D, ∀ v ∈ nb G D w, (nb G R w).card + (nb G R v).card ≤ 17)
    (meet : ∀ y ∈ R, 13 ≤ (nb G R y).card + (nb G D y).card) :
    74 ≤ ∑ y ∈ R, (nb G R y).card := by
  have upper := load G D sz (fun w => (nb G R w).card) top many pair
  have lower := sum_le_sum meet
  rw [sum_add_distrib,sum_const,smul_eq_mul,sr,incidences G R D] at lower
  omega

#print axioms load
#print axioms incidences
#print axioms loadBarrier
end E628.Link
