/- Erdős 580, OH19. Rafael Jerônimo de Lima e Silva with Codex.
Auxiliaries for disjoint links, without an assertion of full embedding. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace E580.OH19
open Finset

/-- Outside a maximal inexpensive union there is strict weighted Hall slack. -/
theorem reserveUnion {I V : Type*} [DecidableEq I] [DecidableEq V]
    (s : Finset I) (N : I → Finset V) (w : I → ℕ) :
    ∃ x ⊆ s, (x.biUnion N).card ≤ ∑ i ∈ x, w i ∧
    ∀ y ⊆ s \ x, y.Nonempty →
      (∑ i ∈ y, w i) < (y.biUnion N \ x.biUnion N).card := by
  let F := s.powerset.filter fun t => (t.biUnion N).card ≤ ∑ i ∈ t, w i
  have ne : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨x, hx, best⟩ := F.exists_max_image card ne
  obtain ⟨xs, cost⟩ := mem_filter.mp hx
  have sub := mem_powerset.mp xs
  refine ⟨x, sub, cost, ?_⟩
  intro y ys hy
  have dis : Disjoint x y := disjoint_sdiff.mono_right ys
  by_contra! bad
  have step : x ∪ y ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub (ys.trans sdiff_subset)), ?_⟩
    rw [union_biUnion, sum_union dis, union_comm]
    have u := card_union_add_card_inter (y.biUnion N) (x.biUnion N)
    have v := card_sdiff_add_card_inter (y.biUnion N) (x.biUnion N)
    omega
  have z := best _ step
  rw [card_union_of_disjoint dis] at z
  have := card_pos.mpr hy
  omega

/-- Locked paid columns consume part of the total miss budget. -/
theorem lockedMiss {V : Type*} [DecidableEq V] (paid free locked hits : Finset V)
    (D h : ℕ) (apart : Disjoint paid free) (sub : locked ⊆ paid)
    (blocked : Disjoint locked hits) (few : paid.card ≤ locked.card + h)
    (budget : ((paid ∪ free) \ hits).card ≤ D) :
    (free \ hits).card + paid.card ≤ D + h := by
  have incl : locked ∪ (free \ hits) ⊆ (paid ∪ free) \ hits := by
    intro x hx
    rcases mem_union.mp hx with hl | hf
    · exact mem_sdiff.mpr ⟨mem_union_left _ (sub hl), disjoint_left.mp blocked hl⟩
    · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hf).1, (mem_sdiff.mp hf).2⟩
  have z := (card_le_card incl).trans budget
  rw [card_union_of_disjoint ((apart.mono_left sub).mono_right sdiff_subset)] at z
  omega

/-- Mixed-column inequality with a charge only for unlocked groups. -/
theorem releaseBudget (a b j r h k : ℕ) (two : 2 ≤ k) (small : b ≤ 2*h)
    (groups : 2*j ≤ a) (size : 32*k*(r+1) ≤ a) (loss : 8*b+8*r ≤ a) :
    (k-1)*(a+b-j+h) < (k+h)*(a-b-j-r) := by
  let d := a-b-j-r
  have hd : 8*k*(r+1) ≤ d := by
    have : 4 * (8*k*(r+1)) ≤ a := by nlinarith
    omega
  have u : (k-1)*(2*b+r+h) < (h+1)*d := by
    have z : 2*b+r+h < (h+1)*(8*(r+1)) := by nlinarith
    have t := Nat.mul_lt_mul_of_pos_left z (show 0 < k by omega)
    nlinarith [Nat.mul_le_mul_right (2*b+r+h) (show k-1 ≤ k by omega),
      Nat.mul_le_mul_left (h+1) hd]
  have e : a+b-j+h = d + (2*b+r+h) := by omega
  rw [e, Nat.mul_add]
  change _ < (k+h)*d
  nlinarith [congrArg (fun x => x*d) (show k-1+(h+1)=k+h by omega)]

/-- Incidence bound from peeling when no rich core survives. -/
theorem fewRich (a r K n d : ℕ) (pos : 0 < K) (room : 8*r ≤ a) (ha : 0 < a)
    (edges : n*(a+d) ≤ 2*r*(K+n))
    (degrees : K*K ≤ 2*K*(a+d)+K*n) : n ≤ 8*r := by
  have h : K ≤ 2*(a+d)+n := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith
  by_contra! gt
  nlinarith [Nat.mul_le_mul_left (2*r) h,
    Nat.mul_le_mul_left n room, Nat.mul_lt_mul_of_pos_right gt (show 0 < a+d by omega)]

/-- A whole satellite can be assigned a temporary surplus of seven L. -/
theorem satelliteBudget (a b j r h p L : ℕ) (spare : 14*L ≤ h) (pos : 0 < h)
    (small : b ≤ 2*h) (groups : 2*j ≤ a) (mass : p ≤ 16*b)
    (wide : 512*(b+r) ≤ a) (width : 0 < a) (l : 7*L ≤ b) :
    (p+7*L)*(a+b-j+h) < (p+1+h)*(a-b-j-r) := by
  let d := a-b-j-r
  have hd : 3*a ≤ 8*d := by omega
  have left : 16*((p+7*L)*(2*b+r+h)) < 3*h*a := by
    have t := Nat.mul_le_mul (show p+7*L ≤ 17*b by omega) (show 2*b+r+h ≤ 5*h+r by omega)
    nlinarith [Nat.mul_le_mul_right r small, Nat.mul_le_mul_left h wide,
      Nat.mul_pos pos width]
  have e : a+b-j+h = d + (2*b+r+h) := by omega
  rw [e, Nat.mul_add]
  change _ < (p+1+h)*d
  nlinarith [Nat.mul_le_mul_left h hd, Nat.mul_le_mul_right d spare]

end E580.OH19
