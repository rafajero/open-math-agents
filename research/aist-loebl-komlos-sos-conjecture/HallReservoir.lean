import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/- Erdős 580, OH09.2. Rafael Jerônimo de Lima e Silva with Codex.
   The harmonic maximization argument was proposed by rev09. -/
namespace E580.OH09
open Finset

def H (n : ℕ) : ℚ := ∑ k ∈ range n, ((k : ℚ) + 1)⁻¹

theorem Hsucc (n : ℕ) : H (n+1) = H n + ((n : ℚ)+1)⁻¹ := by
  simp only [H, sum_range_succ]

variable {I V : Type*} [DecidableEq V]

def degree (A : I → Finset V) (R : Finset I) (w : V) :=
  (R.filter fun i => w ∈ A i).card

def potential (A : I → Finset V) (U : Finset V) (R : Finset I) : ℚ :=
  ∑ w ∈ U, H (degree A R w)

def gain (A : I → Finset V) (U : Finset V) (R : Finset I) (x : I) : ℚ :=
  ∑ w ∈ U, if w ∈ A x then ((degree A R w : ℚ)+1)⁻¹ else 0

def loss (A : I → Finset V) (U : Finset V) (R : Finset I) (y : I) : ℚ :=
  ∑ w ∈ U, if w ∈ A y then (degree A R w : ℚ)⁻¹ else 0

theorem loss_sum (A : I → Finset V) (U : Finset V) (R : Finset I) :
    ∑ y ∈ R, loss A U R y ≤ (U.card : ℚ) := by
  unfold loss
  rw [sum_comm]
  calc
    _ ≤ ∑ _w ∈ U, (1 : ℚ) := by
      apply sum_le_sum
      intro w _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change (degree A R w : ℚ) * (degree A R w : ℚ)⁻¹ ≤ 1
      by_cases h : (degree A R w : ℚ) = 0
      · simp [h]
      · exact (mul_inv_cancel₀ h).le
    _ = _ := by simp

variable [DecidableEq I]

theorem exchange (A : I → Finset V) (U : Finset V) (R : Finset I)
    {x y : I} (hx : x ∉ R) (hy : y ∈ R) :
    gain A U R x - loss A U R y ≤
    potential A U (insert x (R.erase y)) - potential A U R := by
  unfold gain loss potential
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  have newRow : x ∉ (R.erase y).filter (fun i => w ∈ A i) :=
    fun h => hx (mem_of_mem_erase (mem_filter.mp h).1)
  have add : degree A (insert x (R.erase y)) w =
      if w ∈ A x then degree A (R.erase y) w + 1 else degree A (R.erase y) w := by
    unfold degree
    rw [filter_insert]
    split
    · exact card_insert_of_notMem newRow
    · rfl
  rw [add]
  by_cases wy : w ∈ A y
  · have del : degree A (R.erase y) w + 1 = degree A R w := by
      unfold degree
      rw [filter_erase]
      exact card_erase_add_one (mem_filter.mpr ⟨hy,wy⟩)
    rw [← del, Hsucc, Nat.cast_add, Nat.cast_one, if_pos wy]
    by_cases wx : w ∈ A x
    · simp only [if_pos wx, Hsucc, sub_self, sub_nonpos]
      exact inv_anti₀ (by exact_mod_cast Nat.succ_pos _) (by linarith)
    · simp only [if_neg wx]
      linarith
  · have del : degree A (R.erase y) w = degree A R w := by
      unfold degree
      have no : y ∉ R.filter (fun i => w ∈ A i) := fun h => wy (mem_filter.mp h).2
      rw [filter_erase, erase_eq_of_notMem no]
    rw [del, if_neg wy]
    by_cases wx : w ∈ A x
    · simp only [if_pos wx, Hsucc]
      linarith
    · simp [wx]

theorem reserve_exists (A : I → Finset V) (U : Finset V) (Q : Finset I)
    {v : ℕ} (hv : 0 < v) (room : v ≤ Q.card) :
    ∃ R ⊆ Q, R.card = v ∧
      ∀ x ∈ Q, x ∉ R → gain A U R x ≤ (U.card : ℚ) / v := by
  obtain ⟨R, hR, best⟩ := exists_max_image (powersetCard v Q)
    (potential A U) (powersetCard_nonempty.mpr room)
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hR
  refine ⟨R, sub, size, ?_⟩
  intro x hx ho
  have each : ∀ y ∈ R, gain A U R x ≤ loss A U R y := by
    intro y hy
    have hs : insert x (R.erase y) ∈ powersetCard v Q := by
      apply mem_powersetCard.mpr
      refine ⟨insert_subset hx ((erase_subset _ _).trans sub), ?_⟩
      rw [card_insert_of_notMem (fun h => ho (mem_of_mem_erase h)),
        card_erase_add_one hy, size]
    exact sub_nonpos.mp ((exchange A U R ho hy).trans (sub_nonpos.mpr (best _ hs)))
  have tot := (sum_le_sum each).trans (loss_sum A U R)
  rw [sum_const, nsmul_eq_mul, size, mul_comm] at tot
  exact (le_div_iff₀ (by exact_mod_cast hv : (0 : ℚ) < v)).mpr tot

/-- OH09.2: the outside-row bound is simultaneous and needs no prescribed
    ordering or condition on the frequencies of the original family. -/
theorem harmonicReserve (A : I → Finset V) (U : Finset V) (Q : Finset I)
    {v : ℕ} (hv : 0 < v) (room : v ≤ Q.card)
    (inside : ∀ x ∈ Q, A x ⊆ U) :
    ∃ R ⊆ Q, R.card = v ∧ ∀ x ∈ Q, x ∉ R →
      (∑ w ∈ A x, (((v : ℚ)+1) / ((degree A R w : ℚ)+1) - 1)) ≤
        (U.card : ℚ) - (A x).card + (U.card : ℚ) / v := by
  obtain ⟨R, sub, size, work⟩ := reserve_exists A U Q hv room
  refine ⟨R, sub, size, ?_⟩
  intro x hx ho
  have avg := work x hx ho
  unfold gain at avg
  rw [sum_ite_mem, inter_eq_right.mpr (inside x hx)] at avg
  have pos : (0 : ℚ) < v := by exact_mod_cast hv
  have val := (le_div_iff₀ pos).mp avg
  simp only [div_eq_mul_inv, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [← div_eq_mul_inv]
  nlinarith

end E580.OH09



open Finset

namespace E580.OH10

variable {I V : Type} [DecidableEq V]

theorem popular (A : I → Finset V) (R : Finset I) (U : Finset V)
    (hu : U.Nonempty) {p b : ℕ}
    (dens : ∀ i ∈ R, p * U.card ≤ b * (U ∩ A i).card) :
    ∃ w ∈ U, p * R.card ≤ b * (R.filter fun i => w ∈ A i).card := by
  by_contra! bad
  have lo := sum_le_sum dens
  have hi := sum_lt_sum_of_nonempty hu bad
  have swap : (∑ i ∈ R, (U ∩ A i).card) =
      ∑ w ∈ U, (R.filter fun i => w ∈ A i).card := by
    simp only [← filter_mem_eq_inter, card_filter]
    exact sum_comm
  rw [sum_const, smul_eq_mul, ← mul_sum, swap] at lo
  rw [sum_const, smul_eq_mul, ← mul_sum] at hi
  exact (not_lt_of_ge lo) (hi.trans_eq (by ring))

/-- Choose distinct physical slots with a common set of rows. -/
theorem commonSlots (A : I → Finset V) (R : Finset I) (U : Finset V)
    {p b k d : ℕ} (hb : 0 < b) (hu : k ≤ U.card)
    (mass : d * b ^ k ≤ R.card * p ^ k)
    (dens : ∀ i ∈ R, p * U.card + b * k ≤ b * (U ∩ A i).card) :
    ∃ S ⊆ R, S.card = d ∧ ∃ W ⊆ U, W.card = k ∧ ∀ i ∈ S, W ⊆ A i := by
  induction k generalizing R U with
  | zero =>
    simp only [pow_zero, mul_one] at mass
    obtain ⟨S, hS, hs⟩ := exists_subset_card_eq mass
    exact ⟨S,hS,hs,∅,empty_subset _,card_empty,fun _ _ => empty_subset _⟩
  | succ k ih =>
    obtain ⟨w,hw,hm⟩ := popular A R U (card_pos.mp (by omega)) (p := p) (b := b)
      (fun i hi => (Nat.le_add_right _ _).trans (dens i hi))
    let T := R.filter fun i => w ∈ A i
    have next : d * b ^ k ≤ T.card * p ^ k := by
      apply Nat.le_of_mul_le_mul_right _ hb
      calc
        d * b ^ k * b = d * b ^ (k+1) := by ring
        _ ≤ R.card * p ^ (k+1) := mass
        _ = p * R.card * p ^ k := by ring
        _ ≤ b * T.card * p ^ k := Nat.mul_le_mul_right _ hm
        _ = T.card * p ^ k * b := by ring
    have step : ∀ i ∈ T, p * (U.erase w).card + b * k ≤
        b * (U.erase w ∩ A i).card := by
      intro i hi
      have h0 := dens i (mem_filter.mp hi).1
      have hh : (U ∩ A i).card ≤ (U.erase w ∩ A i).card + 1 := by
        rw [erase_inter]
        exact le_of_eq (card_erase_add_one (mem_inter.mpr ⟨hw,(mem_filter.mp hi).2⟩)).symm
      have h1 := Nat.mul_le_mul_left b hh
      have h2 := Nat.mul_le_mul_left p (card_le_card (erase_subset w U))
      rw [Nat.mul_succ] at h0 h1
      omega
    obtain ⟨S,hS,hs,W,hW,hwc,hall⟩ := ih T (U.erase w)
      (by rw [card_erase_of_mem hw]; omega) next step
    refine ⟨S,hS.trans (filter_subset _ _),hs,insert w W,
      insert_subset hw (hW.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hW h)), hwc]
    · exact fun i hi => insert_subset (mem_filter.mp (hS hi)).2 (hall i hi)

variable [DecidableEq I]

/-- Existence of a sequence of disjoint complete rectangles of prescribed shape. -/
def Rectangles (A : I → Finset V) (d k : ℕ) : ℕ → Finset I → Finset V → Prop
  | 0, _, _ => True
  | n+1, R, U => ∃ S ⊆ R, S.card = d ∧ ∃ W ⊆ U, W.card = k ∧
      (∀ i ∈ S, W ⊆ A i) ∧ Rectangles A d k n (R \ S) (U \ W)

theorem packing (A : I → Finset V) (R : Finset I) (U : Finset V)
    {p b k d n : ℕ} (hb : 0 < b) (hu : k * n ≤ U.card)
    (mass : d * b ^ k ≤ (R.card - d * n) * p ^ k)
    (dens : ∀ i ∈ R, p * U.card + b * (k * n) ≤ b * (U ∩ A i).card) :
    Rectangles A d k n R U := by
  induction n generalizing R U with
  | zero => exact True.intro
  | succ n ih =>
    rw [Nat.mul_succ] at hu mass
    obtain ⟨S,hS,hs,W,hW,hw,good⟩ := commonSlots A R U hb (k := k) (d := d)
      (by omega) (mass.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (by
        intro i hi
        have hh := dens i hi
        rw [Nat.mul_succ, Nat.mul_add] at hh
        omega)
    refine ⟨S,hS,hs,W,hW,hw,good,ih _ _ ?_ ?_ ?_⟩
    · rw [card_sdiff_of_subset hW, hw]
      omega
    · rw [card_sdiff_of_subset hS, hs]
      exact mass.trans (Nat.mul_le_mul_right _ (by omega))
    · intro i hi
      have hh := dens i (mem_sdiff.mp hi).1
      rw [Nat.mul_succ,Nat.mul_add] at hh
      have hh' := card_le_card_sdiff_add_card (s := U ∩ A i) (t := W)
      rw [show (U ∩ A i) \ W = (U \ W) ∩ A i by ext; simp; tauto, hw] at hh'
      have loss := Nat.mul_le_mul_left b hh'
      rw [Nat.mul_add] at loss
      have mono := Nat.mul_le_mul_left p (card_le_card (show U \ W ⊆ U from sdiff_subset))
      omega

theorem secondBranch (x : ℝ) :
    x * (1.560 + 2*x) < (3*x + 0.052) * (0.331 + 2*x) := by
  nlinarith [sq_nonneg (8000*x - 463)]

theorem bags20 (A : I → Finset V) (R : Finset I) (U : Finset V)
    {n : ℕ} (hu : 10 * n ≤ U.card)
    (room : 20 * n + 1000000 ≤ R.card)
    (dens : ∀ i ∈ R, 41 * U.card + 1000 * n ≤ 100 * (U ∩ A i).card) :
    Rectangles A 20 10 n R U := by
  apply packing A R U (p := 41) (b := 100) (by decide) hu
  · exact le_trans (show 20 * 100 ^ 10 ≤ 1000000 * 41 ^ 10 by decide)
      (Nat.mul_le_mul_right _ (by omega))
  · intro i hi
    rw [← Nat.mul_assoc]
    exact dens i hi

end E580.OH10

namespace E580.OH10

/-- A harmonic reservoir admitting disjoint complete rectangles.
The bound on the regularized inverse frequencies holds for every outside
row simultaneously. The rectangles use rows in the reservoir and slots
outside a forbidden set chosen after the reservoir. Row lists may differ
in size. This finite incidence lemma is auxiliary to the tree embedding
problem. It makes no assertion of a full embedding or Hall's condition.
Rafael Jerônimo de Lima e Silva with Codex. Harmonic choice by rev09.
Independent review of the application by rev10. -/
theorem harmonicRectangles {I V : Type} [DecidableEq I] [DecidableEq V]
    (A : I → Finset V) (Q : Finset I) (U : Finset V)
    {v p b k d n t : ℕ} (hv : 0 < v) (room : v ≤ Q.card)
    (inside : ∀ i ∈ Q, A i ⊆ U) (hb : 0 < b) (hu : k * n + t ≤ U.card)
    (mass : d * b ^ k ≤ (v - d * n) * p ^ k)
    (dens : ∀ i ∈ Q, p * U.card + b * (k * n + t) ≤ b * (A i).card) :
    ∃ R ⊆ Q, R.card = v ∧
      (∀ x ∈ Q, x ∉ R →
        (∑ w ∈ A x, (((v : ℚ)+1) / ((E580.OH09.degree A R w : ℚ)+1) - 1)) ≤
          (U.card : ℚ) - (A x).card + (U.card : ℚ) / v) ∧
      ∀ D : Finset V, D.card ≤ t → Rectangles A d k n R (U \ D) := by
  obtain ⟨R,hR,sz,bound⟩ := E580.OH09.harmonicReserve A U Q hv room inside
  refine ⟨R,hR,sz,bound,?_⟩
  intro D hD
  apply packing A R (U \ D) (p := p) hb
  · have := card_le_card_sdiff_add_card (s := U) (t := D)
    omega
  · rw [sz]
    exact mass
  · intro i hi
    have h := dens i (hR hi)
    have eq : (U \ D) ∩ A i = A i \ D := by
      ext w
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨inside i (hR hi) x.1,x.2⟩,x.1⟩⟩
    rw [eq]
    have lost := Nat.mul_le_mul_left b
      (card_le_card_sdiff_add_card (s := A i) (t := D))
    rw [Nat.mul_add] at lost h
    have h1 := Nat.mul_le_mul_left b hD
    have h2 := Nat.mul_le_mul_left p (card_le_card (show U \ D ⊆ U from sdiff_subset))
    omega

end E580.OH10
