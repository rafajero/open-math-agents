import Mathlib.Data.Nat.Bits

namespace SumnerLowDegree.MixedBlock.MedianSeven

def bits : ℕ → ℕ
  | 0 => 0
  | n + 1 => bits n + n

def edge (m i j : ℕ) : Bool :=
  if i < j then m.testBit (bits j + i)
  else i != j && !(m.testBit (bits i + j))

def good (n m : ℕ) : Bool :=
  (List.range n).all fun j => (List.range j).all fun i =>
    let d := j - i
    let range := List.range d
    decide (d ≤ 2 * (range.countP fun k => edge m i (i + 1 + k))) &&
      decide (d ≤ 2 * (range.countP fun k => edge m (i + k) j))

def extend (n m : ℕ) : List ℕ :=
  ((List.range (2 ^ n)).map fun hi => m + hi * 2 ^ bits n).filter (good (n + 1))

def masks : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (masks n).flatMap (extend n)

/-- The first two vertices of the copy play the endpoints of the alternating
path. Its central source and the two sinks come strictly later. -/
def earlyEnds (n m : ℕ) : Bool :=
  let vertices := List.range n
  vertices.any fun a => vertices.any fun e =>
    a < e && vertices.any fun b =>
      e < b && edge m a b && vertices.any fun c =>
        e < c && edge m c b && vertices.any fun d =>
          e < d && b != d && edge m c d && edge m e d

private theorem bits_mono {i j : ℕ} (h : i ≤ j) : bits i ≤ bits j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem edge_prefix {n m i j : ℕ} (hi : i < n) (hj : j < n) :
    edge (m % 2 ^ bits n) i j = edge m i j := by
  unfold edge
  split <;> rename_i h
  · have bound : bits j + i < bits n := calc
      _ < bits (j + 1) := by simp only [bits]; omega
      _ ≤ _ := bits_mono (by omega)
    simp [Nat.testBit_mod_two_pow, bound]
  · by_cases he : i = j
    · simp [he]
    · have bound : bits i + j < bits n := calc
        _ < bits (i + 1) := by simp only [bits]; omega
        _ ≤ _ := bits_mono (by omega)
      simp [Nat.testBit_mod_two_pow, bound]

private theorem good_prefix {n m : ℕ} (h : good (n + 1) m = true) :
    good n (m % 2 ^ bits n) = true := by
  simp only [good, List.all_eq_true] at h ⊢
  intro j hj i hi
  have jn := List.mem_range.mp hj
  have ij := List.mem_range.mp hi
  have hr := h j (List.mem_range.mpr (by omega)) i hi
  have first : ((List.range (j - i)).countP fun k => edge (m % 2 ^ bits n) i (i + 1 + k)) =
      ((List.range (j - i)).countP fun k => edge m i (i + 1 + k)) := by
    apply List.countP_congr
    intro k hk
    have kn := List.mem_range.mp hk
    rw [edge_prefix (by omega) (by omega)]
  have second : ((List.range (j - i)).countP fun k => edge (m % 2 ^ bits n) (i + k) j) =
      ((List.range (j - i)).countP fun k => edge m (i + k) j) := by
    apply List.countP_congr
    intro k hk
    have kn := List.mem_range.mp hk
    rw [edge_prefix (by omega) (by omega)]
  rwa [first, second]

theorem exhaustive {n m : ℕ} (bound : m < 2 ^ bits n) (h : good n m = true) :
    m ∈ masks n := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by simp [bits] at bound; omega
    simp [masks, hm]
  | succ n ih =>
    let lo := m % 2 ^ bits n
    let hi := m / 2 ^ bits n
    have lob : lo < 2 ^ bits n := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hib : hi < 2 ^ n := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      simpa [bits, Nat.pow_add, Nat.mul_comm] using bound
    have eq : lo + hi * 2 ^ bits n = m := by
      simpa [lo, hi, Nat.mul_comm] using Nat.mod_add_div m (2 ^ bits n)
    rw [masks, List.mem_flatMap]
    refine ⟨lo, ih lob (good_prefix h), ?_⟩
    apply List.mem_filter.mpr
    refine ⟨?_, h⟩
    exact List.mem_map.mpr ⟨hi, List.mem_range.mpr hib, eq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem throughFive {m : ℕ} (hm : m ∈ masks 5) :
    (extend 5 m).all (fun m₆ => (extend 6 m₆).all (earlyEnds 7)) = true := by
  have exact_masks : masks 5 = [685, 749, 941, 1005, 701, 765, 829, 893, 957, 1021, 687, 751, 943, 1007, 695, 759, 823, 887, 951, 1015, 703, 767, 831, 895, 959, 1023] := by decide +kernel
  rw [exact_masks] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem seven : (masks 7).all (earlyEnds 7) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  rw [masks, List.mem_flatMap] at hm
  obtain ⟨m₆, h₆, hm⟩ := hm
  rw [masks, List.mem_flatMap] at h₆
  obtain ⟨m₅, h₅, h₆⟩ := h₆
  exact List.all_eq_true.mp (List.all_eq_true.mp (throughFive h₅) m₆ h₆) m hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem six_obstruction : good 6 29503 = true ∧ earlyEnds 6 29503 = false := by
  decide +kernel

theorem all_earlyEnds {m : ℕ} (bound : m < 2 ^ bits 7) (h : good 7 m = true) :
    earlyEnds 7 m = true :=
  List.all_eq_true.mp seven m (exhaustive bound h)

#print axioms exhaustive
#print axioms all_earlyEnds
#print axioms seven
#print axioms six_obstruction
end SumnerLowDegree.MixedBlock.MedianSeven
