import Exclusion
import Axis0
import Axis1
import Axis2
import Axis3
import Axis4
import Axis5

namespace A000166.Quad.R16
open R13 R14 R15

def list36 := psAxis0 ++ psAxis1 ++ psAxis2 ++ psAxis3 ++ psAxis4 ++ psAxis5

theorem list36_ok : list36.all (atPoint block) = true := by
  rw [← allRowsEq]
  simp only [list36,List.all_append,okAxis0,okAxis1,okAxis2,okAxis3,okAxis4,okAxis5]
  rfl

def gate (a b c d : ℕ) : Bool :=
  !(early a b c d) || done36.contains (a,b,c,d) || list36.contains (a,b,c,d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem gate_ok : ∀ x : Fin 36, gate x 0 0 0 ∧ gate 0 x 0 0 ∧ gate 0 0 x 0 ∧ gate 0 0 0 x := by
  unfold gate
  decide +kernel

theorem avoidAxis (i j k l : ℕ) (hc : Candidate i j k l) :
    ¬ axis (i%36) (j%36) (k%36) (l%36) := by
  intro ha
  have h : gate (i%36) (j%36) (k%36) (l%36) := by
    rcases ha with ⟨a,b,c⟩ | ⟨a,b,d⟩ | ⟨a,c,d⟩ | ⟨b,c,d⟩
    · rw [a,b,c]; exact (gate_ok ⟨_,Nat.mod_lt l (by decide)⟩).2.2.2
    · rw [a,b,d]; exact (gate_ok ⟨_,Nat.mod_lt k (by decide)⟩).2.2.1
    · rw [a,c,d]; exact (gate_ok ⟨_,Nat.mod_lt j (by decide)⟩).2.1
    · rw [b,c,d]; exact (gate_ok ⟨_,Nat.mod_lt i (by decide)⟩).1
  simp only [gate,early_hit _ _ _ _ hc,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  have hm := h.resolve_left (avoid36 _ _ _ _ hc)
  exact excludeBlock hc (point_get block list36 list36_ok _ _ _ _ hm)

/-- At most one of the four multiplicities is nonzero modulo 36. -/
def onAxis (u : ℕ) :=
  axis (u.factorization 5 % 36) (u.factorization 7 % 36)
    (u.factorization 13 % 36) (u.factorization 17 % 36)

theorem square_iff_axis (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) (ha : onAxis u) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 := by
  constructor
  · rintro ⟨a,hs⟩
    by_contra ne
    have hf := factor17 u a (by omega) hs (fun p h hd => by have := hp p h hd; omega)
    have ht : 1 < product17 u := by omega
    have he : numDerangements (3 * (product17 u)^2 + 1) = a^2 := by rw [← hf,hs]
    unfold product17 at ht he
    exact avoidAxis _ _ _ _ (candidate17 _ _ _ _ a ht he) ha
  · rintro rfl
    exact ⟨3,by decide⟩

def Rest16 := ∀ a b c d : ℕ, a < 36 → b < 36 → c < 36 → d < 36 →
    at36 a b c d → early a b c d = true → survivors a b c d →
    ¬ axis a b c d → (a,b,c,d) ∉ new36 → (∀ z ∈ grid, ¬ inside a b c d z) →
    preparedBlock allRows a b c d = true

theorem finish16 (h : Rest16) : FrontCover := by
  apply close36
  intro i j k l hc
  have hs : survivors (i%36) (j%36) (k%36) (l%36) := by
    simp only [survivors,Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 36),Nat.mod_mod]
    exact ⟨avoid12 i j k l hc,avoid36 i j k l hc⟩
  rw [← allRowsEq]
  exact h _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (reach36 _ _ _ _ hc)
    (early_hit _ _ _ _ hc) hs (avoidAxis _ _ _ _ hc) (noNew _ _ _ _ hc) (avoidGrid _ _ _ _ hc)

end A000166.Quad.R16
