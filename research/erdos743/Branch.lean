import Residual
/-!
Erdős 743 P6. Degree counting after the consolidated note.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
-/
namespace E743.Branch
open Finset
variable {V : Type}

/-- Summing the local excess of degree above two over the donor vertices. -/
theorem pressure (D : Finset V) (s excess leaf : V → ℕ) (m k : ℕ)
    (balance : ∀ v ∈ D, 2*s v + excess v = m-1 + leaf v)
    (poor : ∀ v ∈ D, 2*s v + k ≤ m-1) :
    D.card*k + (∑ v ∈ D, leaf v) ≤ ∑ v ∈ D, excess v := by
  have b : (∑ _v ∈ D, k) = D.card*k := by simp
  rw [← b, ← sum_add_distrib]
  exact sum_le_sum fun v hv => by have := balance v hv; have := poor v hv; omega

/-- Combining the leaf cut and the pressure estimate for the ordinary prefix. -/
theorem three (m t L B k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (cut : L ≤ t*(m-t)) (charge : 2*(m-2) + t*k ≤ L) (total : t*k ≤ B) :
    3 ≤ t ∧ 3*k ≤ B := by
  have a : t ≠ 0 := by rintro rfl; simp at cut; omega
  have b : t ≠ 1 := by rintro rfl; simp at cut charge; omega
  have c : t ≠ 2 := by rintro rfl; omega
  have h : 3 ≤ t := by omega
  exact ⟨h,(Nat.mul_le_mul_right k h).trans total⟩
end E743.Branch
