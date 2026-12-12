import FanReservoir
open Finset
namespace SumnerLowDegree.SharedSlots

variable {I V : Type} [DecidableEq V]
def mass (t : I → ℕ) (xs : List I) := (xs.map t).sum

/-- Minimum slack needed when blocks are processed in this order. -/
def spare (t e : I → ℕ) : List I → ℕ
  | [] => 0
  | i :: xs => max (e i - mass t xs) (spare t e xs)

inductive Packed (t : I → ℕ) (ok : I → Finset V → Prop) :
    List I → Finset V → Prop
  | nil (S : Finset V) : Packed t ok [] S
  | cons {i xs S A} (sub : A ⊆ S) (size : A.card = t i) (valid : ok i A)
      (rest : Packed t ok xs (S \ A)) : Packed t ok (i :: xs) S

theorem pack (t e : I → ℕ) (ok : I → Finset V → Prop)
    (place : ∀ i (U : Finset V), t i + e i ≤ U.card →
      ∃ A ⊆ U, A.card = t i ∧ ok i A)
    (xs : List I) (S : Finset V) (room : mass t xs + spare t e xs ≤ S.card) :
    Packed t ok xs S := by
  induction xs generalizing S with
  | nil => exact .nil S
  | cons i xs ih =>
    rw [spare, show mass t (i :: xs) = t i + mass t xs by simp [mass]] at room
    obtain ⟨A, sub, size, valid⟩ := place i S (by omega)
    apply Packed.cons sub size valid
    apply ih
    rw [card_sdiff_of_subset sub, size]
    omega

theorem spare_le (t e : I → ℕ) (xs : List I) : spare t e xs ≤ mass e xs := by
  induction xs with
  | nil => simp [spare,mass]
  | cons i xs ih =>
    rw [spare, show mass e (i :: xs) = e i + mass e xs by simp [mass]]
    omega

theorem strict_saving (t e : I → ℕ) (i : I) (xs : List I)
    (branch : 0 < e i) (other : 0 < mass t xs) :
    spare t e (i :: xs) + 1 ≤ mass e (i :: xs) := by
  have := spare_le t e xs
  rw [spare, show mass e (i :: xs) = e i + mass e xs by simp [mass]]
  omega

theorem compressed_budget {n a old new : ℕ} (size : a ≤ n + new)
    (tight : 2 * old ≤ a + 1) (saving : new < old) :
    n + new + (n + new - a) - 1 ≤ 2*n - 2 := by omega

#print axioms pack
#print axioms spare_le
#print axioms strict_saving
#print axioms compressed_budget
end SumnerLowDegree.SharedSlots
