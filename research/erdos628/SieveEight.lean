import SieveProject
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P65. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Sieve
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Freeze
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

theorem twice (m : ℕ) : 4*m ≤ m*m + 4 := by
  by_cases h : 4 ≤ m
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
  have q : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases q with rfl|rfl|rfl|rfl <;> decide

omit [Fintype V] in
theorem eight (f : V → Fin 5) (n : S.card = 3) (b : 22 ≤ M.card) :
    ∃ i ∈ S, 8 ≤ (M.image (cut f i)).card := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp n
  by_contra! bad
  have l := Nat.le_of_lt_succ (bad i (by simp))
  have u := Nat.le_of_lt_succ (bad j (by simp))
  have v := Nat.le_of_lt_succ (bad k (by simp))
  have t := (squares M f ij ik jk).trans (Nat.mul_le_mul u v)
  have q := sum_le_sum (s:=M.image (cut f i))
    fun R _ => twice (M.filter fun Q => cut f i Q = R).card
  have into : (↑M : Set (Finset V)).MapsTo (cut f i) (M.image (cut f i)) :=
    fun _ h => mem_image_of_mem _ h
  have e : ∀ m : ℕ, 4*m = m + m + m + m := fun _ => by omega
  simp only [e,sum_add_distrib,← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul] at q
  omega

#print axioms twice
#print axioms eight
end E628.Sieve
