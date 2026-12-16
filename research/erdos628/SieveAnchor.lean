import SieveWeight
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

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)

theorem anchored (lo : rk G (J \ ({b,u} : Finset V)) ≤ 3) (ne : b ≠ u) :
    ∃ g, Proper G J g ∧ (J.image g).card ≤ 5 ∧
      (∀ y, g y = g b → y = b) ∧ (∀ y, g y = g u → y = u) := by
  let D := J \ ({b,u} : Finset V)
  obtain ⟨p,m,n⟩ := (color_minimum G D).1
  have c : (D.image p).card ≤ 3 := n.le.trans lo
  let g := fun y => if y = b then 0 else if y = u then 1 else p y + 2
  have sb : ∀ y, g y = g b → y = b := by
    intro y k
    by_contra l
    by_cases t : y = u <;> simp [g,l,t,Ne.symm ne] at k
  have su : ∀ y, g y = g u → y = u := by
    intro y k
    by_contra l
    by_cases t : y = b <;> simp [g,l,t,Ne.symm ne] at k
  have mem : ∀ y ∈ J, y ≠ b → y ≠ u → y ∈ D := fun _ i j k =>
    mem_sdiff.mpr ⟨i,by simp [j,k]⟩
  refine ⟨g,?_,?_,sb,su⟩
  · intro x i y j e same
    by_cases h : x = b
    · exact e.ne (h.trans (sb y (by rw [← same,h])).symm)
    by_cases k : x = u
    · exact e.ne (k.trans (su y (by rw [← same,k])).symm)
    have l : y ≠ b := fun t => h (sb x (same.trans (congrArg g t)))
    have o : y ≠ u := fun t => k (su x (same.trans (congrArg g t)))
    exact m _ (mem x i h k) _ (mem y j l o) e (by simpa [g,h,k,l,o] using same)
  have sub : J.image g ⊆ insert 0 (insert 1 ((D.image p).image fun i => i+2)) := by
    intro v i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    by_cases h : x = b
    · simp [g,h]
    by_cases k : x = u
    · simp [g,k,Ne.symm ne]
    rw [show g x = p x + 2 by simp [g,h,k]]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_image_of_mem _ (mem x j h k))))
  have h := (card_le_card sub).trans (card_insert_le _ _)
  exact h.trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans c) 1)) 1)

#print axioms anchored
end E628.Sieve
