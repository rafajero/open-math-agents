import Mathlib.Data.Finset.Card
namespace Residual
open Finset
theorem evenSite (n l a h : ℕ) (deg : l+2*a+h=2*n+1) (empty : l=0) :
    h%2=1 := by omega

theorem badCap (N E b : ℕ) (big : 4 ≤ N) (few : b ≤ E) (small : E ≤ 2) :
    b*(N-1) < 2*N-4+E + b*(b-1)/2 := by
  have hb : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hb with rfl|rfl|rfl <;> simp <;> omega

theorem exitArc {I V : Type*} (arcs : Finset I) (bad : Finset V)
    (head : I → V) (edge : I → I) (pool : Finset I)
    (maps : ∀ i ∈ arcs, head i ∈ bad → edge i ∈ pool)
    (inj : Set.InjOn edge (↑arcs : Set I)) (room : pool.card < arcs.card) :
    ∃ i ∈ arcs, head i ∉ bad := by
  classical
  by_contra! h
  exact (Nat.not_le_of_lt room) (card_le_card_of_injOn edge (fun i hi => maps i hi (h i hi)) inj)

theorem pairs (N E q l a h lost : ℕ) (deg : l+2*a+h+lost=N-1)
    (branch : h ≤ 3*E) (cost : lost ≤ 6) (room : 2*q+3*E+7 ≤ N) :
    q ≤ a+l/2 := by omega

theorem singlePair (N E M a h l : ℕ) (deg : l+2*a+h=N-1)
    (leaf : l ≤ M) (branch : h ≤ 3*E) (room : M+3*E+8 ≤ N) : 4 ≤ a := by omega
end Residual
