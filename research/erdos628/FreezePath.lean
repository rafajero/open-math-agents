import FreezeReduce
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P64. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Freeze
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

open SimpleGraph SimpleGraph.Walk

omit [Fintype V] in
theorem connect {l m : ℕ} (i : u ∈ D)
    (link : Relation.ReflTransGen (Kempe.Step G D g l m) u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ y ∈ p.support, y ∈ D := by
  have walk : ∃ p : G.Walk u v, ∀ y ∈ p.support, y ∈ D := by
    induction link with
    | refl => exact ⟨.nil,by simpa using i⟩
    | tail _ e ih =>
      obtain ⟨p,t⟩ := ih
      refine ⟨p.concat e.2.2.2.2,?_⟩
      intro y j
      rw [support_concat,List.mem_append,List.mem_singleton] at j
      rcases j with j|rfl
      · exact t y j
      exact e.2.1
  obtain ⟨p,t⟩ := walk
  exact ⟨p.bypass,p.bypass_isPath,fun _ j => t _ (p.support_bypass_subset_support j)⟩

omit [Fintype V] [DecidableEq V] in
theorem parity (pg : Proper G D g) (n : (D.image g).card ≤ 2)
    (p : G.Walk u v) (sub : ∀ y ∈ p.support, y ∈ D) :
    (g u = g v ↔ p.length % 2 = 0) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have ad := sub a (by simp)
    have bd := sub b (by rw [support_cons];exact List.mem_cons_of_mem _ p.start_mem_support)
    have cd := sub c (by rw [support_cons];exact List.mem_cons_of_mem _ p.end_mem_support)
    have t := ih (fun y j => sub y (List.mem_cons_of_mem _ j))
    have ne := pg _ ad _ bd e
    have diff : g a = g c ↔ g b ≠ g c := by
      constructor
      · exact fun h k => ne (h.trans k.symm)
      intro no
      by_contra m
      have z : ({g a,g b,g c} : Finset ℕ) ⊆ D.image g :=
        insert_subset (mem_image_of_mem _ ad) (insert_subset (mem_image_of_mem _ bd)
          (singleton_subset_iff.mpr (mem_image_of_mem _ cd)))
      have w := (card_le_card z).trans n
      simp [ne,m,no] at w
    rw [diff,ne_eq,t,length_cons]
    omega

#print axioms connect
#print axioms parity
end E628.Freeze
