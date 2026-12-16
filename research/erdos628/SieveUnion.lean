import FreezeCount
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

/- Two independent sets agreeing on the first side of a bipartite
graph have independent union. -/
omit [Fintype V] in
theorem glue (st : Stable G (U \ B)) (c : C ⊆ U) (d : D ⊆ U)
    (p : Stable G C) (q : Stable G D) (eq : C ∩ B = D ∩ B) :
    Stable G (C ∪ D) := by
  have cross : ∀ x ∈ C, ∀ y ∈ D, ¬ G.Adj x y := by
    intro x i y j
    by_cases a : x ∈ B
    · exact q _ (mem_inter.mp (eq ▸ (mem_inter.mpr ⟨i,a⟩ : x ∈ C ∩ B) : x ∈ D ∩ B)).1 _ j
    by_cases b : y ∈ B
    · exact p _ i _ (mem_inter.mp (eq.symm ▸ (mem_inter.mpr ⟨j,b⟩ : y ∈ D ∩ B) : y ∈ C ∩ B)).1
    exact st _ (mem_sdiff.mpr ⟨c i,a⟩) _ (mem_sdiff.mpr ⟨d j,b⟩)
  intro x i y j e
  rcases mem_union.mp i with ix|ix <;> rcases mem_union.mp j with iy|iy
  · exact p _ ix _ iy e
  · exact cross _ ix _ iy e
  · exact cross _ iy _ ix e.symm
  · exact q _ ix _ iy e

/- Either a whole side is large, or two full neighbourhoods
with the same trace on that side can be united. -/
omit [Fintype V] in
theorem pool {N : Finset V → Finset V} {m : ℕ}
    (left : B ⊆ U) (l : Stable G B) (r : Stable G (U \ B))
    (sub : ∀ Q ∈ M, N Q ⊆ U) (ind : ∀ Q ∈ M, Stable G (N Q))
    (sz : ∀ Q ∈ M, m ≤ (N Q).card) (inj : Set.InjOn N (M : Set (Finset V)))
    (many : 2 ^ m < M.card) :
    ∃ I ⊆ U, Stable G I ∧ m < I.card ∧
      (I = B ∨ ∃ Q ∈ M, ∃ T ∈ M, Q ≠ T ∧ I = N Q ∪ N T) := by
  by_cases b : m < B.card
  · exact ⟨B,left,l,b,Or.inl rfl⟩
  let t := fun Q => N Q ∩ B
  have n : ¬ Set.InjOn t (M : Set (Finset V)) := by
    intro h
    have a : M.image t ⊆ B.powerset := by
      intro x i
      obtain ⟨Q,_,rfl⟩ := mem_image.mp i
      exact mem_powerset.mpr inter_subset_right
    have k := card_le_card a
    rw [card_image_of_injOn h,card_powerset] at k
    exact (not_le.mpr many) (k.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt b)))
  unfold Set.InjOn at n
  push Not at n
  obtain ⟨Q,i,T,j,e,ne⟩ := n
  refine ⟨_,union_subset (sub Q i) (sub T j),glue G r (sub Q i) (sub T j) (ind Q i) (ind T j) e,
    ?_,Or.inr ⟨Q,i,T,j,ne,rfl⟩⟩
  by_contra! small
  have a := eq_of_subset_of_card_le (s:=N Q) (t:=N Q ∪ N T) subset_union_left
    (small.trans (sz Q i))
  have d := eq_of_subset_of_card_le (s:=N T) (t:=N Q ∪ N T) subset_union_right
    (small.trans (sz T j))
  exact ne (inj i j (a.trans d.symm))

#print axioms glue
#print axioms pool
end E628.Sieve
