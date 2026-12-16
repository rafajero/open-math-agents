import FreezeQuota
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

/-- Each stable set in the common complement forces its own quota on
one fixed smaller domain, separately for each odd-cycle transversal. -/
theorem stableQuota (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (mx : MaxThree G W X) (st : Stable G A) (ax : A ⊆ X) (lo : rk G (X \ A) ≤ 2)
    (ind : Stable G I) (ih : I ⊆ W \ X) :
    I.card ≤ (partitions G (((W \ X) ∪ A) \ I) 5).card := by
  refine quota G ind (ih.trans subset_union_left) ((restoreIff G rank ns mx st ax).mpr lo) ?_
  intro y m
  by_contra! high
  exact ns (omitWin G mx st ax (ih m) high)


theorem triangleQuota (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (mx : MaxThree G W X) (st : Stable G A) (ax : A ⊆ X) (lo : rk G (X \ A) ≤ 2)
    (q : Target G W 3 Q) (qx : Q ⊆ X) :
    (common G W Q).card ≤ (partitions G (((W \ X) ∪ A) \ common G W Q) 5).card :=
  stableQuota G rank ns mx st ax lo (Ink.stable G q.1 q.2.1 q.2.2 cap)
    (Turn.outside G q qx mx.2.1)

/-- A strict deficit suffices. This statement assumes neither failure
of the partition nor a global bound on clique size. -/
theorem deficitWin (rank : rk G W = 8)
    (mx : MaxThree G W X) (st : Stable G A) (ax : A ⊆ X) (lo : rk G (X \ A) ≤ 2)
    (ind : Stable G I) (ih : I ⊆ W \ X)
    (deficit : (partitions G (((W \ X) ∪ A) \ I) 5).card < I.card) :
    Split G W 6 3 := by
  by_contra ns
  exact (Nat.not_lt_of_ge (stableQuota G rank ns mx st ax lo ind ih)) deficit

#print axioms stableQuota
#print axioms triangleQuota
#print axioms deficitWin
end E628.Freeze
