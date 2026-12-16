import FreezeMax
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

/-- Exact characterization on every induced subset of a restoration.
Membership of all of H and the residual bipartition are both necessary. -/
theorem sixIff (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (mx : MaxThree G W X) (st : Stable G A) (ax : A ⊆ X)
    (c : C ⊆ (W \ X) ∪ A) :
    6 ≤ rk G C ↔ W \ X ⊆ C ∧ rk G (X \ C) ≤ 2 := by
  have cw := c.trans (union_subset sdiff_subset (ax.trans mx.1))
  constructor
  · intro high
    refine ⟨commonCore G ns mx st ax c high,?_⟩
    by_contra! lo
    exact ns ⟨C,cw,high,(Nat.succ_le_of_lt lo).trans (rmono G (sdiff_subset_sdiff mx.1 (Subset.refl _)))⟩
  rintro ⟨all,low⟩
  have cov : W ⊆ C ∪ (X \ C) := by
    intro x i
    by_cases p : x ∈ C
    · exact mem_union_left _ p
    exact mem_union_right _ (mem_sdiff.mpr ⟨by
      by_contra no
      exact p (all (mem_sdiff.mpr ⟨i,no⟩)),p⟩)
  have h := (rmono G cov).trans (runion G _ _)
  omega

/-- Among subsets of the restored class, exactly the independent
odd-cycle transversals give six colours. -/
theorem restoreIff (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (mx : MaxThree G W X) (st : Stable G A) (ax : A ⊆ X) :
    6 ≤ rk G ((W \ X) ∪ A) ↔ rk G (X \ A) ≤ 2 := by
  have eq : X \ ((W \ X) ∪ A) = X \ A := by
    ext y
    simp only [mem_sdiff,mem_union]
    tauto
  rw [sixIff G rank ns mx st ax (Subset.refl _),eq]
  exact and_iff_right subset_union_left

/-- Every point of the common domain is also the pivot of a simple
odd cycle on the opposite, bipartite side of each restoration. -/
theorem reverseCycle (mx : MaxThree G W X) (st : Stable G A)
    (low : rk G (X \ A) ≤ 2) (i : x ∈ W \ X) :
    RingAt G (insert x (X \ A)) x := by
  let B := X \ A
  have no : x ∉ B := fun m => (mem_sdiff.mp i).2 (mem_sdiff.mp m).1
  have high := extra G mx st i
  have stx : Stable G {x} := fun _ a _ b e => e.ne
    ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have b := (runion G {x} B).trans (Nat.add_le_add (stableLow G stx) le_rfl)
  rw [singleton_union] at b
  obtain ⟨g,p,n⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G B).1
  change (B.image g).card = rk G B at n
  change 3 ≤ rk G (insert x B) at high
  change rk G B ≤ 2 at low
  have pv : Pivot G (insert x B) x g (B.image g) := by
    have e : (insert x B).erase x = B := erase_insert no
    exact ⟨high,by rw [e];exact p,by rw [e],by omega⟩
  exact (ring G pv).1

#print axioms sixIff
#print axioms restoreIff
#print axioms reverseCycle
end E628.Freeze
