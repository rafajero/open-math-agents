import CommonCore
/- Erdős 628 P53. Rafael Jerônimo (@rafajero) with Codex.
   The two sides are not assumed connected. -/
namespace E628.Peel
open Finset E628.Block E628.Partners E628.Second
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B X I : Finset V} {a : ℕ}

omit [Fintype V] in
theorem unite (sa : Stable G A) (sb : Stable G B)
    (anti : ∀ u ∈ A, ∀ t ∈ B, ¬ G.Adj u t) : Stable G (A ∪ B) := by
  intro s ss t tt e
  rcases mem_union.mp ss with p|p <;> rcases mem_union.mp tt with q|q
  · exact sa _ p _ q e
  · exact anti _ p _ q e
  · exact anti _ q _ p e.symm
  · exact sb _ p _ q e

theorem clean (rank : rk G W = a + 2) (ha : 1 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (far : I ⊆ X \ layer G B X) (si : Stable G I) :
    a + 1 ≤ rk G (X \ I) := by
  have no : ∀ s ∈ B, ∀ t ∈ I, ¬ G.Adj s t := by
    intro s ss t ti e
    obtain ⟨th,nt⟩ := mem_sdiff.mp (far ti)
    exact nt ((Second.mem G).mpr ⟨th,s,ss,e⟩)
  have both := unite G sb si no
  by_contra! bad
  have up : rk G ((X \ I) ∪ A) ≤ a :=
    Quiet.spare G (Nat.le_of_lt_succ bad) sa (J:=∅)
      (fun u hu t ht e => False.elim (anti u hu t (mem_sdiff.mp ht).1 e)) (by simp;omega)
  have cov : W ⊆ ((X \ I) ∪ A) ∪ (B ∪ I) := by
    rw [he]
    intro z hz
    simp only [mem_sdiff,mem_union]
    tauto
  have b := (rmono G cov).trans (runion G _ _)
  have c := stableLow G both
  omega

theorem outside (rank : rk G W = a + 2) (ha : 1 ≤ a)
    (sa : Stable G A) (sb : Stable G B) (he : X = W \ (A ∪ B))
    (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t) : a + 1 ≤ rk G X := by
  simpa using clean G rank ha sa sb he anti (empty_subset _) (by simp [Stable])
#print axioms unite
#print axioms clean
#print axioms outside
end E628.Peel
