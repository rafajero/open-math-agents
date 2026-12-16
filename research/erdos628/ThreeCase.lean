import ThreeSplit
/- Erdős 628 P55. Rafael Jerônimo (@rafajero) with Codex.
   This is the clique-number-at-most-three slice of R2.H2 with one target 3.
   We drop criticality, co-connectivity, the order bound, and the clique gap.
   The statement is not the whole of H2. -/
namespace E628.ThreeCase
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W : Finset V}

/-- Either orientation, with the numerical hypotheses and conclusion of R2.H2. -/
theorem threshold
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 3)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (bal : a + b = rk G W + 1)
    (three : a = 3 ∨ b = 3) :
    ∃ S ⊆ W, a ≤ rk G S ∧ b ≤ rk G (W \ S) := by
  rcases three with rfl|rfl
  · exact (ThreeSplit.split G (by omega) hb cap).2
  · exact (ThreeSplit.split G (by omega) ha cap).1

/-- The residual eight-chromatic profile contains a maximum 4-clique.
Every triangle belongs to at least five distinct extensions. -/
theorem eight (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) :
    (∃ Q ⊆ W, G.IsClique (Q : Set V) ∧ Q.card = 4 ∧
      ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) ∧
    ∀ T ⊆ W, G.IsClique (T : Set V) → T.card = 3 → 5 ≤ (common G W T).card := by
  obtain ⟨⟨Q,qw,cq,four⟩,e⟩ := ThreeSplit.extensions G (a:=6) rank (by decide) ns
  exact ⟨⟨Q,qw,cq,four,by rw [four];exact cap⟩,e⟩
#print axioms threshold
#print axioms eight
end E628.ThreeCase
