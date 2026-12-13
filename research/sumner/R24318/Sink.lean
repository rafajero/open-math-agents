import Leaves
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 1700000 in
theorem relocate {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {L Z : Finset W} {o s : W} (ho : o ∈ L) (hs : s ∈ L) (ne : s ≠ o)
    (sink : ∀ j ∈ L, ¬ D.Adj s j) (sep : Disjoint L Z)
    (lt : L.card+Z.card ≤ n) {p : V} {I : Finset V} (pre : ∀ i ∈ I, G.Adj i p)
    (room : max 1 (2*(L.card+Z.card)-4) ≤ I.card) :
    ∃ f : W → V, MapOn D G L f ∧ (∀ i ∈ L, f i ∈ insert p I) ∧
      ∃ K ⊆ I, K.card=Z.card ∧ (∀ y ∈ K, G.Adj (f o) y) ∧ ∀ i ∈ L, f i ∉ K := by
  classical
  have pi : p ∉ I := fun h => tour.1 _ (pre _ h)
  have sz := card_erase_add_one hs
  obtain ⟨f,⟨fi,fa⟩,fm,K,ki,kc,ko,avoid⟩ := extra ih tree tour
    (mem_erase.mpr ⟨ne.symm,ho⟩ : o ∈ L.erase s) (sep.mono_left (erase_subset _ _))
    (by omega) (U:=I) (by omega)
  let g (i : W) := if i=s then p else f i
  have same (i : W) (e : i ≠ s) : g i=f i := if_neg e
  have gp : g s=p := if_pos rfl
  have mem (i : W) (hi : i ∈ L) (e : i ≠ s) : g i ∈ I := by
    rw [same i e]; exact fm i (mem_erase.mpr ⟨e,hi⟩)
  refine ⟨g,⟨?_,?_⟩,?_,K,ki,kc,by rw [same o ne.symm];exact ko,?_⟩
  · intro i hi j hj eq
    by_cases a : i=s
    · rw [a,gp] at eq
      by_cases b : j=s
      · exact a.trans b.symm
      exact (pi (eq.symm ▸ mem j hj b)).elim
    by_cases b : j=s
    · rw [b,gp] at eq; exact (pi (eq ▸ mem i hi a)).elim
    rw [same i a,same j b] at eq
    exact fi i (mem_erase.mpr ⟨a,hi⟩) j (mem_erase.mpr ⟨b,hj⟩) eq
  · intro i hi j hj arc
    have a : i ≠ s := fun e => sink j hj (e ▸ arc)
    by_cases b : j=s
    · rw [b,gp]; exact pre _ (mem i hi a)
    rw [same i a,same j b]
    exact fa i (mem_erase.mpr ⟨a,hi⟩) j (mem_erase.mpr ⟨b,hj⟩) arc
  · intro i hi
    by_cases a : i=s
    · rw [a,gp];exact mem_insert_self _ _
    exact mem_insert_of_mem (mem i hi a)
  intro i hi
  by_cases a : i=s
  · rw [a,gp]; exact fun h => pi (ki h)
  rw [same i a]
  exact avoid i (mem_erase.mpr ⟨a,hi⟩)

#print axioms relocate
end SumnerLowDegree.Leaves
