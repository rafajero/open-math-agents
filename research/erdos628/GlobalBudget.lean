import GlobalCapacity
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P67. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

noncomputable def total (W : Finset V) (h : V) (L : Finset (Finset V)) :=
  ∑ A ∈ powersetCard 3 (Sieve.region G W h L), (support G W L (insert h A)).card

/-- Each chosen entry containing h spends its four triples. No
minimality, criticality, or ambient nonsplitting is used. -/
theorem budget (ok : ∀ T ∈ L, ∃ B ∈ feasible G W T, h ∈ B) :
    4 * L.card ≤ total G W h L := by
  classical
  choose! F a b using ok
  let J := powersetCard 3 (Sieve.region G W h L)
  let A := fun T => (F T).erase h
  have one (T) (i : T ∈ L) : (J.filter fun D => D ⊆ A T).card = 4 := by
    obtain ⟨g,w⟩ := witnessOf G (a T i)
    have sub : A T ⊆ Sieve.region G W h L :=
      fun _ j => mem_biUnion.mpr ⟨T,i,erase_subset_erase h w.inside j⟩
    have e : J.filter (fun D => D ⊆ A T) = powersetCard 3 (A T) := by
      ext D
      simp only [J,mem_filter,mem_powersetCard]
      exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨p.1.trans sub,p.2⟩,p.1⟩⟩
    rw [e,card_powersetCard]
    unfold A
    rw [card_erase_of_mem (b T i),w.count]
    decide
  have l : ∀ D ∈ J, (L.filter fun T => D ⊆ A T).card ≤ (support G W L (insert h D)).card := by
    intro D _
    apply card_le_card
    intro T j
    obtain ⟨i,d⟩ := mem_filter.mp j
    exact (suppMem G).mpr ⟨i,F T,a T i,insert_subset (b T i) (d.trans (erase_subset _ _))⟩
  refine le_trans ?_ (sum_le_sum l)
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl one]
  simp [Nat.mul_comm]

theorem deficit (big : 22 ≤ L.card) (low : total G W h L ≤ 87) :
    ∃ T ∈ L, ∀ B ∈ feasible G W T, h ∉ B := by
  by_contra! ok
  have b := budget G ok
  omega

theorem budgetWin (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ common G W T)
    (big : 22 ≤ L.card) (low : total G W h L ≤ 87) : Split G W 6 3 := by
  obtain ⟨T,i,e⟩ := deficit G big low
  exact anchorWin G rank cap (all T i).1 (all T i).2 e

#print axioms budget
#print axioms deficit
#print axioms budgetWin
end E628.Global
