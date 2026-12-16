import SievePrivate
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

/-- A family-wise bound. Candidate sets must come from the matching
triangle. Common neighbours outside U need not be checked by this test. -/
theorem familyQuota (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ M, Target G W 3 T ∧ x ∈ T ∧ T ∩ U = {x}) :
    M.card ≤ (M.biUnion fun T => candidates G W (common G W T) U x).card := by
  have e := fun T (i : T ∈ M) => privateSet G sys cap (all T i).1 (Subset.refl _)
    (all T i).2.1 (all T i).2.2
  apply card_le_card_of_injOn B₀
  · exact fun T i => mem_biUnion.mpr ⟨T,i,(e _ i).1⟩
  intro T i Q j h
  exact (e T i).2.symm.trans ((congrArg (common G W) h).trans (e Q j).2)

theorem familyWin (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ M, Target G W 3 T ∧ x ∈ T ∧ T ∩ U = {x})
    (d : (M.biUnion fun T => candidates G W (common G W T) U x).card < M.card) :
    Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  exact d.not_ge (familyQuota G sys cap all)

theorem binomial (aw : a ∈ W) (au : a ∈ U) (ne : a ≠ x) :
    (candidates G W D U x).card +
      Nat.choose ((nb G D x) ∩ nb G D a).card 5 ≤ Nat.choose (nb G D x).card 5 := by
  classical
  let C := candidates G W D U x
  let B := powersetCard 5 ((nb G D x) ∩ nb G D a)
  have di : Disjoint C B := by
    apply disjoint_left.mpr
    intro R j k
    have sub : R ⊆ nb G D a := (mem_powersetCard.mp k).1.trans inter_subset_right
    have l : a ∈ common G W R := by
      refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨aw,fun m => ?_⟩,fun _ i =>
        ((nbMem G).mp (sub i)).2⟩
      exact (((nbMem G).mp (sub m)).2).ne rfl
    have m : a ∈ common G W R ∩ U := mem_inter.mpr ⟨l,au⟩
    rw [(mem_filter.mp j).2.2] at m
    exact ne (mem_singleton.mp m)
  have le : C ∪ B ⊆ powersetCard 5 (nb G D x) := by
    intro R j
    rcases mem_union.mp j with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨s,n⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨s.trans inter_subset_left,n⟩
  have q := card_le_card le
  rw [card_union_of_disjoint di, card_powersetCard] at q
  rwa [card_powersetCard] at q

#print axioms familyQuota
#print axioms familyWin
#print axioms binomial
end E628.Sieve
