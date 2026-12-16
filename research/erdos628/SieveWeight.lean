import SieveWindow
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

theorem heavy (edges₀ : Edges G W Y U a M)
    (l : Stable G B) (r : Stable G (U \ B)) (sub : B ⊆ U) :
    ∃ I ⊆ U, Stable G I ∧ 2*M.card ≤ (marks G W I M).card ∧ (I = B ∨ I = U \ B) := by
  classical
  have b : ∀ R ∈ M, 4 ≤ (B ∩ common G W R).card + ((U \ B) ∩ common G W R).card := by
    intro R j
    refine (edges₀ R j).2.2.2.trans ?_
    have inc : U ∩ common G W R ⊆ (B ∩ common G W R) ∪ ((U \ B) ∩ common G W R) := by
      intro x i
      simp only [mem_inter,mem_sdiff,mem_union] at *
      tauto
    exact (card_le_card inc).trans (card_union_le _ _)
  have t := sum_le_sum b
  rw [sum_const,smul_eq_mul,sum_add_distrib] at t
  by_cases h : 2*M.card ≤ (marks G W B M).card
  · exact ⟨B,sub,l,h,Or.inl rfl⟩
  refine ⟨_,sdiff_subset,r,?_,Or.inr rfl⟩
  unfold marks at h ⊢
  rw [card_sigma] at h ⊢
  omega

def core (W Y I : Finset V) (a : V) := W \ (Y ∪ insert a I)

theorem ledgers (sys : System G W 5 3 P B₀) (ed : Edges G W Y U a M)
    (aw : a ∈ W) (iw : I ⊆ W) (an : a ∉ I) (ind : Stable G (insert a I))
    (apart : Disjoint Y I) (lo : rk G Y ≤ 2) :
    M.card ≤ (reserved G (core W Y I a) a).card ∧
    (marks G W I M).card ≤ (ports G (core W Y I a) I a).card := by
  have sm : rk G (Y ∪ insert a I) ≤ 3 :=
    (runion G _ _).trans (Nat.add_le_add lo (stableLow G ind))
  constructor
  · apply chargeEnd G sys sm aw
    intro R m
    obtain ⟨q,s,c,_⟩ := ed R m
    have n := (mem_sdiff.mp ((commonMem G).mp c).1).2
    refine ⟨n,⟨insert_subset aw q.1,cliqueAdd G q.2.1 c,?_⟩,
      insert_subset (mem_union_right _ (mem_insert_self _ _)) (s.trans subset_union_left)⟩
    rw [card_insert_of_notMem n,q.2.2]
  refine chargeMarks G sys sm aw iw an ?_ ((subset_insert _ _).trans subset_union_right)
  intro R m
  obtain ⟨q,s,c,_⟩ := ed R m
  exact ⟨(mem_sdiff.mp ((commonMem G).mp c).1).2,Disjoint.mono_left s apart,
    q,s.trans subset_union_left⟩

#print axioms heavy
#print axioms ledgers
end E628.Sieve
