import SieveResult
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

/-- An independent sufficient condition. It tests the unlabelled
partitions on a single selected domain and the count of extendible
single-block profiles there. -/
theorem deficit (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (test : Test G W K u f S a M i I)
    (small : let D := core W (cut f i (strip W K u f S)) I a
             (ports G D I a).card < 17 ∨ (partitions G D 5).card < 26 ∨
             (partitions G D 5).card < (ports G D I a).card + 9) :
    Split G W 6 3 := by
  by_contra ns
  obtain ⟨_,m,_,c,w,_⟩ := Sieve.twentySix G rank ns cap kw ck two ur hf test
  rcases small with s|s|s
  · exact s.not_ge m
  · exact s.not_ge w
  exact s.not_ge c

/-- The P63 sum is on other domains. The conjunction is necessary.
No identification of those sums with the new counts is made. -/
theorem combined (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    504 ≤ score G W K u f ∧ Large G W K u f 26 ∧
    ∃ S a M i I, Test G W K u f S a M i I ∧
      let D := core W (cut f i (strip W K u f S)) I a
      rk G D = 5 ∧ 17 ≤ (ports G D I a).card ∧ 9 ≤ (reserved G D a).card ∧
      (ports G D I a).card + 9 ≤ (partitions G D 5).card ∧ 26 ≤ (partitions G D 5).card ∧
      (solos G (insert a D) I).card ≤ 3 * ((partitions G D 5).card - 9) := by
  obtain ⟨p,q⟩ := newMinimum G rank ns cap h fl ur hf
  obtain ⟨S,a,M,i,I,test,_⟩ := Sieve.select G rank ns cap h.1 h.2.1 h.2.2 ur hf
  exact ⟨p,q,S,a,M,i,I,test,Sieve.twentySix G rank ns cap h.1 h.2.1 h.2.2 ur hf test⟩

#print axioms deficit
#print axioms combined
end E628.Sieve
