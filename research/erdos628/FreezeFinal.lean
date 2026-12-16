import FreezeBlock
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

theorem maximalFamily (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ Y, MaxThree G W Y ∧ rk G Y = 3 ∧ rk G (W \ Y) = 5 ∧
      (∃ M : Finset (Finset V), 44 ≤ M.card ∧ ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ Y) ∧
      ∀ A ⊆ Y, Stable G A →
       (∀ C ⊆ (W \ Y) ∪ A, 6 ≤ rk G C ↔ W \ Y ⊆ C ∧ rk G (Y \ C) ≤ 2) ∧
       ∀ h ∈ W \ Y, (rk G (Y \ A) ≤ 2 → RingAt G (insert h (Y \ A)) h) ∧
       ∃ g, Proper G ((W \ Y).erase h) g ∧ (((W \ Y).erase h).image g).card ≤ 5 ∧
        ∀ v ∈ A, ¬ Stops G ((W \ Y).erase h) g 5 v := by
  obtain ⟨S,_,rx,_,_,_,M,b,p⟩ := fortyFour G rank ns cap kw ck two ur hf
  have xs : strip W K u f S ⊆ W := sdiff_subset.trans sdiff_subset
  obtain ⟨Y,xy,mx⟩ := enlarge G xs rx.le
  obtain ⟨Q,i⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have inc : ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ Y := fun _ j => ⟨(p _ j).1,(p _ j).2.1.trans xy⟩
  obtain ⟨a,d⟩ := ranks G rank sys mx.2.1 mx.1 (inc Q i).1 (inc Q i).2
  exact ⟨Y,mx,a,d,⟨M,b,inc⟩,fun A sub st => ⟨fun _ c => sixIff G rank ns mx st sub c,
    fun _ j => ⟨fun r => reverseCycle G mx st r j,avoids G ns mx st sub j⟩⟩⟩

#print axioms maximalFamily
end E628.Freeze
