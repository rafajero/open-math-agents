import GlobalCharge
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
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
noncomputable def subtotal (W K : Finset V) (u : V) (f : V → Fin 5) :=
  ∑ i, ∑ j ∈ univ.erase i, (charged G W (Trio.overlap G W K u f i j)).card

theorem filteredBound (sys : System G W 5 3 P F) (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    2 * vol G K ((common G W K).erase u) (far G W K) +
      vol G K (far G W K) (far G W K) ≤ subtotal G W K u f := by
  have sub : (common G W K).erase u ⊆ (W \ K).erase u := fun _ m =>
    mem_erase.mpr ⟨(mem_erase.mp m).1,((commonMem G).mp (mem_erase.mp m).2).1⟩
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
    (fun _ a => (payAt G sys cap kw two ur hf (mem_erase.mp a).1)))
  simp only [sum_add_distrib] at z
  rw [transpose (Sync.demand G W K u f),internal G W K u f,feeSum G ur hf sub,
    feeSum G ur hf (farSub G ur)] at z
  rw [two_mul]
  exact z

theorem belowScore (s : System G W 5 3 P F) (K : Finset V) (u : V) (f : V → Fin 5) :
    subtotal G W K u f ≤ score G W K u f := by
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card (chargedSub G s _)

theorem filtered504 (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (k' : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    504 ≤ subtotal G W K u f ∧ subtotal G W K u f ≤ score G W K u f := by
  obtain ⟨P,F,s⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  exact ⟨(Turn.raised G fl rank ns cap k'.1 k'.2.1 k'.2.2 ur).trans
    (filteredBound G s cap k'.1 k'.2.2 ur hf),belowScore G s K u f⟩

theorem subtotalWin (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (k' : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (small : subtotal G W K u f ≤ 503) : Split G W 6 3 := by
  by_contra ns
  exact (Nat.not_succ_le_self 503) ((filtered504 G rank ns cap k' fl ur hf).1.trans small)

#print axioms filteredBound
#print axioms belowScore
#print axioms filtered504
#print axioms subtotalWin
end E628.Global
