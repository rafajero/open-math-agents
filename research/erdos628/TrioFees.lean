import TrioShare
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

theorem feeSum (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (sub : R ⊆ (W \ K).erase u) :
    (∑ i, ∑ j ∈ univ.erase i, fee G K R (far G W K) f i j) =
      vol G K R (far G W K) := by
  have row (i : Fin 5) : (∑ j ∈ univ.erase i, fee G K R (far G W K) f i j) =
      vol G K (band R f i) (far G W K) := by
    unfold fee vol
    rw [sum_comm]
    apply sum_congr rfl
    intro x m
    exact across G ur hf (mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  simp_rw [row]
  simp only [vol,E628.Cross.band,sum_filter]
  rw [sum_comm]
  simp

theorem internal (W K : Finset V) (u : V) (f : V → Fin 5) :
    demand G W K u f = fee G K ((common G W K).erase u) (far G W K) f := by
  funext i j
  have eq : band ((W \ K).erase u) f i ∩ common G W K =
      band ((common G W K).erase u) f i := by
    ext x
    simp only [E628.Cross.band,mem_filter,mem_inter,mem_erase]
    exact ⟨fun l => ⟨⟨l.1.1.1,l.2⟩,l.1.2⟩,
      fun l => ⟨⟨⟨l.1.1,((commonMem G).mp l.1.2).1⟩,l.2⟩,l.1.2⟩⟩
  unfold Sync.demand fee vol
  rw [eq]

theorem largePair (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧ 24 ≤ demand G W K u f i j + demand G W K u f j i +
      fee G K (far G W K) (far G W K) f i j := by
  have sub : (common G W K).erase u ⊆ (W \ K).erase u := fun _ m =>
    mem_erase.mpr ⟨(mem_erase.mp m).1,((commonMem G).mp (mem_erase.mp m).2).1⟩
  have p := pressure G rank ns cap kw ck two ur
  by_contra! sm
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
    (fun j a => Nat.le_of_lt_succ (sm i j (mem_erase.mp a).1)))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at z
  rw [transpose (demand G W K u f),internal G W K u f,feeSum G ur hf sub,
    feeSum G ur hf (farSub G ur)] at z
  omega

#print axioms feeSum
#print axioms internal
#print axioms largePair
end E628.Trio
