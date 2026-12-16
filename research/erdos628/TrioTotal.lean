import TrioFees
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

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)

noncomputable def overlap (W K : Finset V) (u : V) (f : V → Fin 5) (i j : Fin 5) :=
  zone G W K u f i j ∩ zone G W K u f j i

noncomputable def five (Z : Finset V) :=
  (partitions G Z 5).card - (partitions G Z 4).card

noncomputable def totalFive (W K : Finset V) (u : V) (f : V → Fin 5) :=
  ∑ i, ∑ j ∈ univ.erase i, five G (overlap G W K u f i j)

theorem charge (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) :
    Sync.demand G W K u f i j + Sync.demand G W K u f j i +
      fee G K (far G W K) (far G W K) f i j +
      (partitions G (overlap G W K u f i j) 4).card ≤
        (partitions G (overlap G W K u f i j) 5).card := by
  rw [Nat.add_assoc]
  exact (Nat.add_le_add (Nat.add_le_add (projectAt G sys kw two ur hf ne)
    (projectAt G sys kw two ur hf ne.symm)) (shareAt G sys kw two ur hf ne)).trans
    (splitCount G _ _ _)

theorem totalBound (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    2 * vol G K ((common G W K).erase u) (far G W K) +
      vol G K (far G W K) (far G W K) ≤ totalFive G W K u f := by
  have sub : (common G W K).erase u ⊆ (W \ K).erase u := fun _ m =>
    mem_erase.mpr ⟨(mem_erase.mp m).1,((commonMem G).mp (mem_erase.mp m).2).1⟩
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
    (fun _ a => Nat.le_sub_of_add_le (charge G sys kw two ur hf (mem_erase.mp a).1)))
  simp only [sum_add_distrib] at z
  rw [transpose (Sync.demand G W K u f),internal G W K u f,feeSum G ur hf sub,
    feeSum G ur hf (farSub G ur)] at z
  rw [two_mul]
  exact z

theorem countAt (rank : rk G W = 8) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (big : 20*s < totalFive G W K u f) :
    ∃ i j, j ≠ i ∧
      let Z := overlap G W K u f i j
      rk G Z = 4 ∧ 1 ≤ (partitions G Z 4).card ∧
        s+1+(partitions G Z 4).card ≤ (partitions G Z 5).card := by
  have high : ∃ i j, j ≠ i ∧ s < five G (overlap G W K u f i j) := by
    by_contra! sm
    have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
      (fun j a => sm i j (mem_erase.mp a).1))
    simp only [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at z
    unfold totalFive at big
    omega
  obtain ⟨i,j,ne,n⟩ := high
  let Z := overlap G W K u f i j
  have eq : rk G Z = 4 := rankFour G rank ck two ur hf ne
  obtain ⟨g,hg,c⟩ := (color_minimum G Z).1
  change (Z.image g).card = rk G Z at c
  refine ⟨i,j,ne,eq,card_pos.mpr ⟨_,canonical G _ _ g hg (c.trans eq).le⟩,?_⟩
  unfold five at n
  omega

#print axioms charge
#print axioms totalBound
#print axioms countAt
end E628.Trio
