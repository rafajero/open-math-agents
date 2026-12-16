import TrioMerge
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

noncomputable def score (W K : Finset V) (u : V) (f : V → Fin 5) :=
  ∑ i, ∑ j ∈ univ.erase i, (signatures G W (overlap G W K u f i j)).card

theorem scoreBound (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    2 * vol G K ((common G W K).erase u) (far G W K) +
      vol G K (far G W K) (far G W K) ≤ score G W K u f := by
  have sub : (common G W K).erase u ⊆ (W \ K).erase u := fun _ m =>
    mem_erase.mpr ⟨(mem_erase.mp m).1,((commonMem G).mp (mem_erase.mp m).2).1⟩
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
    (fun _ a => (distinctAt G sys kw two ur hf (mem_erase.mp a).1)))
  simp only [sum_add_distrib] at z
  rw [transpose (Sync.demand G W K u f),internal G W K u f,feeSum G ur hf sub,
    feeSum G ur hf (farSub G ur)] at z
  rw [two_mul]
  exact z

theorem largeScore (rank : rk G W = 8) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (big : 20*s < score G W K u f) :
    ∃ i j, j ≠ i ∧
      let Z := overlap G W K u f i j
      rk G Z = 4 ∧ s+1 ≤ (signatures G W Z).card ∧ 1 ≤ (partitions G Z 4).card ∧
        s+1+(partitions G Z 4).card ≤ (partitions G Z 5).card := by
  have high : ∃ i j, j ≠ i ∧ s < (signatures G W (overlap G W K u f i j)).card := by
    by_contra! sm
    have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
      (fun j a => sm i j (mem_erase.mp a).1))
    simp only [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at z
    unfold score at big
    omega
  obtain ⟨i,j,ne,n⟩ := high
  let Z := overlap G W K u f i j
  have eq : rk G Z = 4 := rankFour G rank ck two ur hf ne
  obtain ⟨g,hg,c⟩ := (color_minimum G Z).1
  change (Z.image g).card = rk G Z at c
  refine ⟨i,j,ne,eq,n,card_pos.mpr ⟨_,canonical G _ _ g hg (c.trans eq).le⟩,?_⟩
  exact (Nat.add_le_add_right n _).trans (signatureBound G W Z)


#print axioms scoreBound
#print axioms largeScore
end E628.Trio
