import SyncPair
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U Q H X L : Finset V} {s t : ℕ}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

variable {f : V → Fin 5} {i j : Fin 5}

noncomputable def shared (X H : Finset V) (s : ℕ) : Finset (Set (V × V)) := by
  classical
  exact projected G X H s ∩ projected G H X s

theorem splitCount (X H : Finset V) (s : ℕ) :
    (exclusive G X H s).card + (exclusive G H X s).card + (shared G X H s).card ≤
      (partitions G (X ∩ H) s).card := by
  classical
  have k := projection G H X s
  rw [inter_comm H X] at k
  have b := card_le_card (union_subset (projection G X H s) k)
  have d := card_union_add_card_inter (projected G X H s) (projected G H X s)
  have e := card_sdiff_add_card_inter (projected G X H s) (projected G H X s)
  have a := card_sdiff_add_card_inter (projected G H X s) (projected G X H s)
  rw [inter_comm] at a
  unfold shared exclusive
  omega

theorem transpose (d : Fin 5 → Fin 5 → ℕ) :
    (∑ i, ∑ j ∈ univ.erase i, d j i) = ∑ i, ∑ j ∈ univ.erase i, d i j := by
  have step (g : Fin 5 → Fin 5 → ℕ) :
      (∑ i, ∑ j ∈ univ.erase i, g i j) + ∑ i, g i i = ∑ i, ∑ j, g i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_erase_add univ _ (mem_univ i)
  exact Nat.add_right_cancel ((step (fun i j => d j i)).trans (sum_comm.trans (step d).symm))

theorem pairDemand (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧ 19 ≤ demand G W K u f i j + demand G W K u f j i := by
  have bad : ∀ z ∈ common G W K, rk G (W \ insert z K) < 6 := by
    intro z zr
    obtain ⟨a,c⟩ := PinnedEdge.triple G kw ck two zr
    exact lowOutside G ns a c.ge
  have n := Fourteen.bound G rank cap kw ck two ⟨u,ur⟩ bad
  have d := sum_le_sum (s:=univ) (fun i _ => demandRow G rank ns cap kw ck two ur hf i)
  rw [times,fibres,card_erase_of_mem ur] at d
  by_contra! sm
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ.erase i)
    (fun j a => Nat.le_of_lt_succ (sm i j (mem_erase.mp a).1)))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at z
  rw [transpose (demand G W K u f)] at z
  omega

#print axioms splitCount
#print axioms transpose
#print axioms pairDemand
end E628.Sync
