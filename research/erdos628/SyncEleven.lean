import SyncTight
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

theorem byColour (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (i : Fin 5) :
    14 * (band ((common G W K).erase u) f i).card +
      ∑ j ∈ univ.erase i, saved G W K u f i j ≤
      ∑ j ∈ univ.erase i, total G W K u f i j := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have c := tightRow G sys rank ns cap kw ck two ur hf i
  apply (Nat.add_le_add_right c _).trans
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => (exactSplit G _ _ 5).le

/-- A simultaneous upper bound on compatibility, for all proper
partitions, irrespective of how they were obtained. -/
theorem sumBound (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    14 * ((common G W K).card - 1) +
      (∑ i, ∑ j ∈ univ.erase i, saved G W K u f i j) ≤
      ∑ i, ∑ j ∈ univ.erase i, total G W K u f i j := by
  have h := sum_le_sum (s:=univ) (fun i _ => byColour G rank ns cap kw ck two ur hf i)
  rw [sum_add_distrib,times,fibres,card_erase_of_mem ur] at h
  exact h

theorem byAverage (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (i : Fin 5) :
    ∃ j ≠ i, 14 * (band ((common G W K).erase u) f i).card +
        4 * saved G W K u f i j ≤ 4 * total G W K u f i j := by
  by_contra! small
  have z := sum_le_sum (s:=univ.erase i) (fun j a =>
    Nat.succ_le_of_lt (small j (mem_erase.mp a).1))
  simp only [Nat.succ_eq_add_one,sum_add_distrib,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,times] at z
  have h := byColour G rank ns cap kw ck two ur hf i
  omega

theorem eleven (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧ 11 + saved G W K u f i j ≤ total G W K u f i j := by
  have bad : ∀ z ∈ common G W K, rk G (W \ insert z K) < 6 := by
    intro z zr
    obtain ⟨a,c⟩ := PinnedEdge.triple G kw ck two zr
    exact lowOutside G ns a c.ge
  have n := Fourteen.bound G rank cap kw ck two ⟨u,ur⟩ bad
  have big : ∃ i, 3 ≤ (band ((common G W K).erase u) f i).card := by
    by_contra! small
    have h := sum_le_sum (s:=univ) (fun i _ => Nat.le_of_lt_succ (small i))
    rw [fibres,card_erase_of_mem ur,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨i,m⟩ := big
  obtain ⟨j,ji,h⟩ := byAverage G rank ns cap kw ck two ur hf i
  exact ⟨i,j,ji,by omega⟩

#print axioms byColour
#print axioms sumBound
#print axioms byAverage
#print axioms eleven
end E628.Sync
