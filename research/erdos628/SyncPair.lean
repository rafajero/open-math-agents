import SyncDemand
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

theorem bigRow (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧ 3 ≤ (band ((common G W K).erase u) f i).card ∧
      11 ≤ demand G W K u f i j := by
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
  by_contra! sm
  have k := demandRow G rank ns cap kw ck two ur hf i
  have n' := sum_le_sum (s:=univ.erase i) (fun j jh =>
    Nat.le_of_lt_succ (sm i j (mem_erase.mp jh).1 m))
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at n'
  omega

/-- The lower bound on all partitions and the upper bound on
compatible partitions apply to the very same ordered pair. -/
theorem jointPair (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧ 14 ≤ total G W K u f i j ∧
      11 + saved G W K u f i j ≤ total G W K u f i j := by
  obtain ⟨i,j,ne,b,m⟩ := bigRow G rank ns cap kw ck two ur hf
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have h := m.trans (lowerAt G sys kw two ur hf ne)
  have eq := exactSplit G (zone G W K u f i j) (zone G W K u f j i) 5
  change misses G W K u f i j + saved G W K u f i j = total G W K u f i j at eq
  refine ⟨i,j,ne,?_,by omega⟩
  have a := perPair G rank ns kw ck two ur hf ne (canonical G _ _)
  have sub : band ((common G W K).erase u) f i ⊆
      band ((W \ K).erase u) f i ∩ common G W K := by
    intro x hx
    obtain ⟨q,l⟩ := mem_filter.mp hx
    obtain ⟨xu,xr⟩ := mem_erase.mp q
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨xu,((commonMem G).mp xr).1⟩,l⟩,xr⟩
  apply le_trans _ a
  apply Nat.add_le_add (m.trans (sum_le_sum_of_subset inter_subset_left)) (b.trans (card_le_card sub))

#print axioms bigRow
#print axioms jointPair
end E628.Sync
