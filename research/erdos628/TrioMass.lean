import TrioOuter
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

noncomputable def vol (K R Y : Finset V) := ∑ x ∈ R, (aligned G K Y x).card

theorem lower (fl : Floor G W s) (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    let R := common G W K
    let Y := far G W K
    let c := vol G K (R.erase u) Y
    let e := vol G K Y Y
    14 * (R.card-1) ≤ c ∧ 14 ≤ e ∧
      ∃ A : Finset V, 52 ≤ A.card + 2*R.card ∧ (s-1)*A.card ≤ c+e := by
  let R := common G W K
  let Y := far G W K
  have l : 14 * (R.card-1) ≤ vol G K (R.erase u) Y := by
    have n := sum_le_sum (s:=R.erase u) (fun _ m =>
      bothFourteen G rank ns cap kw ck two (mem_erase.mp m).2)
    rw [sum_const,smul_eq_mul,mul_comm,card_erase_of_mem ur] at n
    exact n
  have e : 14 ≤ vol G K Y Y := by
    have h : aligned G K Y u ⊆ Y := fun _ i => ((entry G).mp i).1
    have n := sum_le_sum (s:=aligned G K Y u) (fun y m =>
      show 1 ≤ (aligned G K Y y).card from
        let ⟨z,i,_⟩ := E628.Cross.extend G rank ns cap kw ck two ur m
        card_pos.mpr ⟨z,i⟩)
    rw [sum_const,smul_eq_mul,mul_one] at n
    exact (bothFourteen G rank ns cap kw ck two ur).trans
      (n.trans (sum_le_sum_of_subset h))
  obtain ⟨A,ay,n,p⟩ := sides G fl rank ns cap kw ck two ur
  have d : (s-1)*A.card ≤ vol G K (R.erase u) Y + vol G K Y Y := by
    unfold vol
    rw [exchange G K (R.erase u) Y,← sum_add_distrib]
    have h := sum_le_sum p
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact h.trans (sum_le_sum_of_subset ay)
  exact ⟨l,e,A,n,d⟩

theorem pressure (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    462 ≤ 2 * vol G K ((common G W K).erase u) (far G W K) +
      vol G K (far G W K) (far G W K) := by
  let R := common G W K
  let Y := far G W K
  obtain ⟨l,e,A,n,d⟩ := lower G (baseline G rank ns cap) rank ns cap kw ck two ur
  omega

theorem minimumPressure (fl : Floor G W (common G W K).card) (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    494 ≤ 2 * vol G K ((common G W K).erase u) (far G W K) +
      vol G K (far G W K) (far G W K) := by
  let R := common G W K
  let Y := far G W K
  obtain ⟨l,e,A,n,d⟩ := lower G fl rank ns cap kw ck two ur
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ma : a ∈ ({a,b} : Finset V) := by simp
  have mb : b ∈ ({a,b} : Finset V) := by simp
  have uc := (commonMem G).mp ur
  have act : b ∈ ActiveLayer.active G W a := (ActiveLayer.mem G).mpr
    ⟨kw mb,ck ma mb ne,u,(mem_sdiff.mp uc.1).1,(uc.2 a ma).symm,uc.2 b mb⟩
  have big := (Link.edgeInfo G rank ns cap (kw ma) act).1
  rw [Link.atEdge G act] at big
  by_cases h : 19 ≤ (common G W {a,b}).card
  · omega
  have z : (common G W {a,b}).card = 14 ∨ (common G W {a,b}).card = 15 ∨
      (common G W {a,b}).card = 16 ∨ (common G W {a,b}).card = 17 ∨
      (common G W {a,b}).card = 18 := by omega
  rcases z with v|v|v|v|v <;> rw [v] at d <;> omega

#print axioms lower
#print axioms pressure
#print axioms minimumPressure
end E628.Trio
