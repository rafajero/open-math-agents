import TurnSides
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

theorem minimumLink (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    14 ≤ (common G W K).card ∧ Rich G (common G W K) 6 ∧
    Thin G (common G W K) ∧ Link.Paint G (common G W K) := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ma : a ∈ ({a,b} : Finset V) := by simp
  have mb : b ∈ ({a,b} : Finset V) := by simp
  have uc := (commonMem G).mp ur
  have act : b ∈ ActiveLayer.active G W a := (ActiveLayer.mem G).mpr
    ⟨kw mb,ck ma mb ne,u,(mem_sdiff.mp uc.1).1,(uc.2 a ma).symm,uc.2 b mb⟩
  have dat := Link.edgeInfo G rank ns cap (kw ma) act
  rwa [Link.atEdge G act] at dat

theorem extraContacts (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (n : (common G W K).card = 14) :
    192 ≤ vol G K ((common G W K).erase u) (far G W K) := by
  classical
  let R := common G W K
  let L := lows G R
  obtain ⟨_,h,t,p⟩ := minimumLink G rank ns cap kw ck two ur
  have big : 6 ≤ L.card := sixLow G h t p n
  have left : 5 ≤ (L.erase u).card := by
    by_cases i : u ∈ L
    · rw [card_erase_of_mem i];omega
    rw [erase_eq_of_notMem i]
    omega
  have d : L.erase u = (R.erase u).filter (fun x => x ∈ L) := by
    ext x
    simp only [L,lows,mem_erase,mem_filter]
    tauto
  rw [d] at left
  have row (x) (i : x ∈ R.erase u) :
      14 + (if x ∈ L then 2 else 0) ≤ (aligned G K (far G W K) x).card := by
    split
    · rename_i m
      exact bothSixteen G rank ns cap kw ck two (mem_erase.mp i).2 (mem_filter.mp m).2
    exact bothFourteen G rank ns cap kw ck two (mem_erase.mp i).2
  have total := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_erase_of_mem ur] at total
  change R.card = 14 at n
  change 192 ≤ vol G K (R.erase u) (far G W K)
  unfold vol
  omega

theorem raised (fl : Floor G W (common G W K).card) (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    504 ≤ 2 * vol G K ((common G W K).erase u) (far G W K) +
      vol G K (far G W K) (far G W K) := by
  obtain ⟨l,e,A,n,d⟩ := Trio.lower G fl rank ns cap kw ck two ur
  have big := (minimumLink G rank ns cap kw ck two ur).1
  by_cases h : 19 ≤ (common G W K).card
  · omega
  by_cases a : (common G W K).card = 14
  · have b := extraContacts G rank ns cap kw ck two ur a
    rw [a] at d
    omega
  have z : (common G W K).card = 15 ∨ (common G W K).card = 16 ∨
    (common G W K).card = 17 ∨ (common G W K).card = 18 := by omega
  rcases z with v|v|v|v <;> rw [v] at d <;> omega

#print axioms minimumLink
#print axioms extraContacts
#print axioms raised
end E628.Turn
