import ShareSlots
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P66. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Shared
open Finset E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
/-- Keep every exterior contact of z. For a triangle formed by z
and the edge K, two pairs of exact double omissions distinguish K
and do not see z. -/
theorem addFour (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (k' : Target G W 2 K) (zr : z ∈ common G W K) :
    (aligned G K (E628.EdgeHull.far G W K) z).card + 4 ≤ (mixed G W K).card := by
  classical
  let T := insert z K
  obtain ⟨zj,all⟩ := (commonMem G).mp zr
  obtain ⟨zw,zk⟩ := mem_sdiff.mp zj
  have tw : T ⊆ W := insert_subset zw k'.1
  have tc : G.IsClique (T : Set V) := cliqueAdd G k'.2.1 zr
  have tn : T.card = 3 := by rw [show T = insert z K from rfl,card_insert_of_notMem zk,k'.2.2]
  have many := faceDegree G (a:=6) (by omega) (by decide) tw tc tn
    (lowOutside G ns tw (by rw [clRank G tc,tn]))
  obtain ⟨p,pc⟩ := card_pos.mp (show 0 < (common G W T).card by omega)
  let E := aligned G K (E628.EdgeHull.far G W K) z
  have sub : E ⊆ mixed G W K := by
    intro b i
    obtain ⟨s,_,a,j,_,h'⟩ := (Cross.entry G).mp i
    obtain ⟨bw,no⟩ := mem_sdiff.mp s
    refine (splitMem G).mpr ⟨bw,⟨a,j,h'⟩,?_⟩
    by_contra! h''
    exact no ((commonMem G).mpr ⟨bw,h''⟩)
  let B := fun r => W.filter fun b => missing G (insert p T) b = T.erase r
  have cost {r s : V} (rk' : r ∈ K) (sk : s ∈ K) (ne : r ≠ s) :
      2 ≤ (B r).card ∧ B r ⊆ mixed G W K ∧ Disjoint E (B r) := by
    have rt : r ∈ T := mem_insert_of_mem rk'
    have st : s ∈ T := mem_insert_of_mem sk
    have split : ∀ b ∈ B r, G.Adj b r ∧ ¬ G.Adj b s ∧ ¬ G.Adj b z := by
      intro b i
      have eq := (mem_filter.mp i).2
      have avoid : ∀ v ∈ T.erase r, ¬ G.Adj b v :=
        fun v m => ((missMem G).mp (eq.symm ▸ m : v ∈ missing G (insert p T) b)).2
      refine ⟨?_,avoid s (mem_erase.mpr ⟨ne.symm,st⟩),
        avoid z (mem_erase.mpr ⟨fun h' => zk (h'.symm ▸ rk'),mem_insert_self _ _⟩)⟩
      by_contra hr
      have j : r ∈ missing G (insert p T) b := (missMem G).mpr ⟨mem_insert_of_mem rt,hr⟩
      rw [eq] at j
      exact notMem_erase _ _ j
    refine ⟨E628.ExtraPoint.witnesses G rank ns cap tw tc tn rt pc,?_,?_⟩
    · intro b i
      obtain ⟨br,bs,bz⟩ := split b i
      exact (splitMem G).mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp i).1,fun j =>
        bz (all _ j).symm⟩,⟨r,rk',br⟩,s,sk,bs⟩
    exact disjoint_left.mpr fun b i j => (split b j).2.2 ((Cross.entry G).mp i).2.1.symm
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (show 1 < K.card by rw [k'.2.2];decide)
  obtain ⟨sa,ia,da⟩ := cost i j ne
  obtain ⟨sb,ib,db⟩ := cost j i ne.symm
  have dis : Disjoint (B a) (B b) := by
    apply disjoint_left.mpr
    intro x h1 h2
    have eq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have m : a ∈ T.erase b := mem_erase.mpr ⟨ne,mem_insert_of_mem i⟩
    rw [← eq] at m
    exact notMem_erase _ _ m
  have c := card_le_card (union_subset sub (union_subset ia ib))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨da,db⟩),
    card_union_of_disjoint dis] at c
  change E.card + 4 ≤ (mixed G W K).card
  omega

theorem eighteen (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (k' : Target G W 2 K) (zr : z ∈ common G W K) :
    18 ≤ (mixed G W K).card := by
  have a := addFour G rank ns cap k' zr
  have b := Sync.bothFourteen G rank ns cap k'.1 k'.2.1 k'.2.2 zr
  omega

theorem twenty (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (k' : Target G W 2 K) (zr : z ∈ common G W K)
    (low : (nb G (common G W K) z).card = 5) :
    20 ≤ (mixed G W K).card := by
  have a := addFour G rank ns cap k' zr
  have b := Turn.bothSixteen G rank ns cap k'.1 k'.2.1 k'.2.2 zr low
  omega

theorem smallBase (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (k' : Target G W 2 K) (zr : z ∈ common G W K)
    (small : (common G W K).card = 14) :
    20 ≤ (mixed G W K).card ∧ 36 ≤ W.card := by
  obtain ⟨_,h,t,p⟩ := Turn.minimumLink G rank ns cap k'.1 k'.2.1 k'.2.2 zr
  have a := Turn.sixLow G h t p small
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < (Turn.lows G (common G W K)).card by omega)
  have d := twenty G rank ns cap k' (mem_filter.mp i).1 (mem_filter.mp i).2
  have c := (edgeReserve G rank ns cap k' zr).2
  exact ⟨d,by omega⟩

#print axioms addFour
#print axioms eighteen
#print axioms twenty
#print axioms smallBase
end E628.Shared
