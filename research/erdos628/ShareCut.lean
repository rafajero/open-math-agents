import ShareModule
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

/-- Each subfamily, not just the final union, must pay for six
external vertices with partial adjacency. A single shared representative
suffices, so criticality is unnecessary. -/
theorem unionCost (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (sys : System G W 5 3 P F) (ne : L.Nonempty)
    (all : ∀ T ∈ L, Target G W 3 T ∧ v ∈ F T) :
    6 ≤ (mixed G W (L.biUnion id)).card := by
  obtain ⟨T,i⟩ := ne
  have tw := (all T i).1
  have sub : L.biUnion id ⊆ W := biUnion_subset.mpr fun U j => (all U j).1.1
  have com : ∀ p ∈ L.biUnion id, G.Adj v p := by
    intro p pj
    obtain ⟨U,j,pm⟩ := mem_biUnion.mp pj
    exact ((commonMem G).mp (sys.inside U (all U j).1 (all U j).2)).2 _ pm
  have vw := (mem_sdiff.mp ((commonMem G).mp (sys.inside T tw (all T i).2)).1).1
  have vc : v ∈ common G W (L.biUnion id) :=
    (commonMem G).mpr ⟨mem_sdiff.mpr ⟨vw,fun h' => (com _ h').ne rfl⟩,com⟩
  obtain ⟨a,ha,b,hb,e⟩ := one_lt_card.mp (show 1 < T.card by rw [tw.2.2];decide)
  have tm : T ⊆ L.biUnion id := fun _ h' => mem_biUnion.mpr ⟨T,i,h'⟩
  exact cutSix G rank ns cap sub (tm ha) (tm hb) (tw.2.1 ha hb e) vc

theorem reserve (mw : M ⊆ W) :
    M.card + (common G W M).card + (mixed G W M).card ≤ W.card := by
  have sub : common G W M ∪ mixed G W M ⊆ W \ M := union_subset
    (fun _ i => ((commonMem G).mp i).1) (fun _ i => ((splitMem G).mp i).1)
  have di : Disjoint (common G W M) (mixed G W M) := by
    apply disjoint_left.mpr
    intro p i j
    obtain ⟨a,b,c⟩ := ((splitMem G).mp j).2.2
    exact c (((commonMem G).mp i).2 _ b)
  have e := card_le_card sub
  rw [card_union_of_disjoint di] at e
  have f := card_sdiff_add_card_eq_card mw
  omega

theorem edgeReserve (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (k' : Target G W 2 K) (r : v ∈ common G W K) :
    6 ≤ (mixed G W K).card ∧
    (common G W K).card + 2 + (mixed G W K).card ≤ W.card := by
  obtain ⟨a,i,b,j,e⟩ := one_lt_card.mp (show 1 < K.card by rw [k'.2.2];decide)
  have l := reserve G k'.1
  rw [k'.2.2] at l
  exact ⟨cutSix G rank ns cap k'.1 i j (k'.2.1 i j e) r,by omega⟩

#print axioms unionCost
#print axioms reserve
#print axioms edgeReserve
end E628.Shared
