import ShareBoundary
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

/-- Every reuse of the same four representatives has a common edge.
The third vertices and the fifth representatives occupy disjoint sets
in the common neighbourhood of that edge. -/
theorem quota (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (sys : System G W 5 3 P F) (n : A.card = 4) (big : 1 < L.card)
    (all : ∀ T ∈ L, Target G W 3 T ∧ A ⊆ F T) :
    ∃ K, Target G W 2 K ∧ Stable G (common G W A \ K) ∧
      (∀ T ∈ L, K ⊆ T) ∧
      L.card ≤ (common G W K ∩ common G W A).card ∧
      L.card ≤ (common G W K \ (A ∪ common G W A)).card ∧
      2 * L.card + 4 ≤ (common G W K).card ∧
      18 ≤ (mixed G W K).card ∧
      2 * L.card + 6 + (mixed G W K).card ≤ W.card ∧
      2 * L.card + 24 ≤ W.card := by
  obtain ⟨T,i,U,j,ne⟩ := one_lt_card.mp big
  obtain ⟨t,at'⟩ := all T i
  obtain ⟨u',au⟩ := all U j
  obtain ⟨K,k',st,lock⟩ := fixedEdge G sys cap t u' ne n at' au
  have sub : ∀ Q ∈ L, Q ⊆ common G W A := by
    intro Q m
    obtain ⟨q,b⟩ := all Q m
    exact reverseMem G (b.trans (sys.inside Q q)) q.1
  have fixed : ∀ Q ∈ L, K ⊆ Q := fun Q m => lock Q (all Q m).1 (sub _ m)
  have a := tipBound G k' (L:=L) (fun Q m => ⟨(all Q m).1,fixed _ m,sub _ m⟩)
  have b := fifthBound G sys cap n (K:=K) (L:=L) (fun Q m =>
    ⟨(all Q m).1,fixed _ m,(all Q m).2⟩)
  have ar : A ⊆ common G W K := by
    intro p pi
    obtain ⟨pj,c⟩ := (commonMem G).mp (sys.inside T t (at' pi))
    exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp pj).1,fun pk =>
      (mem_sdiff.mp pj).2 (fixed _ i pk)⟩,fun _ si => c _ (fixed _ i si)⟩
  have d := baseCount G ar
  obtain ⟨v,vj⟩ := card_pos.mp (show 0 < A.card by omega)
  have cut := edgeReserve G rank ns cap k' (ar vj)
  have ext := eighteen G rank ns cap k' (ar vj)
  exact ⟨K,k',st,fixed,a,b,by omega,ext,by omega,by omega⟩

/-- The projections of a family can be arbitrary. With no repeated
edge, each four-set can be spent only once. -/
theorem uniqueFour (sys : System G W 5 3 P F)
    (all : ∀ T ∈ L, Target G W 3 T)
    (lin : ∀ T ∈ L, ∀ U ∈ L, T ≠ U → (T ∩ U).card ≤ 1) :
    (L : Set (Finset V)).PairwiseDisjoint (fun T => powersetCard 4 (F T)) := by
  intro T i U j ne
  apply disjoint_left.mpr
  intro A l r
  obtain ⟨b,m⟩ := mem_powersetCard.mp l
  have d := (overlap G sys (all _ i) (all _ j) ne m b (mem_powersetCard.mp r).1).2.1
  have small := lin _ i _ j ne
  omega

theorem fiveSlots (sys : System G W 5 3 P F)
    (all : ∀ T ∈ L, Target G W 3 T)
    (lin : ∀ T ∈ L, ∀ U ∈ L, T ≠ U → (T ∩ U).card ≤ 1) :
    (L.biUnion (fun T => powersetCard 4 (F T))).card = 5 * L.card := by
  rw [card_biUnion (uniqueFour G sys all lin)]
  trans ∑ _ ∈ L, (5 : ℕ)
  · apply sum_congr rfl
    intro T i
    rw [card_powersetCard,sys.count _ (all _ i)]
    decide
  simp [Nat.mul_comm]

#print axioms quota
#print axioms uniqueFour
#print axioms fiveSlots
end E628.Shared
