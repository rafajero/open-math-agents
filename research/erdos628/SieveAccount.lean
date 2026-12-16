import SieveExtra
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P65. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Sieve
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Freeze
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

/-- Constraints on a fixed domain. The same trace cannot be spent
on two different obstruction signatures. -/
def Account (W Y I : Finset V) (a : V) (M : Finset (Finset V)) :=
  let D := core W Y I a
  rk G D = 5 ∧
  (marks G W I M).card ≤ (ports G D I a).card ∧
  M.card + 1 ≤ (reserved G D a).card ∧
  (ports G D I a).card + M.card + 1 ≤ (partitions G D 5).card ∧
  (solos G (insert a D) I).card ≤ (ports G D I a).card * 3

theorem account (rank : rk G W = 8) (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (ed : Edges G W Y U a M) (aw : a ∈ W) (iw : I ⊆ W) (an : a ∉ I)
    (ind : Stable G (insert a I)) (apart : Disjoint Y I) (lo : rk G Y ≤ 2)
    (bd : b ∈ core W Y I a) (ud : u ∈ core W Y I a)
    (ab : G.Adj a b) (au : G.Adj a u) (bu : G.Adj b u)
    (small : rk G ((core W Y I a ∪ I) \ ({b,u} : Finset V)) ≤ 3) :
    Account G W Y I a M := by
  let Z := Y ∪ insert a I
  let D := core W Y I a
  have sm : rk G Z ≤ 3 := (runion G _ _).trans (Nat.add_le_add lo (stableLow G ind))
  have zw : W ⊆ D ∪ Z := by
    intro x i
    by_cases m : x ∈ Z
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨i,m⟩)
  have l := (rmono G zw).trans ((runion G D Z).trans (Nat.add_le_add le_rfl sm))
  have h : W ⊆ (D ∪ insert a I) ∪ Y := by
    intro x i
    rcases mem_union.mp (zw i) with d|z
    · exact mem_union_left _ (mem_union_left _ d)
    exact mem_union.mpr ((mem_union.mp z).elim Or.inr (fun e => Or.inl (mem_union_right _ e)))
  have w := (rmono G h).trans ((runion G (D ∪ insert a I) Y).trans
    (Nat.add_le_add le_rfl lo))
  have dw : D ⊆ W := sdiff_subset
  obtain ⟨g,p,n,k,fresh⟩ := spareEnd G cap dw bd ud bu ind
    (by omega : 6 ≤ rk G (D ∪ insert a I)) small
  have high : M.card + 1 ≤ (reserved G D a).card := by
    refine plusOne G sys sm aw ?_ p n k fresh
    intro R m
    obtain ⟨q,s,c,_⟩ := ed R m
    have na := (mem_sdiff.mp ((commonMem G).mp c).1).2
    refine ⟨na,⟨insert_subset aw q.1,cliqueAdd G q.2.1 c,?_⟩,
      insert_subset (mem_union_right _ (mem_insert_self _ _)) (s.trans subset_union_left)⟩
    rw [card_insert_of_notMem na,q.2.2]
  have upper : rk G D ≤ 5 := (TihanyCompression.lower G p).trans n
  have no : ∀ x ∈ I, ¬ G.Adj x a :=
    fun _ j => ind _ (mem_insert_of_mem j) _ (mem_insert_self _ _)
  have tot := budget G D I a
  exact ⟨by change rk G D = 5;omega,(ledgers G sys ed aw iw an ind apart lo).2,high,
    by change (ports G D I a).card + M.card + 1 ≤ (partitions G D 5).card;omega,
    ceiling G no bd ud ab au bu⟩

#print axioms account
end E628.Sieve
