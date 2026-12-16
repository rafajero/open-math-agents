import GlobalLabel
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P67. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

/-- A support counts triangles, not different colourings at one triangle.
For a triple in the P65 region use D = insert h A. -/
noncomputable def support (W : Finset V) (L : Finset (Finset V)) (D : Finset V) := by
  classical
  exact L.filter fun T => ∃ B ∈ feasible G W T, D ⊆ B

theorem suppMem : T ∈ support G W L D ↔ T ∈ L ∧ ∃ B ∈ feasible G W T, D ⊆ B := by
  classical
  exact mem_filter

theorem dominated (s : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T) (D : Finset V) :
    L.filter (fun T => D ⊆ F T) ⊆ support G W L D := by
  intro T i
  obtain ⟨j,b⟩ := mem_filter.mp i
  exact (suppMem G).mpr ⟨j,F T,truePass G s cap (all T j),b⟩

/-- The upper bound is attained for each fixed D. The maximizing
systems for different D need not be the same. -/
theorem maximum (s : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T) (D : Finset V) :
    ∃ P' F', System G W 5 3 P' F' ∧
      L.filter (fun T => D ⊆ F' T) = support G W L D := by
  have ok : ∀ T ∈ support G W L D, ∃ B, D ⊆ B ∧ ∃ g, Witness G W T B g := by
    intro T i
    obtain ⟨_,B,b,m⟩ := (suppMem G).mp i
    exact ⟨B,m,witnessOf G b⟩
  obtain ⟨P',F',a,b⟩ := assemble G s (fun _ B => D ⊆ B) ok
  exact ⟨P',F',a,Subset.antisymm (dominated G a cap all D)
    (fun T i => mem_filter.mpr ⟨((suppMem G).mp i).1,b T i⟩)⟩

theorem capacityBounds (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T) (d : D.card = 4)
    (m : 1 < (support G W L D).card) :
    let J := support G W L D
    ∃ K, Target G W 2 K ∧ Stable G (common G W D \ K) ∧
      (∀ T ∈ J, K ⊆ T) ∧
      J.card ≤ (common G W K ∩ common G W D).card ∧
      J.card ≤ (common G W K \ (D ∪ common G W D)).card ∧
      2 * J.card + 4 ≤ (common G W K).card ∧
      18 ≤ (mixed G W K).card ∧
      2 * J.card + 6 + (mixed G W K).card ≤ W.card ∧
      2 * J.card + 24 ≤ W.card ∧
      ((common G W K).card = 14 → 2 * J.card + 26 ≤ W.card) := by
  obtain ⟨P,F,s⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨P',F',s',eq⟩ := maximum G s cap all D
  have ok (T) (i : T ∈ support G W L D) : Target G W 3 T ∧ D ⊆ F' T := by
    rw [← eq] at i
    exact ⟨all T (mem_filter.mp i).1,(mem_filter.mp i).2⟩
  obtain ⟨K,k',st,p,a,b,c,e,f,g⟩ := quota G rank ns cap s' d m ok
  refine ⟨K,k',st,p,a,b,c,e,f,g,?_⟩
  intro n
  obtain ⟨z,zr⟩ := card_pos.mp (show 0 < (common G W K).card by omega)
  have t := (smallBase G rank ns cap k' zr n).1
  omega

#print axioms suppMem
#print axioms dominated
#print axioms maximum
#print axioms capacityBounds
end E628.Global
