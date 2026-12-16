import GlobalLocal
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

theorem labelled (sub : B ⊆ common G W T) (n : B.card = 5)
    {f : V → V} (c : Labelling G W T B f) :
    ∃ g, Witness G W T B g := by
  classical
  let e : V → ℕ := fun x => (Fintype.equivFin V x).val
  have ei : Function.Injective e := fun _ _ h' =>
    (Fintype.equivFin V).injective (Fin.ext h')
  have inn : B ⊆ W \ T := fun _ j => ((commonMem G).mp (sub j)).1
  have a : (W \ T).image (e ∘ f) = B.image e := by
    ext x
    constructor
    · intro i
      obtain ⟨y,j,rfl⟩ := mem_image.mp i
      exact mem_image_of_mem e (c.1 y j).1
    intro i
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    exact mem_image.mpr ⟨y,inn j,congrArg e (c.2.1 y j)⟩
  refine ⟨e ∘ f,sub,n,fun _ i _ j d h' => c.2.2 _ i _ j d (ei h'),?_,?_⟩
  · rw [a,card_image_of_injective _ ei,n]
  rw [a]
  exact image_congr fun y i => congrArg e (c.2.1 y i)

noncomputable def feasible (W T : Finset V) := by
  classical
  exact (priced G W T).filter fun B => ∃ f, Labelling G W T B f

theorem feasibleMem : B ∈ feasible G W T ↔
    B ∈ priced G W T ∧ ∃ f, Labelling G W T B f := by
  classical
  exact mem_filter

theorem witnessOf (b : B ∈ feasible G W T) : ∃ g, Witness G W T B g := by
  obtain ⟨i,f,c⟩ := (feasibleMem G).mp b
  obtain ⟨l,n⟩ := ((globalMem G).mp ((priceMem G).mp i).1).1
  exact labelled G l n c

theorem realizedIff (s : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) : B ∈ feasible G W T ↔ ∃ g, Witness G W T B g := by
  refine ⟨witnessOf G,?_⟩
  rintro ⟨g,w⟩
  exact (feasibleMem G).mpr ⟨localPrice G s cap t w,labels G w⟩

theorem truePass (s : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) : F T ∈ feasible G W T :=
  (feasibleMem G).mpr ⟨pricedPass G s cap t,labels G (localize G s t)⟩

theorem anchorWin (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) (m : h ∈ common G W T)
    (bad : ∀ B ∈ feasible G W T, h ∉ B) : Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,F,s,u⟩ := pinnedPass G rank ns cap h
  exact bad _ (truePass G s cap t) ((u _ t).2 m)

#print axioms labelled
#print axioms feasibleMem
#print axioms witnessOf
#print axioms realizedIff
#print axioms truePass
#print axioms anchorWin
end E628.Global
