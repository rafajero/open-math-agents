import GlobalCost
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

/-- Local witness, with no assumption on any induced subproblem. -/
structure Witness (W T B : Finset V) (g : V → ℕ) : Prop where
  inside : B ⊆ common G W T
  count : B.card = 5
  proper : Proper G (W \ T) g
  size : ((W \ T).image g).card = 5
  full : B.image g = (W \ T).image g

theorem localize (s : System G W 5 3 P F) (t : Target G W 3 T) :
    Witness G W T (F T) (P T) :=
  ⟨s.inside _ t,s.count _ t,s.proper _ t,s.size _ t,s.full _ t⟩

/-- Glue local choices indexed by *distinct* triangles. Each choice
is a colouring of W minus that triangle, not a restricted colouring
on a smaller overlap. -/
theorem assemble (s : System G W 5 3 P F)
    (test : Finset V → Finset V → Prop)
    (a : ∀ T ∈ L, ∃ B, test T B ∧ ∃ g, Witness G W T B g) :
    ∃ P' F', System G W 5 3 P' F' ∧ ∀ T ∈ L, test T (F' T) := by
  classical
  have ok : ∀ T, Target G W 3 T → ∃ B g, Witness G W T B g ∧ (T ∈ L → test T B) := by
    intro T t
    by_cases j : T ∈ L
    · obtain ⟨B,b,g,v⟩ := a T j
      exact ⟨B,g,v,fun _ => b⟩
    exact ⟨F T,P T,localize G s t,fun i => (j i).elim⟩
  have any : ∀ T, ∃ B g, (Target G W 3 T → Witness G W T B g) ∧ (T ∈ L → test T B) := by
    intro T
    by_cases t : Target G W 3 T
    · obtain ⟨B,g,b,c⟩ := ok T t
      exact ⟨B,g,fun _ => b,c⟩
    by_cases i : T ∈ L
    · obtain ⟨B,b,g,v⟩ := a T i
      exact ⟨B,g,fun _ => v,fun _ => b⟩
    exact ⟨∅,fun _ => 0,fun z => (t z).elim,fun z => (i z).elim⟩
  choose B g h' using any
  exact ⟨g,B,⟨fun T t => ((h' T).1 t).proper,fun T t => ((h' T).1 t).size,
    fun T t => ((h' T).1 t).inside,fun T t => ((h' T).1 t).count,
    fun T t => ((h' T).1 t).full⟩,fun _ => (h' _).2⟩

theorem localPrice (s : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) {g : V → ℕ} (w : Witness G W T B g) :
    B ∈ priced G W T := by
  obtain ⟨P',F',s',e⟩ := assemble G s (L:={T}) (fun _ D => D = B) (by
    intro Q i
    rw [mem_singleton.mp i]
    exact ⟨B,rfl,g,w⟩)
  rw [← e T (mem_singleton_self T)]
  exact pricedPass G s' cap t

/-- Realization is a list-colouring problem. Assign each vertex one
of its nonneighbours in the rainbow five-set, fixing the five labels. -/
def Labelling (W T B : Finset V) (f : V → V) : Prop :=
  (∀ x ∈ W \ T, f x ∈ B ∧ ¬ G.Adj x (f x)) ∧
  (∀ b ∈ B, f b = b) ∧ ∀ x ∈ W \ T, ∀ y ∈ W \ T, G.Adj x y → f x ≠ f y

theorem labels {g : V → ℕ} (w : Witness G W T B g) : ∃ f, Labelling G W T B f := by
  classical
  have inn : B ⊆ W \ T := fun _ j => ((commonMem G).mp (w.inside j)).1
  have inj : Set.InjOn g (B : Set V) := card_image_iff.mp (by rw [w.full,w.size,w.count])
  have a (x : V) : ∃ b, x ∈ W \ T → b ∈ B ∧ g b = g x := by
    by_cases i : x ∈ W \ T
    · have j : g x ∈ B.image g := by rw [w.full];exact mem_image_of_mem _ i
      obtain ⟨b,m,e⟩ := mem_image.mp j
      exact ⟨b,fun _ => ⟨m,e⟩⟩
    exact ⟨x,fun j => (i j).elim⟩
  choose f h' using a
  refine ⟨f,fun x i => ⟨(h' x i).1,fun e =>
    w.proper _ i _ (inn (h' x i).1) e (h' x i).2.symm⟩,
    fun b j => inj (h' b (inn j)).1 j (h' b (inn j)).2,?_⟩
  intro x i y j e r
  exact w.proper _ i _ j e ((h' x i).2.symm.trans ((congrArg g r).trans (h' y j).2))

#print axioms localize
#print axioms assemble
#print axioms localPrice
#print axioms labels
end E628.Global
