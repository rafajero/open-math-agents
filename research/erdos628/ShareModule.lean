import ShareBook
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

/-- The vertices of W outside M that have both a neighbour and
a non-neighbour in M. -/
noncomputable def mixed (W M : Finset V) : Finset V := by
  classical
  exact (W \ M).filter fun p => (∃ x ∈ M, G.Adj p x) ∧ ∃ y ∈ M, ¬ G.Adj p y

omit [Fintype V] in
theorem splitMem : v ∈ mixed G W M ↔ v ∈ W \ M ∧
    (∃ x ∈ M, G.Adj v x) ∧ ∃ y ∈ M, ¬ G.Adj v y := by
  classical
  unfold mixed
  exact mem_filter

omit [Fintype V] in
theorem exactCut (_md : M ⊆ D) (dw : D ⊆ W) :
    TihanyCompression.ModuleOn G D M ↔ mixed G W M ⊆ W \ D := by
  constructor
  · intro mo p i
    obtain ⟨s,⟨a,j,l⟩,b,k,r⟩ := (splitMem G).mp i
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp s).1,fun d => ?_⟩
    exact r (((mo p (mem_sdiff.mpr ⟨d,(mem_sdiff.mp s).2⟩)).resolve_right (fun no => no a j l)) b k)
  · intro sub p i
    obtain ⟨pd,pm⟩ := mem_sdiff.mp i
    by_cases h : ∀ x ∈ M, G.Adj p x
    · exact Or.inl h
    push Not at h
    exact Or.inr (fun x j a => (mem_sdiff.mp (sub ((splitMem G).mpr
      ⟨mem_sdiff.mpr ⟨dw pd,pm⟩,⟨x,j,a⟩,h⟩))).2 pd)

omit [Fintype V] in
theorem retain (mw : M ⊆ W) :
    M ⊆ W \ mixed G W M ∧ TihanyCompression.ModuleOn G (W \ mixed G W M) M ∧
    W \ (W \ mixed G W M) = mixed G W M := by
  have sub : mixed G W M ⊆ W := fun _ i => (mem_sdiff.mp ((splitMem G).mp i).1).1
  have m : M ⊆ W \ mixed G W M := fun _ i => mem_sdiff.mpr
    ⟨mw i,fun h => (mem_sdiff.mp ((splitMem G).mp h).1).2 i⟩
  have e := Finset.sdiff_sdiff_eq_self sub
  exact ⟨m,(exactCut G m sdiff_subset).mpr e.ge,e⟩

theorem cutSix (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (mw : M ⊆ W) (xm : x ∈ M) (ym : y ∈ M) (xy : G.Adj x y)
    (wc : v ∈ common G W M) : 6 ≤ (mixed G W M).card := by
  obtain ⟨md,mo,e⟩ := retain G mw
  obtain ⟨wo,all⟩ := (commonMem G).mp wc
  have keep : v ∈ W \ mixed G W M := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp wo).1,fun h => ?_⟩
    obtain ⟨y',i,j⟩ := ((splitMem G).mp h).2.2
    exact j (all _ i)
  have h := ModuleTest.deletionCost G rank ns cap sdiff_subset md mo xm ym xy
    (mem_sdiff.mpr ⟨keep,(mem_sdiff.mp wo).2⟩) (all x xm)
  rwa [e] at h

/-- The alternative when the outside need not contain a common
neighbour. The criticality hypothesis is on W. -/
theorem criticalCut (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (crit : ∀ z ∈ W, rk G (W.erase z) < rk G W)
    (mw : M ⊆ W) (xm : x ∈ M) (ym : y ∈ M) (xy : G.Adj x y) :
    6 ≤ (mixed G W M).card ∨ W \ M = mixed G W M := by
  obtain ⟨md,mo,e⟩ := retain G mw
  by_cases p : M = W \ mixed G W M
  · exact Or.inr (by rw [← p] at e; exact e)
  left
  by_contra! h
  have st := ModuleTest.afterFive G rank ns cap crit sdiff_subset
    (show (W \ (W \ mixed G W M)).card ≤ 5 by rw [e];omega)
    (ssubset_of_subset_of_ne md p) mo
  exact st _ xm _ ym xy

theorem whole (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (crit : ∀ z ∈ W, rk G (W.erase z) < rk G W)
    (mw : M ⊂ W) (none : mixed G W M = ∅) : M.card ≤ 1 :=
  ModuleTest.small G rank ns cap crit mw
    ((exactCut G mw.1 (Subset.refl W)).mpr (by rw [none];exact empty_subset _))

#print axioms splitMem
#print axioms exactCut
#print axioms retain
#print axioms cutSix
#print axioms criticalCut
#print axioms whole
end E628.Shared
