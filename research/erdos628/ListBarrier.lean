import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# A common obstruction after restricting colour lists
Rafael Jerônimo de Lima e Silva with Codex. Auxiliary result for Erdős 628.
A finite list-critical core witnesses failure of a second system of lists.
It detects a lost colour in every old colouring, and every colouring after
a one-vertex deletion saturates the entire new list at the deleted vertex.
This is a formulation of the standard minimality argument for list colouring.
-/
namespace ListBarrier
open Finset

variable {V C : Type*} (G : SimpleGraph V) (L : V → Finset C)

def Fits (U : Finset V) (f : V → C) : Prop :=
  (∀ x ∈ U, f x ∈ L x) ∧ ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y

theorem saturated [DecidableEq V] {U : Finset V} {x : V} {f : V → C}
    (bad : ¬ ∃ g, Fits G L U g) (p : Fits G L (U.erase x) f) :
    ∀ i ∈ L x, ∃ y ∈ U, G.Adj x y ∧ f y = i := by
  intro i avail
  by_contra no
  let g := fun u => if u = x then i else f u
  have diff (y) (hy : y ∈ U) (e : G.Adj x y) : g x ≠ g y := by
    simp only [g, if_pos rfl, if_neg e.ne.symm]
    exact fun eq => no ⟨y,hy,e,eq.symm⟩
  apply bad
  refine ⟨g,?_,?_⟩
  · intro u hu
    by_cases h : u = x
    · subst u
      simpa [g] using avail
    simpa [g,h] using p.1 u (mem_erase.mpr ⟨h,hu⟩)
  intro u hu v hv e
  by_cases a : u = x
  · subst u
    exact diff v hv e
  by_cases b : v = x
  · subst v
    exact (diff u hu e.symm).symm
  simpa [g,a,b] using p.2 u (mem_erase.mpr ⟨a,hu⟩) v (mem_erase.mpr ⟨b,hv⟩) e

theorem core [DecidableEq V] [DecidableEq C] (D : Finset V)
    (bad : ¬ ∃ g, Fits G L D g) :
    ∃ U ⊆ D, (¬ ∃ g, Fits G L U g) ∧
      (∀ (K : V → Finset C) (f : V → C), Fits G K D f →
        ∃ x ∈ U, f x ∈ K x ∧ f x ∉ L x) ∧
      ∀ x ∈ U, (∃ f, Fits G L (U.erase x) f) ∧
        ∀ f, Fits G L (U.erase x) f →
        ∀ A : Finset V, (∀ y, y ∈ A ↔ y ∈ U ∧ G.Adj x y) →
          L x ⊆ A.image f ∧ (L x).card ≤ A.card := by
  classical
  let T := D.powerset.filter fun U => ¬ ∃ g, Fits G L U g
  obtain ⟨U,hu,mini⟩ := exists_min_image T Finset.card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl D),bad⟩⟩
  have ud := mem_powerset.mp (mem_filter.mp hu).1
  have fail := (mem_filter.mp hu).2
  refine ⟨U,ud,fail,?_,?_⟩
  · intro K f pf
    by_contra no
    apply fail
    exact ⟨f,fun x h => Classical.byContradiction (fun miss =>
      no ⟨x,h,pf.1 _ (ud h),miss⟩),fun x h y b => pf.2 x (ud h) y (ud b)⟩
  intro x hx
  constructor
  · by_contra h
    exact (card_erase_lt_of_mem hx).not_ge (mini _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x U).trans ud),h⟩))
  intro f pf A ha
  have sub : L x ⊆ A.image f := by
    intro i hi
    obtain ⟨y,hy,e,eq⟩ := saturated G L fail pf i hi
    exact mem_image.mpr ⟨y,(ha y).mpr ⟨hy,e⟩,eq⟩
  exact ⟨sub,(card_le_card sub).trans card_image_le⟩

/-- Two arbitrary partial colourings cannot be spliced across a cut
separating their respective holes. This applies after any relabelling
that preserves the lists. -/
theorem relay [DecidableEq V] {D : Finset V} {x y : V} {F J : V → C}
    (fail : ¬ ∃ g, Fits G L D g) (a : Fits G L (D.erase x) F)
    (b : Fits G L (D.erase y) J) :
    Relation.ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ G.Adj u v ∧ J u = F v) x y := by
  classical
  let R := fun u v => u ∈ D ∧ v ∈ D ∧ G.Adj u v ∧ J u = F v
  let A := Relation.ReflTransGen R x
  by_contra no
  have ax : A x := .refl
  have off (v) (h : v ∈ D) (n : ¬ A v) : v ∈ D.erase x :=
    mem_erase.mpr ⟨fun e => n (e.symm ▸ ax),h⟩
  have onR (v) (h : v ∈ D) (i : A v) : v ∈ D.erase y :=
    mem_erase.mpr ⟨fun e => no (e ▸ i),h⟩
  have cross (u) (h : u ∈ D) (i : A u) (v) (d : v ∈ D) (n : ¬ A v)
      (e : G.Adj u v) : J u ≠ F v :=
    fun q => n (Relation.ReflTransGen.tail i (show R u v from ⟨h,d,e,q⟩))
  refine fail ⟨fun v => if A v then J v else F v,?_,?_⟩
  · intro v h
    dsimp only
    split
    next i => exact b.1 v (onR v h i)
    next n => exact a.1 v (off v h n)
  intro u h v d e
  dsimp only
  split_ifs with i j j
  · exact b.2 u (onR u h i) v (onR v d j) e
  · exact cross u h i v d j e
  · exact (cross v d j u h i e.symm).symm
  · exact a.2 u (off u h i) v (off v d j) e

end ListBarrier
