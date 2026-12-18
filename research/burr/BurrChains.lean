import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Logic.Relation
/-!
# Distinct witnesses for blocked partial replacements

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Motivated by the oriented tree problem of @LAPRAI and the reduction by
@zxcipo753. This is an auxiliary combinatorial result, not a solution.

On a finite set of roles Q, replace f by an injective g on X. Closed
sets cannot collide with retained roles in Q. For an application to trees,
put an arc from a retained role j to a changed role i in R when an
oriented incidence across the cut fails. Put root or exterior failures
in B. Assume every closed replacement containing an abandoned mark fails.
Then different abandoned marks have different witnesses, for this fixed
reference f. The argument does not assert disjointness across references.
-/
open Finset
open scoped Classical
namespace BurrChains
variable {ι V : Type} {Q M : Finset ι} {f g : ι → V} {i u v : ι}

def step (Q : Finset ι) (f g : ι → V) (i j : ι) :=
  i ∈ Q ∧ j ∈ Q ∧ f i = g j

noncomputable def basin (Q : Finset ι) (f g : ι → V) (u : ι) :=
  Q.filter fun i => Relation.ReflTransGen (step Q f g) i u

theorem terminal (w : Set.InjOn g Q) (a : f u ∉ Q.image g) (b : f v ∉ Q.image g)
    (r : Relation.ReflTransGen (step Q f g) i u)
    (s : Relation.ReflTransGen (step Q f g) i v) : u = v := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases s.cases_head with e | ⟨j,h,_⟩
    · exact e
    exact (a (mem_image.mpr ⟨j,h.2.1,h.2.2.symm⟩)).elim
  | head e _ ih =>
    rcases s.cases_head with eq | ⟨j,d,l⟩
    · subst v
      exact (b (mem_image.mpr ⟨_,e.2.1,e.2.2.symm⟩)).elim
    have := w e.2.1 d.2.1 (e.2.2.symm.trans d.2.2)
    subst j
    exact ih l

theorem free : Disjoint ((basin Q f g u).image g) ((Q \ basin Q f g u).image f) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨i,m,rfl⟩ := mem_image.mp a
  obtain ⟨j,n,e⟩ := mem_image.mp b
  obtain ⟨q,h⟩ := mem_sdiff.mp n
  exact h (mem_filter.mpr ⟨q,Relation.ReflTransGen.head
    (show step Q f g j i from ⟨q,(mem_filter.mp m).1,e⟩) (mem_filter.mp m).2⟩)

theorem witnesses (w : Set.InjOn g Q) (s : M ⊆ Q)
    (miss : ∀ u ∈ M, f u ∉ Q.image g) (B : ι → Prop) (R : ι → ι → Prop)
    (block : ∀ X ⊆ Q, (∃ u ∈ M, u ∈ X) → Disjoint (X.image g) ((Q \ X).image f) →
      ∃ i ∈ X, B i ∨ ∃ j ∈ Q \ X, R j i) :
    ∃ σ : ι → ι, Set.InjOn σ M ∧ ∀ u ∈ M, σ u ∈ basin Q f g u ∧
      (B (σ u) ∨ ∃ j ∈ Q \ basin Q f g u, R j (σ u)) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl e => exact ⟨id,Set.injOn_id _,fun u => (e.false u).elim⟩
  | inr e =>
    have pay (u) (m : u ∈ M) := block (basin Q f g u) (filter_subset _ _)
      ⟨u,m,mem_filter.mpr ⟨s m,.refl⟩⟩ free
    choose! σ h using pay
    refine ⟨σ,?_,h⟩
    intro i m j n eq
    have t := (mem_filter.mp (h i m).1).2
    rw [eq] at t
    exact terminal w (miss i m) (miss j n) t (mem_filter.mp (h j n).1).2
end BurrChains
