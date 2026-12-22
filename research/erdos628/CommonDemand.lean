import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- Rafael Jerônimo de Lima e Silva with Codex.
   A chromatic demand on common neighbours after deleting a set of vertices.
   The recolouring step extends the three-vertex argument from Erdős 628. -/
namespace E628.CP12
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
  {W C T : Finset V} {k : ℕ} {f : V → Fin k}

omit [DecidableEq V] in
theorem imageBound {α : Type} (g : V → α) [DecidableEq α]
    (p : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → g u ≠ g v) :
    (G.induce (T : Set V)).chromaticNumber.toNat ≤ (T.image g).card := by
  let l : (G.induce (T : Set V)).Coloring (↥(T.image g)) :=
    SimpleGraph.Coloring.mk (fun u => ⟨g u.val,mem_image_of_mem g u.property⟩)
      (fun {u v} d e => p u.val u.property v.val v.property d (congrArg Subtype.val e))
  exact ENat.toNat_le_of_le_natCast (by simpa using l.colorable.chromaticNumber_le)

/-- At equality in the deletion bound, every remaining colour has a common neighbour. -/
theorem saturatedDeletion (sz : C.Nonempty)
    (high : C.card + k ≤ (G.induce (W : Set V)).chromaticNumber.toNat)
    (p : ∀ u ∈ W \ C, ∀ v ∈ W \ C, G.Adj u v → f u ≠ f v) (i : Fin k) :
    ∃ v ∈ W \ C, f v = i ∧ ∀ a ∈ C, G.Adj v a := by
  classical
  by_contra! bad
  let A := (W \ C).filter fun v => f v = i
  have aux (u : V) : ∃ a ∈ C, u ∈ A → ¬ G.Adj u a := by
    by_cases m : u ∈ A
    · obtain ⟨a,h,n⟩ := bad u (mem_filter.mp m).1 (mem_filter.mp m).2
      exact ⟨a,h,fun _ => n⟩
    obtain ⟨a,h⟩ := sz
    exact ⟨a,h,fun t => (m t).elim⟩
  choose g gc no using aux
  let l : V → V ⊕ Fin k := fun u =>
    if u ∈ A then .inl (g u) else if u ∈ C then .inl u else .inr (f u)
  have proper : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → l u ≠ l v := by
    intro u m v n e
    by_cases a : u ∈ A
    · by_cases b : v ∈ A
      · exact (p u (mem_filter.mp a).1 v (mem_filter.mp b).1 e
          ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)).elim
      by_cases d : v ∈ C
      · simp only [l,if_pos a,if_neg b,if_pos d,ne_eq,Sum.inl.injEq]
        exact fun h => no u a (h.symm ▸ e)
      simp [l,a,b,d]
    by_cases b : v ∈ A
    · by_cases d : u ∈ C
      · simp only [l,if_neg a,if_pos b,if_pos d,ne_eq,Sum.inl.injEq]
        exact fun h => no v b (h ▸ e.symm)
      simp [l,a,b,d]
    by_cases c : u ∈ C
    · by_cases d : v ∈ C <;> simp [l,a,b,c,d,e.ne]
    by_cases d : v ∈ C
    · simp [l,a,b,c,d]
    simpa [l,a,b,c,d] using p u (mem_sdiff.mpr ⟨m,c⟩) v (mem_sdiff.mpr ⟨n,d⟩) e
  have inc : W.image l ⊆ C.image Sum.inl ∪ (univ.erase i).image Sum.inr := by
    intro t h
    obtain ⟨u,m,rfl⟩ := mem_image.mp h
    unfold l
    split
    · exact mem_union_left _ (mem_image_of_mem _ (gc u))
    next a =>
      split
      next b => exact mem_union_left _ (mem_image_of_mem _ b)
      next b =>
        exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr
          ⟨fun z => a (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,b⟩,z⟩),mem_univ _⟩))
  have low := (imageBound G l proper).trans ((card_le_card inc).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at low
  have pos := i.isLt
  omega

theorem commonDemand (sz : C.Nonempty)
    (high : C.card + k ≤ (G.induce (W : Set V)).chromaticNumber.toNat)
    (p : ∀ u ∈ W \ C, ∀ v ∈ W \ C, G.Adj u v → f u ≠ f v)
    (sub : T ⊆ W \ C) :
    ∃ U ⊆ W \ C, (G.induce (T : Set V)).chromaticNumber.toNat ≤ U.card ∧
      (∀ u ∈ U, (∀ a ∈ C, G.Adj u a) ∧ ∃ z ∈ T, ¬ G.Adj u z) ∧
      Set.InjOn f (U : Set V) := by
  classical
  choose v m e a using saturatedDeletion G sz high p
  let U := (T.image f).image v
  have z (i) (h : i ∈ T.image f) : ∃ t ∈ T, ¬ G.Adj (v i) t := by
    obtain ⟨t,l,rfl⟩ := mem_image.mp h
    exact ⟨t,l,fun d => p _ (m _) t (sub l) d (e _)⟩
  have inj : Function.Injective v := Function.LeftInverse.injective (show Function.LeftInverse f v from e)
  refine ⟨U,?_,?_,?_,?_⟩
  · intro u l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact m i
  · unfold U
    rw [card_image_of_injective _ inj]
    exact imageBound G f fun x b y c => p x (sub b) y (sub c)
  · intro u l
    obtain ⟨i,b,rfl⟩ := mem_image.mp l
    exact ⟨a i,z i b⟩
  · intro u b w c t
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    obtain ⟨j,_,rfl⟩ := mem_image.mp c
    exact congrArg v ((e i).symm.trans (t.trans (e j)))
end E628.CP12
