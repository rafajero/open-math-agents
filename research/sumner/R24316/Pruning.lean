import Arms
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {W : Type} [DecidableEq W] {D : Digraph W}

theorem peel [Fintype W] (tree : IsOrientedTree D)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C) (r : ℕ) :
    ∃ E ⊆ B ∪ C, E.card ≤ r ∧ v ∉ E ∧ w ∉ E ∧
      (∀ i ∈ B ∪ C, ∀ j ∈ E, D.Adj i j → i ∈ E) ∧
      (E.card=r ∨ Rooted D (insert o ((B ∪ C) \ E)) o) := by
  classical
  let F := (B ∪ C).powerset.filter fun E => E.card ≤ r ∧ v ∉ E ∧ w ∉ E ∧
    (∀ i ∈ B ∪ C, ∀ j ∈ E, D.Adj i j → i ∈ E)
  obtain ⟨E,hE,best⟩ := exists_max_image F Finset.card (show F.Nonempty from ⟨∅,by simp [F]⟩)
  obtain ⟨s,c,x,y,h⟩ := mem_filter.mp hE
  refine ⟨E,mem_powerset.mp s,c,x,y,h,?_⟩
  by_cases eq : E.card=r
  · exact Or.inl eq
  right
  apply rooted tree (mem_insert_self _ _)
  intro j hj ne
  have m := (mem_insert.mp hj).resolve_left ne
  by_cases a : j=v
  · subst j; exact ⟨o,mem_insert_self _ _,plan.exitB⟩
  by_cases b : j=w
  · subst j; exact ⟨o,mem_insert_self _ _,plan.exitC⟩
  obtain ⟨sj,nj⟩ := mem_sdiff.mp m
  by_contra! no
  have plus := card_insert_of_notMem nj
  have add : insert j E ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset sj (mem_powerset.mp s)),by omega,
      by simp [Ne.symm a,x],by simp [Ne.symm b,y],?_⟩
    intro i hi t ht arc
    rcases mem_insert.mp ht with e|e
    · subst t
      by_cases z : i ∈ E
      · exact mem_insert_of_mem z
      exact (no i (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,z⟩)) arc).elim
    exact mem_insert_of_mem (h i hi t e arc)
  have := best _ add
  omega

#print axioms peel
end SumnerLowDegree.Sequence
