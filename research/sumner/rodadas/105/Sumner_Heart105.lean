import Sumner_Pruning104

namespace SumnerLocal.Round105
open Finset SumnerLocal.Round104
variable {V : Type*} [DecidableEq V] (D : V → V → Prop)

/-- Grow a terminal set to any specified size, retaining all its vertices. -/
theorem terminal_prefix {S A : Finset V} (sub : A ⊆ S) (closed : Terminal D S A)
    (sinkExists : ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, ∀ y ∈ U, ¬ D x y)
    (k : Nat) (bound : A.card + k ≤ S.card) :
    ∃ B ⊆ S, A ⊆ B ∧ Terminal D S B ∧ B.card = A.card + k := by
  induction k generalizing A with
  | zero => exact ⟨A,sub,Subset.rfl,closed,by omega⟩
  | succ k ih =>
    have hU : (S \ A).Nonempty := by
      by_contra! h
      have h' : S ⊆ A := by simpa using h
      have := card_le_card h'
      omega
    obtain ⟨x,hx,no⟩ := sinkExists _ (sdiff_subset _ _) hU
    obtain ⟨xs,xa⟩ := mem_sdiff.mp hx
    have ci := card_insert_of_not_mem xa
    have cl : Terminal D S (insert x A) := by
      intro u hu v hv uv
      rcases mem_insert.mp hu with eq | old
      · subst u
        by_contra h
        exact no v (mem_sdiff.mpr ⟨hv,fun ha => h (mem_insert_of_mem ha)⟩) uv
      · exact mem_insert_of_mem (closed u old v hv uv)
    obtain ⟨B,bs,ab,cb,num⟩ := ih (insert_subset xs sub) cl (by omega)
    exact ⟨B,bs,(subset_insert _ _).trans ab,cb,by omega⟩

/-- Restoring external vertices with a unique successor in the kernel
keeps the enlarged kernel terminal. -/
theorem restore_terminal {S A W : Finset V} (hA : Terminal D S A)
    (hW : ∀ x ∈ W, ∃ t ∈ A, ∀ y ∈ S, D x y → y=t) : Terminal D S (A ∪ W) := by
  intro x hx y hy hxy
  apply mem_union_left
  rcases mem_union.mp hx with ha | hw
  · exact hA x ha y hy hxy
  · obtain ⟨t,ht,only⟩ := hW x hw
    exact (only y hy hxy).symm ▸ ht

theorem unit_degrees (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d)
    (budget : ds.sum ≤ ds.length) : ∀ d ∈ ds, d = 1 := by
  have lo (xs : List Nat) (hp : ∀ x ∈ xs, 0 < x) : xs.length ≤ xs.sum := by
    induction xs with
    | nil => decide
    | cons a xs ih =>
      have ha := hp a (by simp)
      have ht := ih (fun x hx => hp x (by simp [hx]))
      simp only [List.length_cons,List.sum_cons]
      omega
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := pos a (by simp)
    have hp : ∀ x ∈ ds, 0 < x := fun x hx => pos x (by simp [hx])
    have ht := lo ds hp
    simp only [List.length_cons,List.sum_cons] at budget
    intro d hd
    rcases List.mem_cons.mp hd with eq | mem
    · omega
    · exact ih hp (by omega) d mem

/-- The four-heart predicate as it occurs (negated) in R4.H2. -/
def FourHeart [Fintype V] [DecidableRel D] : Prop :=
  ∃ u : Fin 4 → V, Function.Injective u ∧
    (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D (u j) (u i) ∨ D (u i) (u j))) ∧
    ∃ A : Finset V, (∀ i, u i ∉ A) ∧
      (∀ x ∈ A, (univ.filter fun z => D z x).card = 1) ∧
      (∀ y, (∀ i, y ≠ u i) → y ∉ A → (univ.filter (D y)).card = 1) ∧
      (∀ x ∈ A, ∀ y, (∀ i, y ≠ u i) → y ∉ A → ¬ D x y ∧ ¬ D y x)

theorem radial_heart [Fintype V] [DecidableRel D] (u : Fin 4 → V)
    (inj : Function.Injective u) (rad : ∀ i : Fin 4, i.val ≠ 0 → D (u 0) (u i))
    (w : V) (off : ∀ i, u i ≠ w) (pred : ∀ z, D z w ↔ z=u 0)
    (sink : ∀ z, ¬ D w z)
    (regular : ∀ y, (∀ i, y ≠ u i) → y ≠ w → (univ.filter (D y)).card = 1) :
    FourHeart D := by
  refine ⟨u,inj,fun i hi => ⟨0,Nat.pos_of_ne_zero hi,Or.inl (rad i hi)⟩,
    {w},fun i => by simpa using off i,?_,?_,?_⟩
  · intro x hx
    have e : x=w := mem_singleton.mp hx
    subst x
    have hset : (univ.filter fun z => D z w) = {u 0} := by
      ext z
      simp [pred]
    rw [hset,card_singleton]
  · intro y hu hw
    exact regular y hu (fun e => hw (mem_singleton.mpr e))
  · intro x hx y hu _
    have e : x=w := mem_singleton.mp hx
    subst x
    exact ⟨sink y, fun h => hu 0 ((pred y).mp h)⟩
set_option linter.hashCommand false
#print axioms terminal_prefix
#print axioms restore_terminal
#print axioms unit_degrees
#print axioms radial_heart
end SumnerLocal.Round105
