import StarCopy
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {W : Type} [DecidableEq W] {D : Digraph W}

theorem arm (tree : IsOrientedTree D) {S X : Finset W} {o v : W}
    (root : Rooted D S o) (xs : X ⊆ S) (off : o ∉ X) (big : 2 ≤ X.card)
    (sep : ∀ i ∈ S, ∀ j ∈ X, j ≠ v → D.Adj i j → i ∈ X) :
    1 ≤ (X ∩ parents D S).card ∧ (2 ≤ (X ∩ parents D S).card ∨ IsFan D X v) := by
  have prev (j : W) (hj : j ∈ X) (ne : j ≠ v) :
      ∃ i ∈ X ∩ parents D S, D.Adj i j := by
    obtain ⟨i,hi,a⟩ := root.prev j (xs hj) (fun e => off (e ▸ hj))
    exact ⟨i,mem_inter.mpr ⟨sep i hi j hj ne a,par.mpr ⟨hi,j,xs hj,a⟩⟩,a⟩
  have h : (X.erase v).Nonempty := card_pos.mp (by
    by_cases hv : v ∈ X
    · have := card_erase_add_one hv; omega
    rw [erase_eq_of_notMem hv];omega)
  obtain ⟨j,hj⟩ := h
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  obtain ⟨i,hi,_⟩ := prev j hj ne
  refine ⟨card_pos.mpr ⟨i,hi⟩,?_⟩
  by_cases h : 2 ≤ (X ∩ parents D S).card
  · exact Or.inl h
  right
  intro x hx y hy a
  by_contra neq
  obtain ⟨z,hz,b⟩ := prev x hx neq
  have m : x ∈ X ∩ parents D S := mem_inter.mpr ⟨hx,par.mpr ⟨xs hx,y,xs hy,a⟩⟩
  obtain ⟨T,_,ori⟩ := tree
  exact h (one_lt_card.mpr ⟨z,hz,x,m,(ori.1 _ _ b).ne⟩)

theorem countArms [Fintype W] (tree : IsOrientedTree D)
    {o u v w : W} {A B C E : Finset W} (plan : Layout D o u v w A B C)
    (ve : v ∉ E) (b : 2 ≤ (B \ E).card) (c : 2 ≤ (C \ E).card)
    (root : Rooted D (insert o ((B ∪ C) \ E)) o) :
    let k := (parents D (insert o ((B ∪ C) \ E))).card
    3 ≤ k ∧ (4 ≤ k ∨ IsFan D (B \ E) v) ∧
      (5 ≤ k ∨ IsFan D (B \ E) v ∨ IsFan D (C \ E) w) := by
  let S := insert o ((B ∪ C) \ E)
  let J := parents D S
  let X := B \ E
  let Y := C \ E
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  have bc := (disjoint_union_left.mp plan.ac).2
  have ac := (disjoint_union_left.mp plan.ac).1
  have xs : X ⊆ S := fun _ h => mem_insert_of_mem (mem_sdiff.mpr
    ⟨mem_union_left _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have ys : Y ⊆ S := fun _ h => mem_insert_of_mem (mem_sdiff.mpr
    ⟨mem_union_right _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have ox : o ∉ X := fun h => off.1.2 (mem_sdiff.mp h).1
  have oy : o ∉ Y := fun h => off.2 (mem_sdiff.mp h).1
  have stay (i : W) (hi : i ∈ S) (ne : i ≠ o) := (mem_sdiff.mp ((mem_insert.mp hi).resolve_left ne)).2
  have L := arm tree root xs ox b (v:=v) (by
    intro i hi j hj ne a
    have y := (mem_sdiff.mp hj).1
    rcases plan.arcs i j a with h|h|h|h|h|h
    · exact (off.1.2 (h.2 ▸ y)).elim
    · exact (ne h.2).elim
    · exact (disjoint_left.mp bc y (h.2.symm ▸ plan.right)).elim
    · exact (disjoint_left.mp plan.ab h.2 y).elim
    · exact mem_sdiff.mpr ⟨h.1,stay i hi (fun e => off.1.2 (e ▸ h.1))⟩
    exact (disjoint_left.mp bc y h.2).elim)
  have R := arm tree root ys oy c (v:=w) (by
    intro i hi j hj ne a
    have y := (mem_sdiff.mp hj).1
    rcases plan.arcs i j a with h|h|h|h|h|h
    · exact (off.2 (h.2 ▸ y)).elim
    · exact (disjoint_left.mp bc (h.2.symm ▸ plan.mid) y).elim
    · exact (ne h.2).elim
    · exact (disjoint_left.mp ac h.2 y).elim
    · exact (disjoint_left.mp bc h.2 y).elim
    exact mem_sdiff.mpr ⟨h.1,stay i hi (fun e => off.2 (e ▸ h.1))⟩)
  have op : o ∈ J := par.mpr ⟨root.root,v,xs (mem_sdiff.mpr ⟨plan.mid,ve⟩),plan.exitB⟩
  have sub : insert o ((X ∩ J) ∪ (Y ∩ J)) ⊆ J :=
    insert_subset op (union_subset inter_subset_right inter_subset_right)
  have z := card_le_card sub
  have sep : Disjoint (X ∩ J) (Y ∩ J) := bc.mono
    (inter_subset_left.trans sdiff_subset) (inter_subset_left.trans sdiff_subset)
  rw [card_insert_of_notMem (by simp [ox,oy]),card_union_of_disjoint sep] at z
  change 3 ≤ J.card ∧ (4 ≤ J.card ∨ IsFan D X v) ∧ (5 ≤ J.card ∨ IsFan D X v ∨ IsFan D Y w)
  change 1 ≤ (X ∩ J).card ∧ (2 ≤ (X ∩ J).card ∨ IsFan D X v) at L
  change 1 ≤ (Y ∩ J).card ∧ (2 ≤ (Y ∩ J).card ∨ IsFan D Y w) at R
  constructor
  · omega
  constructor
  · exact L.2.imp_left (fun _ => by omega)
  rcases L.2 with l|l
  · exact R.2.imp (fun _ => by omega) Or.inr
  exact Or.inr (Or.inl l)

#print axioms arm
#print axioms countArms
end SumnerLowDegree.Sequence
