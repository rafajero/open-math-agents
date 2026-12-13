import Mixed6
import CenterPlus
open SimpleGraph Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (exists_orientedTree_of_acyclic)
namespace SumnerLowDegree.Leaves
open Mixed Branches
variable {W : Type} [DecidableEq W]

theorem forest {D : Digraph W} (tree : IsOrientedTree D) {S : Finset W}
    {o : W} (ho : o ∈ S) (Z : Finset W) (sep : Disjoint S Z) :
    ∃ H : SimpleGraph W, H.IsAcyclic ∧
      (⟨fun i j => (i ∈ S ∧ j ∈ S ∧ D.Adj i j) ∨ (i=o ∧ j ∈ Z)⟩ : Digraph W).IsOrientation H ∧
      ∀ i j, H.Adj i j → i ∈ S ∪ Z := by
  induction Z using Finset.induction_on with
  | empty =>
    obtain ⟨T,ht,ori⟩ := tree
    let H : SimpleGraph W := {
      Adj := fun i j => i ∈ S ∧ j ∈ S ∧ T.Adj i j
      symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
    refine ⟨H,ht.isAcyclic.anti (fun _ _ h => h.2.2),⟨?_,?_⟩,
      fun _ _ h => mem_union_left _ h.1⟩
    · intro i j h
      simp only [notMem_empty, and_false,or_false] at h
      exact ⟨h.1,h.2.1,ori.1 _ _ h.2.2⟩
    intro i j h
    simpa only [h.1,h.2.1,true_and,and_false,or_false,notMem_empty] using ori.2 i j h.2.2
  | @insert x Z hx ih =>
    have xs : x ∉ S := fun h => disjoint_left.mp sep h (mem_insert_self _ _)
    have ne : x ≠ o := fun e => xs (e.symm ▸ ho)
    obtain ⟨H,ac,ori,mem⟩ := ih (sep.mono_right (subset_insert _ _))
    have iso (j : W) (h : H.Adj x j) : False := (mem_union.mp (mem x j h)).elim xs hx
    have nr : ¬ H.Reachable x o := by
      rintro ⟨p⟩
      cases p with
      | nil => exact ne rfl
      | cons h _ => exact iso _ h
    refine ⟨H ⊔ edge x o, ac.sup_edge_of_not_reachable nr, ⟨?_,?_⟩,?_⟩
    · intro i j h
      rcases h with h|⟨rfl,m⟩
      · exact Or.inl (ori.1 i j (Or.inl h))
      rcases mem_insert.mp m with rfl|h
      · exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,ne.symm⟩)
      exact Or.inl (ori.1 _ _ (Or.inr ⟨rfl,h⟩))
    · intro i j h
      rcases h with a|a
      · have ix : i ≠ x := fun e => iso j (e ▸ a)
        have jx : j ≠ x := fun e => iso i (e ▸ a.symm)
        simpa only [mem_insert,ix,jx,false_or] using ori.2 i j a
      rcases ((edge_adj _ _ _ _).mp a).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [xs,ne]
    intro i j h
    rcases h with a|a
    · exact union_subset_union (show S ⊆ S from Subset.rfl) (subset_insert x Z) (mem i j a)
    rcases ((edge_adj _ _ _ _).mp a).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_right _ (mem_insert_self _ _)
    exact mem_union_left _ ho

variable {V : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {D : Digraph W} {G : Digraph V}

theorem extra {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {S Z : Finset W} {o : W} (ho : o ∈ S) (sep : Disjoint S Z)
    (lt : S.card + Z.card < n) {U : Finset V}
    (room : max 1 (2*(S.card+Z.card)-2) ≤ U.card) :
    ∃ f : W → V, MapOn D G S f ∧ (∀ i ∈ S, f i ∈ U) ∧
      ∃ K ⊆ U, K.card=Z.card ∧ (∀ y ∈ K, G.Adj (f o) y) ∧ ∀ i ∈ S, f i ∉ K := by
  classical
  let : Nonempty W := ⟨o⟩
  obtain ⟨H,ac,orient,_⟩ := forest tree ho Z sep
  obtain ⟨D',sub,tr⟩ := exists_orientedTree_of_acyclic _ ac orient
  have a : S ⊆ S ∪ Z := subset_union_left
  have b : Z ⊆ S ∪ Z := subset_union_right
  have sz := card_union_of_disjoint sep
  obtain ⟨_,su,_,_,_,f,_,fm,fi,fe⟩ := fit ih tr tour (a ho) (by omega) (U:=U) (by omega)
  refine ⟨f,⟨fun i hi j hj => fi i (a hi) j (a hj),
    fun i hi j hj h => fe i (a hi) j (a hj) (sub i j (Or.inl ⟨hi,hj,h⟩))⟩,
    fun i hi => su (fm i (a hi)), Z.image f,image_subset_iff.mpr fun i hi => su (fm i (b hi)),
    card_image_of_injOn (fun i hi j hj => fi i (b hi) j (b hj)),?_,?_⟩
  · intro _ m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact fe o (a ho) j (b hj) (sub o j (Or.inr ⟨rfl,hj⟩))
  intro i hi m
  obtain ⟨j,hj,e⟩ := mem_image.mp m
  exact disjoint_left.mp sep hi ((fi j (b hj) i (a hi) e) ▸ hj)
#print axioms forest
#print axioms extra
end SumnerLowDegree.Leaves
