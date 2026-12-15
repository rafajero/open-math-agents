import Restore
/-!
# Removing selected pairs from the tree
LKS-21, @rafajero with Codex. The number of row positions required by
the cut drops by one per selected pair. The other endpoint stays in K.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.CutTree
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {A Q : Finset (Fin (k+1))} {H X₀ Y₀ : Finset (Fin n)}

/-- Choosing the leaf at each selected column produces a connected core
after pruning (connectivity follows from the last property via Pruned.reach).
No assumption about the degrees at the row positions is imposed. -/
theorem prune (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (selected : ∀ j ∈ Q, j ∉ A ∧ T.degree j = 2 ∧ ∃ l, T.Adj j l ∧ T.degree l ≤ 1)
    (common : ∃ r ∈ A, ∀ j ∉ A, 3 ≤ T.degree j → T.Adj r j) :
    ∃ K S : Finset (Fin (k+1)), ∃ r ∈ K, r ∉ S ∧ (K \ S).card + Q.card = A.card ∧
      (∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S)) ∧
      (∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i) ∧
      (∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i) ∧
      (∀ i ∈ K, i ∈ S → T.neighborFinset i ⊆ K) ∧
      ∀ j ∉ K, 2 ≤ T.degree j → j ∈ Q ∧ T.degree j = 2 ∧
        ∃ i ∈ K, T.Adj i j ∧ ∃ l ∉ K, l ≠ i ∧ T.Adj j l ∧ T.degree l ≤ 1 := by
  classical
  obtain ⟨root,ra,adj⟩ := common
  choose! z hz using fun j hj => (selected j hj).2.2
  let R := A \ Q.image z
  let S := (Aᶜ.filter fun j => 2 ≤ T.degree j) \ Q
  let K := R ∪ S
  have sc (i) : i ∈ S ↔ i ∉ A ∧ 2 ≤ T.degree i ∧ i ∉ Q := by
    simp [S,and_assoc]
  have row (i) (hi : i ∈ K) : i ∈ S ↔ i ∉ A := by
    refine ⟨fun h => ((sc i).mp h).1,fun h =>
      (mem_union.mp hi).resolve_left (fun hr => h (mem_sdiff.mp hr).1)⟩
  have za : Q.image z ⊆ A := by
    intro l hl
    obtain ⟨j,jq,rfl⟩ := mem_image.mp hl
    exact (part _ _ (hz j jq).1.symm).mpr (selected j jq).1
  have uniq (j) (jq : j ∈ Q) (i) (ij : T.Adj i (z j)) : i = j := by
    have one : (T.neighborFinset (z j)).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree];exact (hz j jq).2
    exact card_le_one.mp one _ ((T.mem_neighborFinset _ _).mpr ij.symm)
      _ ((T.mem_neighborFinset _ _).mpr (hz j jq).1.symm)
  have inj : Set.InjOn z (Q : Set _) := by
    intro i hi j hj e
    exact uniq j hj i (e ▸ (hz i hi).1)
  have total : (K \ S).card + Q.card = A.card := by
    have eq : K \ S = R := by
      ext i
      exact ⟨fun h => (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2,
        fun h => mem_sdiff.mpr ⟨mem_union_left _ h,fun g =>
          ((sc _).mp g).1 (mem_sdiff.mp h).1⟩⟩
    rw [eq,← card_image_of_injOn inj]
    exact card_sdiff_add_card_eq_card za
  have kept (j) (jq : j ∈ Q) : ∃ i ∈ R, T.Adj i j := by
    have ji : z j ∈ T.neighborFinset j := (T.mem_neighborFinset _ _).mpr (hz j jq).1
    have many : 0 < ((T.neighborFinset j).erase (z j)).card := by
      have := card_erase_add_one ji
      rw [card_neighborFinset_eq_degree,(selected j jq).2.1] at this
      omega
    obtain ⟨i,hi⟩ := card_pos.mp many
    obtain ⟨ne,ij⟩ := mem_erase.mp hi
    have a := ((T.mem_neighborFinset _ _).mp ij).symm
    refine ⟨i,mem_sdiff.mpr ⟨(part _ _ a).mpr (selected j jq).1,?_⟩,a⟩
    intro h
    obtain ⟨t,tq,eq⟩ := mem_image.mp h
    have e := uniq t tq j (by rw [eq];exact a.symm)
    exact ne (eq.symm.trans (congrArg z e.symm))
  have nonempty : R.Nonempty := by
    by_cases h : root ∈ Q.image z
    · obtain ⟨j,jq,_⟩ := mem_image.mp h
      obtain ⟨i,ir,_⟩ := kept j jq
      exact ⟨i,ir⟩
    exact ⟨root,mem_sdiff.mpr ⟨ra,h⟩⟩
  have settled (i) (si : i ∈ S) : T.neighborFinset i ⊆ K := by
    intro w hw
    have iw := (T.mem_neighborFinset _ _).mp hw
    have col := (sc _).mp si
    refine mem_union_left _ (mem_sdiff.mpr ⟨(part _ _ iw.symm).mpr col.1,?_⟩)
    intro h
    obtain ⟨j,jq,eq⟩ := mem_image.mp h
    exact col.2.2 ((uniq j jq i (by rw [eq];exact iw)).symm ▸ jq)
  have pivot : ∃ r ∈ R, ∀ i ∈ S, 3 ≤ T.degree i → T.Adj r i := by
    by_cases a : root ∈ R
    · exact ⟨root,a,fun i hi => adj i ((sc _).mp hi).1⟩
    obtain ⟨r,hr⟩ := nonempty
    exact ⟨r,hr,fun i hi d => False.elim (a
      ((mem_union.mp (settled i hi ((T.mem_neighborFinset _ _).mpr
        (adj i ((sc _).mp hi).1 d).symm))).resolve_right fun h => ((sc _).mp h).1 ra))⟩
  obtain ⟨r,hr,pick⟩ := pivot
  refine ⟨K,S,r,mem_union_left _ hr,fun h => ((sc _).mp h).1 (mem_sdiff.mp hr).1,total,
    ?_,?_,?_,fun i _ => settled i,?_⟩
  · intro i ik j jk ij
    rw [row _ ik,row _ jk,part _ _ ij]
  · intro i _ si
    unfold degIn
    rw [inter_eq_left.mpr (settled i si),card_neighborFinset_eq_degree]
    exact ((sc _).mp si).2.1
  · intro i _ si d
    exact pick i si (d.trans (degIn_le_degree T _ _))
  intro j jk high
  have out : j ∉ A := by
    intro ja
    have del : j ∈ Q.image z := by
      by_contra h
      exact jk (mem_union_left _ (mem_sdiff.mpr ⟨ja,h⟩))
    obtain ⟨i,iq,rfl⟩ := mem_image.mp del
    have := (hz i iq).2
    omega
  have jq : j ∈ Q := by
    by_contra h
    exact jk (mem_union_right _ ((sc _).mpr ⟨out,high,h⟩))
  obtain ⟨i,ir,ij⟩ := kept j jq
  have ik : i ∈ K := mem_union_left _ ir
  have zk : z j ∉ K := by
    intro h
    rcases mem_union.mp h with left|right
    · exact (mem_sdiff.mp left).2 (mem_image_of_mem z jq)
    exact ((sc _).mp right).1 (za (mem_image_of_mem _ jq))
  exact ⟨jq,(selected j jq).2.1,i,ik,ij,z j,zk,fun e => zk (e.symm ▸ ik),hz j jq⟩

end LKS.CutTree
