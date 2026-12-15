import Far

/-!
# Saturated positions for a local exchange
LKS-16, @rafajero with Codex. Counting component of L217.
The tree is on k+1 vertices. A parent map is needed only for the boundary.
-/
open SimpleGraph Finset
namespace LKS.Exchange
variable {k : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Charge all vertices in a set, accounting for a distinguished vertex
outside that set. Vertices of degree one pay one unit less than two. -/
theorem charge (ht : T.IsTree) (pos : 1 ≤ k) (B : Finset (Fin (k+1)))
    {w : Fin (k+1)} (out : w ∉ B) :
    (B.biUnion (fun v => T.neighborFinset v)).card + T.degree w ≤
      2*B.card + (univ.filter fun i => T.degree i = 1).card := by
  have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  let J := (insert w B)ᶜ
  have lower : 2*J.card ≤ (∑ i ∈ J, T.degree i) + (J.filter fun i => T.degree i = 1).card := by
    have h : (∑ _i ∈ J, (2 : ℕ)) ≤
        ∑ i ∈ J, (T.degree i + if T.degree i = 1 then 1 else 0) := by
      apply sum_le_sum
      intro i _
      have hp : 1 ≤ T.degree i := ht.connected.preconnected.degree_pos_of_nontrivial _
      split <;> omega
    rw [sum_add_distrib, ← sum_filter] at h
    simpa [Nat.mul_comm] using h
  have sub : J.filter (fun i => T.degree i = 1) ⊆ univ.filter (fun i => T.degree i = 1) :=
    filter_subset_filter _ (subset_univ _)
  have le := card_le_card sub
  have order : (insert w B).card + J.card = k+1 := by
    rw [card_add_card_compl, Fintype.card_fin]
  rw [card_insert_of_notMem out] at order
  have total : (∑ i ∈ insert w B, T.degree i) + (∑ i ∈ J, T.degree i) = 2*k := by
    have edge := ht.card_edgeFinset
    rw [Fintype.card_fin] at edge
    rw [sum_add_sum_compl, T.sum_degrees_eq_twice_card_edges]
    omega
  rw [sum_insert out] at total
  have count : (B.biUnion (fun v => T.neighborFinset v)).card ≤ ∑ x ∈ B, T.degree x := by
    simpa only [card_neighborFinset_eq_degree] using card_biUnion_le (s := B) (t := fun v => T.neighborFinset v)
  omega

/-- With A the occupied neighbors of a candidate, some position in A
has all of its tree neighbors in A. This is a one-step exchange witness. -/
theorem good (ht : T.IsTree) {t : ℕ}
    (lim : 2*(k+1)+(univ.filter fun i => T.degree i = 1).card ≤ 3*t+4)
    {p : Fin (k+1) → Fin (k+1)} (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {U A : Finset (Fin (k+1))} (up : ∀ i ∈ U, p i ∈ U)
    {w : Fin (k+1)} (out : w ∉ U) (link : ∃ x ∈ U, T.Adj x w)
    (sub : A ⊆ U) (many : t < A.card + (T.neighborFinset w \ U).card)
    (kids : 0 < (T.neighborFinset w \ U).card) :
    ∃ v ∈ A, ∀ i, T.Adj v i → i ∈ A := by
  obtain ⟨x,hx,xw⟩ := link
  have pos : 1 ≤ k := by
    have h := xw.ne
    have := x.isLt
    have := w.isLt
    omega
  have pw := (par x w xw).resolve_left (fun e => out (e ▸ up x hx))
  let K := T.neighborFinset w \ U
  let B := U \ A
  let J := (U ∪ K)ᶜ
  have dis : Disjoint U K := disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 h
  have nw : w ∈ J := by
    apply mem_compl.mpr
    intro h
    exact ((T.mem_neighborFinset _ _).mp (mem_sdiff.mp ((mem_union.mp h).resolve_left out)).1).ne rfl
  have order : U.card + K.card + J.card = k+1 := by
    rw [← card_union_of_disjoint dis,card_add_card_compl,Fintype.card_fin]
  have extra : K.card + 1 ≤ T.degree w := by
    have no : x ∉ K := fun h => (mem_sdiff.mp h).2 hx
    have inc : insert x K ⊆ T.neighborFinset w :=
      insert_subset (T.mem_neighborFinset _ _ |>.mpr xw.symm) sdiff_subset
    simpa only [card_insert_of_notMem no,card_neighborFinset_eq_degree] using card_le_card inc
  have hs := charge ht pos B (w := w) (fun h => out (mem_sdiff.mp h).1)
  have sizes : B.card + A.card = U.card := card_sdiff_add_card_eq_card sub
  by_contra! bad
  have cover : A ⊆ (B.biUnion (fun v => T.neighborFinset v)) ∪ J.image p := by
    intro v hv
    obtain ⟨i,vi,notin⟩ := bad v hv
    by_cases used : i ∈ U
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨used,notin⟩,
        (T.mem_neighborFinset _ _).mpr vi.symm⟩)
    have pi := (par v i vi).resolve_left (fun e => used (e ▸ up v (sub hv)))
    have fresh : i ∉ K := by
      intro hi
      have wi := (T.mem_neighborFinset _ _).mp (mem_sdiff.mp hi).1
      rcases par w i wi with h|h
      · exact used ((pw.symm.trans h) ▸ hx)
      · exact out ((pi.symm.trans h) ▸ sub hv)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_compl.mpr (fun e =>
      fresh ((mem_union.mp e).resolve_left used)),pi⟩)
  have tot := (card_le_card cover).trans (card_union_le _ _)
  have small : (J.image p).card ≤ J.card := card_image_le
  have one := card_pos.mpr (show J.Nonempty from ⟨_,nw⟩)
  change t < A.card + K.card at many
  omega
end LKS.Exchange
