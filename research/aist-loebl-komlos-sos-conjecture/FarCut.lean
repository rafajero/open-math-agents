import Moving
/-!
# Peeling with a price attached to each column
LKS-15, @rafajero with Codex. Extension of LKS.Moving.core (L194).
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
namespace LKS.Far
variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Each column y has its own threshold w y. A moved row costs at most r.
The correction at the stopping size b is valid whenever b is a lower
bound for the column thresholds. No median or tree is required. -/
theorem weighted (w : Fin n → ℕ) (r q b : ℕ) (X Y : Finset (Fin n))
    (dis : Disjoint X Y) (floor0 : ∀ y, b ≤ w y) (bx : b ≤ X.card)
    (cost : ∀ x ∈ X, w x ≤ r)
    (many : 2 * ((r+q)*X.card + ∑ y ∈ Y, w y) + b*(b-1) <
      score G X Y + 2*((r+q)*b)) :
    ∃ U ⊆ X, ∃ V ⊆ X ∪ Y, Disjoint U V ∧ b < U.card ∧
      (∀ x ∈ U, q < degIn G V x) ∧ ∀ y ∈ V, w y < degIn G U y := by
  have bigger : b < X.card := by
    by_contra! small
    have bound := score_cap G X Y
    have eq := bx.antisymm small
    have lower : b * Y.card ≤ ∑ y ∈ Y, w y := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (s := Y) (f := fun _ => b) (g := w) (fun i _ => floor0 i))
    rw [← eq] at bound many
    omega
  by_cases rows : ∀ x ∈ X, q < degIn G Y x
  · by_cases cols : ∀ y ∈ Y, w y < degIn G X y
    · exact ⟨X, Subset.refl _, Y, subset_union_right, dis, bigger, rows, cols⟩
    push Not at cols
    obtain ⟨y, hy, bad⟩ := cols
    have pass : 2 * ((r+q)*X.card + ∑ i ∈ Y.erase y, w i) + b*(b-1) <
        score G X (Y.erase y) + 2*((r+q)*b) := by
      unfold score at many ⊢
      rw [sum_degIn_comm G X Y, ← sum_erase_add Y w hy, ← sum_erase_add Y (degIn G X) hy] at many
      rw [sum_degIn_comm G X (Y.erase y)]
      omega
    have cy := card_erase_add_one hy
    obtain ⟨U, hu, V, hv, rest⟩ := weighted w r q b X (Y.erase y)
      (Disjoint.mono_right (erase_subset _ _) dis) floor0 bx cost pass
    exact ⟨U, hu, V, hv.trans (union_subset_union (Subset.refl _) (erase_subset _ _)), rest⟩
  push Not at rows
  obtain ⟨x, hx, bad⟩ := rows
  have cx := card_erase_add_one hx
  have out : x ∉ Y := fun hy => disjoint_left.mp dis hx hy
  have dy := card_insert_of_notMem out
  have next : Disjoint (X.erase x) (insert x Y) :=
    disjoint_insert_right.mpr ⟨notMem_erase _ _, Disjoint.mono_left (erase_subset _ _) dis⟩
  have pass : 2 * ((r+q)*(X.erase x).card + ∑ y ∈ insert x Y, w y) + b*(b-1) <
      score G (X.erase x) (insert x Y) + 2*((r+q)*b) := by
    rw [sum_insert out]
    have := cost x hx
    rw [score_move G dis hx, ← cx, Nat.mul_add (r+q), mul_one] at many
    omega
  obtain ⟨U, hu, V, hv, rest⟩ := weighted w r q b (X.erase x) (insert x Y) next floor0 (by omega) (fun i hi => cost i (mem_erase.mp hi).2) pass
  have sub : X.erase x ∪ insert x Y ⊆ X ∪ Y := by
    intro v h
    rcases mem_union.mp h with a|a
    · exact mem_union_left _ (mem_erase.mp a).2
    rcases mem_insert.mp a with rfl|a
    · exact mem_union_left _ hx
    exact mem_union_right _ a
  exact ⟨U, hu.trans (erase_subset _ _), V, hv.trans sub, rest⟩
termination_by 2 * X.card + Y.card
decreasing_by all_goals omega

/-- A high column needs only r+1 neighbors among the surviving rows.
A low column still needs p+1. -/
theorem asymmetric {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v)
    {p r q b : ℕ} (rp : r ≤ p) (br : b ≤ r) (bh : b ≤ H.card)
    (many : 2*((r+q)*H.card + p*Hᶜ.card) + b*(b-1) <
      score G H Hᶜ + 2*((r+q)*b)) :
    ∃ U ⊆ H, ∃ V, Disjoint U V ∧ b < U.card ∧
      (∀ x ∈ U, q < degIn G V x) ∧ (∀ y ∈ V, r < degIn G U y) ∧
      ∀ y ∈ V, G.degree y < k → p < degIn G U y := by
  let w (y : Fin n) := if y ∈ H then r else p
  have wt : ∑ y ∈ Hᶜ, w y = p*Hᶜ.card := by
    calc
      _ = ∑ _ ∈ Hᶜ, p := sum_congr rfl (fun i hi => if_neg (mem_compl.mp hi))
      _ = _ := by simp [Nat.mul_comm]
  have lower (y) : r ≤ w y := by unfold w; split <;> omega
  rw [← wt] at many
  obtain ⟨U,sub,V,_,dis,big,rows,cols⟩ := weighted G w r q b H Hᶜ disjoint_compl_right
    (fun y => br.trans (lower y)) bh (fun x hx => le_of_eq (if_pos hx)) many
  refine ⟨U,sub,V,dis,big,rows,fun y hy => (lower y).trans_lt (cols y hy),?_⟩
  intro y hy l
  have out : y ∉ H := by rw [defh]; simp [Nat.not_le.mpr l]
  simpa only [w, if_neg out] using cols y hy

end LKS.Far
