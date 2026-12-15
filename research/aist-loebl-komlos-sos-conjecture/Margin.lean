import Third

/-!
# Retaining the finite correction
LKS-16, @rafajero with Codex. The two sides may be interchanged.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
namespace LKS.Third

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- A strict inequality with the actual number of low vertices. -/
theorem margin (hn : 1 ≤ n) (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v) (med : n ≤ 2*H.card)
    {A R D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defr : R = A.filter fun i => 2 ≤ T.degree i)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {j : ℕ} (jr : j ≤ R.card-1) (jh : j ≤ H.card)
    (gap : 3*((D.card-2)*H.card) + 2*((A.card-1)*Hᶜ.card) + j*(j-1) <
      2*(k*H.card) + 2*((D.card-2)*j)) : Nonempty (T.Copy G) := by
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  by_contra fail
  obtain ⟨_,dm,rc,cc,eq⟩ := Far.shape hn ht orig fail part (C := C) rfl defr defd
  have ra : R.card ≤ A.card := by rw [defr]; exact card_le_card (filter_subset _ _)
  have stop := Far.room ht defh part (C := C) rfl defr (card_pos.mp (by omega))
    (p := A.card-1) (r := R.card-1) (q := C.card-1) (b := j)
    (by omega) (by omega) (by omega) (by omega) jr jh fail
  rw [show R.card-1+(C.card-1) = D.card-2 by omega] at stop
  have bound := upper ht (D := D) (by omega)
    (fun i hi => by rw [defd] at hi; simp only [mem_filter,mem_univ,true_and] at hi; omega)
    (H := H) (fun _ h => by rw [defh] at h; exact (mem_filter.mp h).2) fail
  omega

/-- Surplus over the uniform criterion can be paid for by the saved
columns, without any assumption on degrees within the high set. -/
theorem surplus (hn : 1 ≤ n) (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v) (med : n ≤ 2*H.card)
    {A R D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defr : R = A.filter fun i => 2 ≤ T.degree i)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {j s : ℕ} (jr : j ≤ R.card-1) (jh : j ≤ H.card)
    (size : 3*D.card ≤ 2*Aᶜ.card + 6 + s)
    (save : s*H.card + j*(j-1) < 2*((D.card-2)*j)) : Nonempty (T.Copy G) := by
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  by_contra fail
  obtain ⟨_,dm,rc,_,_⟩ := Far.shape hn ht orig fail part (C := C) rfl defr defd
  have ra : R.card ≤ A.card := by rw [defr]; exact card_le_card (filter_subset _ _)
  have order := card_add_card_compl A
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at order host
  have t : 3*(D.card-2)+2*(A.card-1) ≤ 2*k+s := by omega
  have z := Nat.mul_le_mul_right H.card t
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3, Nat.mul_assoc 2, Nat.mul_assoc 2] at z
  have diff := Nat.mul_le_mul_left (A.card-1) (by omega : Hᶜ.card ≤ H.card)
  exact fail (margin hn ht defh med part defr defd jr jh (by omega))

end LKS.Third
