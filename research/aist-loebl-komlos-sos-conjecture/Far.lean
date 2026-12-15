import FarBound
import FarShape

/-!
# Loebl–Komlós–Sós for trees with a small nonleaf subtree
LKS-15 by @rafajero with Codex. The only restriction beyond the original
median hypothesis is on the tree. The two-stage extension works for
arbitrarily separated leaf parents. See Far.md for the mathematical proof.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Far

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- A missing tree forces large average internal degree on the high set,
in terms of either side of the tree and the number of nonleaves. -/
theorem lower (hn : 1 ≤ n) (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v) (med : n ≤ 2*H.card)
    (fail : ¬ Nonempty (T.Copy G)) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i) :
    2*(Aᶜ.card*H.card) + 4*H.card <
      vol G H + 2*(D.card*H.card) := by
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  obtain ⟨_,_,rc,cc,eq⟩ := shape hn ht orig fail part (C := C) (R := R) rfl rfl defd
  have ra : R.card ≤ A.card := card_le_card (filter_subset _ _)
  have order := card_add_card_compl A
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at order host
  have delta := Nat.mul_le_mul_left (A.card-1) (by omega : Hᶜ.card ≤ H.card)
  have stop := room ht defh part (C := C) (R := R) rfl rfl (card_pos.mp (by omega))
    (p := A.card-1) (r := R.card-1) (q := C.card-1) (b := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) fail
  have e : (R.card-1+(C.card-1)) + (A.card-1) + Aᶜ.card + 2 = D.card + k := by omega
  have z := congrArg (fun u => u * H.card) e
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul D.card] at z
  simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero] at stop
  omega

/-- It suffices for the larger side to contain at least 2m−6 vertices,
where m is the number of nonleaves. -/
theorem larger_side (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (sm : A.card ≤ Aᶜ.card)
    (enough : 2*D.card ≤ Aᶜ.card+6) : Nonempty (T.Copy G) := by
  let H := univ.filter fun v => k ≤ G.degree v
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  let d := max 2 (D.card-4)
  by_contra fail
  obtain ⟨big,_,rc,cc,eq⟩ := shape hn ht med fail part (C := C) (R := R) rfl rfl defd
  have ra : R.card ≤ A.card := card_le_card (filter_subset _ _)
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have upper := (Moving.obstruction hn ht (H := H) rfl med part (C := C) rfl
    (card_pos.mp (by omega)) defd (p := A.card) (q := C.card) (d := d) (b := 0)
    (by omega) (by omega) (by unfold d; omega) (by unfold d; omega)
    (Nat.zero_le _) (Nat.zero_le _) fail).1
  exact fail (volume_bound hn ht (H := H) rfl med part (C := C) (R := R) rfl rfl rc
    (by omega) upper (by unfold d; omega))

/-- Every k-edge tree with m nonleaves satisfying 4m ≤ k+14 embeds.
No condition on the host beyond the original median hypothesis. -/
theorem few_nonleaves (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (few : 4*(univ.filter fun x => 2 ≤ T.degree x).card ≤ k+14) :
    Nonempty (T.Copy G) := by
  obtain ⟨A,sm,part⟩ := small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  exact larger_side hn ht med part rfl sm (by omega)

end LKS.Far
