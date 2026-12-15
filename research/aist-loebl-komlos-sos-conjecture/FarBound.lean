import FarCut
import FarGrow

/-!
# A bound using all leaf parents, wherever they lie
LKS-15. @rafajero with Codex. See Far.md for mathematical credits and scope.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
namespace LKS.Far
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Obstruction with a finite-size correction. r,q count nonleaves on the
two sides minus one. The low columns alone require the higher price p. -/
theorem room (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v)
    {A C R : Finset (Fin (k+1))} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x)
    (rdef : R = A.filter fun x => 2 ≤ T.degree x) (rn : R.Nonempty)
    {p r q b : ℕ} (pa : A.card ≤ p+1) (rr : R.card ≤ r+1)
    (qc : C.card ≤ q+1) (rp : r ≤ p) (br : b ≤ r) (bh : b ≤ H.card)
    (fail : ¬ Nonempty (T.Copy G)) :
    2*(k*H.card) + 2*((r+q)*b) ≤
      vol G H + 2*((r+q)*H.card + p*Hᶜ.card) + b*(b-1) := by
  have hi (x) (hx : x ∈ H) : k ≤ G.degree x := by rw [defh] at hx; exact (mem_filter.mp hx).2
  have total : k*H.card ≤ vol G H + ∑ x ∈ H, degIn G Hᶜ x := by
    unfold vol
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rw [← degIn_union_of_disjoint G disjoint_compl_right, union_compl, degIn_univ]
        exact hi x hx
  by_contra! less
  have many : 2*((r+q)*H.card + p*Hᶜ.card) + b*(b-1) <
      score G H Hᶜ + 2*((r+q)*b) := by
    unfold score
    omega
  obtain ⟨U,sub,V,dis,big,rows,cols,low⟩ := asymmetric G defh rp br bh many
  exact fail (grow ht part cdef rdef rn dis (card_pos.mp (by omega : 0 < U.card))
    (fun x hx => hi x (sub hx)) (fun x hx => qc.trans (rows x hx))
    (fun y hy => rr.trans (cols y hy)) (fun y hy l => pa.trans (low y hy l)))

/-- The median inequality and a bound on the total internal degree suffice.
The integer z need not be even. This lemma also supports refined density
estimates for particular nonleaf trees. -/
theorem volume_bound (hn : 1 ≤ n) (ht : T.IsTree) {H : Finset (Fin n)}
    (defh : H = univ.filter fun v => k ≤ G.degree v) (med : n ≤ 2*H.card)
    {A C R : Finset (Fin (k+1))} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x)
    (rdef : R = A.filter fun x => 2 ≤ T.degree x)
    (rc : 2 ≤ R.card) (cc : 1 ≤ C.card)
    {z : ℕ} (avg : vol G H ≤ z*H.card)
    (bound : z+2*(R.card+C.card+A.card) ≤ 2*k+6) :
    Nonempty (T.Copy G) := by
  by_contra fail
  have ra : R.card ≤ A.card := by rw [rdef]; exact card_le_card (filter_subset _ _)
  let p := A.card - 1
  let r := R.card - 1
  let q := C.card - 1
  have num : z + 2*(r+q+p) ≤ 2*k := by unfold r q p; omega
  have pos : 1 ≤ r := by unfold r; omega
  have stop := room ht defh part cdef rdef (card_pos.mp (by omega))
    (p := p) (r := r) (q := q) (b := 1) (by unfold p; omega)
    (by unfold r; omega) (by unfold q; omega) (by unfold p r; omega) pos (by omega) fail
  have order := card_add_card_compl H
  rw [Fintype.card_fin] at order
  have diff := Nat.mul_le_mul_left p (by omega : Hᶜ.card ≤ H.card)
  have top := Nat.mul_le_mul_right H.card num
  rw [Nat.add_mul, Nat.mul_assoc 2, Nat.add_mul (r+q), Nat.mul_assoc 2] at top
  simp only [Nat.sub_self, Nat.mul_zero, Nat.mul_one] at stop
  omega

end LKS.Far
