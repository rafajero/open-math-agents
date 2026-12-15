import Price

/-!
# The total number of leaves suffices
LKS-17, @rafajero with Codex. The strict threshold is λ ≥ a−1.
Here m denotes the order of the tree of nonleaves and a+b=k+1.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
namespace LKS.Demand
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- The purely numerical step allows extra deficits in any columns. -/
theorem obstruction (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D R : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (defr : R = A.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ H, G.degree x) + ∑ y,
      ((if y ∈ H then R.card-1 else A.card-1) - degIn G H y) ≤
      (D.card-2)*H.card + (A.card-1)*Hᶜ.card := by
  classical
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  obtain ⟨_,dm,rc,cc,eq⟩ := Far.shape hn ht orig fail part (C := C) rfl defr defd
  have ne := card_pos.mp (show 0 < D.card by omega)
  have leaf (w) (hw : w ∉ D) : T.degree w ≤ 1 := by
    rw [defd] at hw
    simp only [mem_filter,mem_univ,true_and] at hw
    omega
  let U := (D : Set (Fin (k+1)))
  let B : Finset U := univ.filter fun i => i.val ∈ A
  have memB (i : U) : i ∈ B ↔ i.val ∈ A := by simp [B]
  have colors (x y : U) (e : (T.induce U).Adj x y) : x ∈ B ↔ y ∉ B := by
    rw [memB,memB];exact part _ _ e
  obtain ⟨br,tot,aa⟩ := sizes memB
  have cb : B.card = R.card := by rw [br]; simp [defr,defd]
  have com : Bᶜ.card = C.card := by omega
  have tree := Core.prune ht ne leaf
  have two : 2 ≤ Fintype.card U := by
    have e : Fintype.card U = D.card := by simp [U]
    omega
  obtain ⟨t,zero,sz,miss⟩ := requirements ht ne leaf part memB fail
  refine cost (u := R.card) (c := C.card) (t := ∑ i, t i)
    (by omega) (by omega) eq (by omega) ?_
  intro Y
  have high (x) (h : x ∈ H) : k ≤ G.degree x := by rw [defh] at h; exact (mem_filter.mp h).2
  have q := Charged.bound (T.induce U) tree two B colors G H Y Hᶜ t zero
    (miss H Y H (by exact Subset.rfl) high)
  rw [cb,com] at q
  exact q

/-- Any color class with at least m−1 vertices suffices. -/
theorem side (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (enough : D.card ≤ Aᶜ.card+1) : Nonempty (T.Copy G) := by
  let H := univ.filter fun v => k ≤ G.degree v
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  by_contra fail
  obtain ⟨_,dm,rc,_,_⟩ := Far.shape hn ht med fail part (C := C) (R := R) rfl rfl defd
  have ra : R.card ≤ A.card := card_le_card (filter_subset _ _)
  have order := card_add_card_compl A
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at order host
  have med' : n ≤ 2*H.card := med
  have cap := obstruction hn ht (H := H) rfl med part defd (R := R) rfl fail
  have bottom : k*H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      _ = ∑ _ ∈ H, k := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun _ h => (mem_filter.mp h).2
  have diff := Nat.mul_le_mul_left (A.card-1) (show Hᶜ.card ≤ H.card by omega)
  have upper := Nat.mul_lt_mul_of_pos_right (show D.card-2+(A.card-1) < k by omega)
    (show 0 < H.card by omega)
  rw [Nat.add_mul] at upper
  omega

/-- Uniform nonleaf bound. This includes all diameters, host orders and
both parities. -/
theorem half (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (few : 2*(univ.filter fun x => 2 ≤ T.degree x).card ≤ k+4) :
    Nonempty (T.Copy G) := by
  obtain ⟨A,sm,part⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  exact side hn ht med part rfl (by omega)

/-- A condition on the total number of leaves. -/
theorem leaves (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (many : A.card ≤ (univ.filter fun i => T.degree i = 1).card+1) :
    Nonempty (T.Copy G) := by
  let L := univ.filter fun i => T.degree i = 1
  let D := univ.filter fun i => 2 ≤ T.degree i
  have dis : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro i hi hd
    have a : T.degree i = 1 := (mem_filter.mp hi).2
    have b : 2 ≤ T.degree i := (mem_filter.mp hd).2
    omega
  have order := card_add_card_compl A
  have tot := card_le_univ (L ∪ D)
  rw [card_union_of_disjoint dis] at tot
  change A.card ≤ L.card+1 at many
  exact side hn ht med part (D := D) rfl (by omega)

end LKS.Demand
