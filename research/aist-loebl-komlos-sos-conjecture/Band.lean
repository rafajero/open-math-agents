import BothLists

/-!
# The interval of low degrees
LKS-20, @rafajero with Codex. Quantify simultaneous deficits and
excesses on both sides, without assuming that the low set is independent.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving LKS.Demand
namespace LKS.Interval
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Adding any selection of low rows to all high rows lets us retain
the full deficit in the new columns. -/
theorem rows (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D R C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (defr : R = A.filter fun i => 2 ≤ T.degree i)
    (defc : C = Aᶜ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G))
    {Z : Finset (Fin n)} (sub : Z ⊆ Hᶜ) :
    (∑ x ∈ H, G.degree x) + (∑ x ∈ Z, G.degree x) +
      ∑ y, ((if y ∈ H then R.card-1 else A.card-1) - degIn G (H ∪ Z) y) ≤
    (D.card-2)*H.card+(A.card-1)*Hᶜ.card+(Aᶜ.card-1)*Z.card := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  obtain ⟨_,dm,rc,cc,eq⟩ := Far.shape hn ht orig fail part defc defr defd
  have ar : (A \ D).card + R.card = A.card := by
    have same : A ∩ D = R := by ext i; simp [defd,defr]
    rw [← same]; exact card_sdiff_add_card_inter _ _
  have bc : (Aᶜ \ D).card + C.card = Aᶜ.card := by
    have same : Aᶜ ∩ D = C := by ext i; simp [defd,defc]
    rw [← same]; exact card_sdiff_add_card_inter _ _
  let w (y : Fin n) := if y ∈ H then R.card-1 else A.card-1
  have dis : Disjoint H Z := disjoint_compl_right.mono_right sub
  have zi : (H ∪ Z) ∩ Hᶜ = Z := by
    ext i
    simp only [mem_inter,mem_union,mem_compl]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,mem_compl.mp (sub h)⟩⟩
  have price (Y : Finset (Fin n)) :
      ∑ y ∈ Y, w y = (R.card-1)*Y.card+(A \ D).card*(Y ∩ Hᶜ).card := by
    have same (y) : w y = (R.card-1)+(if y ∈ Hᶜ then (A \ D).card else 0) := by
      by_cases h : y ∈ H
      · simp [w,h]
      simp [w,h]; omega
    have eq : Y.filter (fun y => y ∈ Hᶜ) = Y ∩ Hᶜ := by ext; simp
    simp_rw [same]
    rw [sum_add_distrib,← sum_filter,eq]
    simp [Nat.mul_comm]
  have cap (Y : Finset (Fin n)) : (∑ x ∈ H ∪ Z, degIn G Y x) ≤
      (C.card-1)*H.card + (Aᶜ.card-1)*Z.card + ∑ y ∈ Y, w y := by
    have h := rectangle hn ht defh med part defd defr defc fail (H ∪ Z) Y
    rw [zi,card_union_of_disjoint dis,Nat.mul_add] at h
    rw [price, show Aᶜ.card-1 = (C.card-1) + (Aᶜ \ D).card by omega, Nat.add_mul]
    omega
  have main := deficit (G := G) w cap
  have all : ∑ y, w y = (R.card-1)*H.card + (A.card-1)*Hᶜ.card := by
    rw [← sum_add_sum_compl H]
    have l : (∑ y ∈ H, w y) = ∑ _ ∈ H, (R.card-1) :=
      sum_congr rfl (fun y h => if_pos h)
    have r : (∑ y ∈ Hᶜ, w y) = ∑ _ ∈ Hᶜ, (A.card-1) :=
      sum_congr rfl (fun y h => if_neg (mem_compl.mp h))
    rw [l,r]; simp [Nat.mul_comm]
  rw [sum_union dis, all] at main
  rw [show D.card-2 = (R.card-1)+(C.card-1) by omega,Nat.add_mul]
  unfold w at main
  omega


/-- Use extra rows Z and retain the deficits in the low columns.
An edge between two low vertices is not required for this inequality. -/
theorem extra (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G))
    {Z : Finset (Fin n)} (sub : Z ⊆ Hᶜ) :
    (∑ x ∈ H, G.degree x) + (∑ y ∈ Hᶜ, (A.card-1 - degIn G H y)) +
      (∑ z ∈ Z, degIn G H z) ≤
    (D.card-2)*H.card + (A.card-1)*Hᶜ.card + (Aᶜ.card-1)*Z.card := by
  classical
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  have h := rows hn ht defh med part defd (R := R) rfl (C := C) rfl fail sub
  let w (y : Fin n) := (if y ∈ H then R.card-1 else A.card-1) - degIn G (H ∪ Z) y
  have dis : Disjoint H Z := disjoint_compl_right.mono_right sub
  have a : (∑ y ∈ Hᶜ, (A.card-1 - degIn G H y)) ≤ (∑ y, w y) + ∑ z ∈ Z, degIn G Hᶜ z := by
    rw [sum_degIn_comm G Z Hᶜ]
    have partialSum : (∑ y ∈ Hᶜ, w y) ≤ ∑ y, w y :=
      sum_le_sum_of_subset (subset_univ _)
    refine le_trans ?_ (Nat.add_le_add_right partialSum _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    unfold w
    rw [if_neg (mem_compl.mp hy),degIn_union_of_disjoint G dis]
    omega
  have splitD : (∑ z ∈ Z, G.degree z) =
      (∑ z ∈ Z, degIn G H z) + (∑ z ∈ Z, degIn G Hᶜ z) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [← degIn_union_of_disjoint G disjoint_compl_right, union_compl,degIn_univ]
  rw [splitD] at h
  unfold w at a
  omega


/-- Both tails, with no assumption on edges within the low side. -/
theorem outside (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ H, G.degree x) +
      ∑ y ∈ Hᶜ, ((A.card-1 - degIn G H y) + (degIn G H y - (Aᶜ.card-1))) ≤
    (D.card-2)*H.card + (A.card-1)*Hᶜ.card := by
  classical
  let Z := Hᶜ.filter fun z => Aᶜ.card-1 ≤ degIn G H z
  have bound := extra hn ht defh med part defd fail (Z := Z) (filter_subset _ _)
  have gain : (∑ y ∈ Hᶜ, (degIn G H y - (Aᶜ.card-1))) +
      (Aᶜ.card-1)*Z.card = ∑ z ∈ Z, degIn G H z := by
    have trim : (∑ y ∈ Hᶜ, (degIn G H y - (Aᶜ.card-1))) =
        ∑ z ∈ Z, (degIn G H z - (Aᶜ.card-1)) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro y hy h
      have : ¬ Aᶜ.card-1 ≤ degIn G H y := fun l => h (mem_filter.mpr ⟨hy,l⟩)
      omega
    rw [trim,show (Aᶜ.card-1)*Z.card = ∑ _ ∈ Z, (Aᶜ.card-1) by simp [Nat.mul_comm],
      ← sum_add_distrib]
    exact sum_congr rfl fun _ h => Nat.sub_add_cancel (mem_filter.mp h).2
  rw [sum_add_distrib]
  omega

/-- Uniform bound for arbitrary distance s beyond the earlier threshold. -/
theorem budget (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G))
    (ha : 1 ≤ A.card) {s : ℕ} (width : D.card ≤ Aᶜ.card+2+s) :
    (∑ x ∈ H, (G.degree x-k)) + (A.card-1)*(H.card-Hᶜ.card) +
      ∑ y ∈ Hᶜ, ((A.card-1 - degIn G H y) + (degIn G H y - (Aᶜ.card-1))) ≤
    s*H.card := by
  classical
  have order := card_add_card_compl A
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at order host
  have pp := Nat.mul_le_mul_right H.card (show D.card-2+(A.card-1) ≤ k+s by omega)
  rw [Nat.add_mul,Nat.add_mul] at pp
  have pay : (A.card-1)*(H.card-Hᶜ.card)+(A.card-1)*Hᶜ.card=(A.card-1)*H.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have excess : (∑ x ∈ H, (G.degree x-k))+k*H.card=∑ x ∈ H,G.degree x := by
    rw [show k*H.card=∑ _ ∈ H,k by simp [Nat.mul_comm],←sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (by rw [defh] at hx;exact (mem_filter.mp hx).2)
  have h := outside hn ht defh med part defd fail
  omega

/-- The next layer. -/
theorem nextLayer (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (ha : 1 ≤ A.card) (width : D.card ≤ Aᶜ.card+3)
    (cost : H.card <
      (∑ x ∈ H, (G.degree x-k)) + (A.card-1)*(H.card-Hᶜ.card) +
        ∑ y ∈ Hᶜ, ((A.card-1 - degIn G H y) + (degIn G H y - (Aᶜ.card-1)))) :
    Nonempty (T.Copy G) := by
  by_contra fail
  have h := budget hn ht defh med part defd fail ha (s := 1) width
  rw [one_mul] at h
  exact (not_lt_of_ge h) cost

end LKS.Interval
