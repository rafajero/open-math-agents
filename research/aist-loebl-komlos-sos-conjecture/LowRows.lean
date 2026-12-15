import PairCut
/-!
# A threshold in terms of nonleaves in the first class
LKS-21. If the other class has maximum degree two, one low neighbor
per first-class nonleaf suffices. In particular, when m = b + 3 and
a = b, four suffice independently of k.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.LowRows
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {A Q : Finset (Fin (k+1))} {H X₀ Y₀ : Finset (Fin n)}

/-- Distinct leaves of A have distinct degree-two parents as long as
there is a nontrivial nonleaf core. -/
theorem parents (ht : T.IsTree) {D : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (large : 2 ≤ D.card)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) :
    ∃ Q : Finset (Fin (k+1)), Q.card = (A \ D).card ∧
      ∀ j ∈ Q, j ∉ A ∧ T.degree j = 2 ∧ ∃ l, T.Adj j l ∧ T.degree l ≤ 1 := by
  classical
  have ne : D.Nonempty := card_pos.mp (by omega)
  have leaf (w) (hw : w ∉ D) : T.degree w ≤ 1 := by
    rw [defd] at hw
    simp at hw
    omega
  obtain ⟨p,good⟩ := Demand.parent ht ne leaf
  let f (x : Fin (k+1)) := (p x).val
  have edge (x) (hx : x ∈ A \ D) : T.Adj x (f x) := (good _ (mem_sdiff.mp hx).2).1
  have col (x) (hx : x ∈ A \ D) : f x ∉ A := (part _ _ (edge x hx)).mp (mem_sdiff.mp hx).1
  have dg (x) (hx : x ∈ A \ D) : T.degree (f x) = 2 := by
    have hd : f x ∈ D := (p x).property
    rw [defd] at hd
    exact le_antisymm (two _ (col _ hx)) (mem_filter.mp hd).2
  have tree := Core.prune ht ne leaf
  have inst : Nontrivial ↥(D : Set (Fin (k+1))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      change 1 < Fintype.card ↥D
      rw [Fintype.card_coe]
      omega)
  have inj : Set.InjOn f (A \ D : Finset _) := by
    intro x hx y hy hxy
    obtain ⟨w,hw⟩ := tree.connected.preconnected.exists_adj_of_nontrivial (p x)
    have adj : T.Adj (f x) w.val := hw
    have hit : w.val ∈ T.neighborFinset (f x) := (T.mem_neighborFinset _ _).mpr adj
    have one : ((T.neighborFinset (f x)).erase w.val).card ≤ 1 := by
      have := card_erase_add_one hit
      rw [card_neighborFinset_eq_degree,dg x hx] at this
      omega
    apply card_le_one.mp one
    · exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e.symm ▸ w.property),
        (T.mem_neighborFinset _ _).mpr (edge x hx).symm⟩
    · exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ w.property),
        (T.mem_neighborFinset _ _).mpr (by rw [hxy];exact (edge y hy).symm)⟩
  refine ⟨_,card_image_of_injOn inj,?_⟩
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact ⟨col _ hx,dg _ hx,x,(edge _ hx).symm,leaf _ (mem_sdiff.mp hx).2⟩

/-- Count the nonleaves of the second class with the degree sum. -/
theorem columns (ht : T.IsTree) (hk : 1 ≤ k) {C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2)
    (defc : C = Aᶜ.filter fun i => 2 ≤ T.degree i) :
    C.card + 1 = A.card := by
  classical
  have bi : T.IsBipartiteWith ↑(Aᶜ : Finset _) ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y h
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y h).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x h.symm).mpr hx⟩
  have total : (∑ y ∈ Aᶜ, T.degree y) = Aᶜ.card + C.card := by
    have inst : Nontrivial (Fin (k+1)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    have eq : (∑ i ∈ Aᶜ, if 2 ≤ T.degree i then (1 : ℕ) else 0) = C.card := by
      rw [← sum_filter,defc];simp
    rw [← eq,
      show Aᶜ.card = ∑ _ ∈ Aᶜ, (1 : ℕ) by simp,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y hy
    have le := two y (mem_compl.mp hy)
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    have lo : 0 < T.degree y := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
    split <;> omega
  rw [isBipartiteWith_sum_degrees_eq_card_edges bi] at total
  have edges := ht.card_edgeFinset
  rw [Fintype.card_fin] at edges
  have ord := card_add_card_compl A
  rw [Fintype.card_fin] at ord
  omega


/-- One required low neighbor per nonleaf in the first class. -/
theorem rowBound (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (small : A.card ≤ Aᶜ.card+1)
    (defh : H = univ.filter fun i => k ≤ G.degree i) (med : n ≤ 2*H.card)
    (deg : ∀ x ∈ H, (A.filter fun i => 2 ≤ T.degree i).card ≤ degIn G Hᶜ x) :
    Nonempty (T.Copy G) := by
  by_contra fail
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  let R := A.filter fun i => 2 ≤ T.degree i
  let D := univ.filter fun i => 2 ≤ T.degree i
  obtain ⟨_,large,many,_,_⟩ :=
    Far.shape hn ht (by rw [← defh];exact med) fail part (C := C) rfl (R := R) rfl (D := D) rfl
  obtain ⟨Q,count,sel⟩ := parents ht (D := D) rfl (by omega) part two
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
  have pivot : ∃ r ∈ A, ∀ j ∉ A, 3 ≤ T.degree j → T.Adj r j :=
    ⟨r,(mem_filter.mp hr).1,fun j h d => False.elim ((two j h).not_gt d)⟩
  apply fail
  apply PairCut.median hn ht part sel pivot small defh med
  have eq : A ∩ D = R := by ext; simp [R,D]
  have split := card_sdiff_add_card_inter A D
  rw [eq] at split
  intro x hx
  have dd : R.card ≤ degIn G Hᶜ x := deg x hx
  omega

/-- At any distance s past the previous leaf threshold, it suffices that
each high vertex has b-a+3+s low neighbors (if a≤b) in this tree class. -/
theorem width (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (small : A.card ≤ Aᶜ.card+1)
    (defh : H = univ.filter fun i => k ≤ G.degree i) (med : n ≤ 2*H.card)
    {s : ℕ} (layer : (univ.filter fun i => 2 ≤ T.degree i).card ≤ Aᶜ.card+2+s)
    (deg : ∀ x ∈ H, Aᶜ.card+3+s ≤ A.card + degIn G Hᶜ x) :
    Nonempty (T.Copy G) := by
  by_contra fail
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  let R := A.filter fun i => 2 ≤ T.degree i
  let D := univ.filter fun i => 2 ≤ T.degree i
  change D.card ≤ Aᶜ.card+2+s at layer
  obtain ⟨hk,_,_,_,sum⟩ :=
    Far.shape hn ht (by rw [← defh];exact med) fail part (C := C) rfl (R := R) rfl (D := D) rfl
  have eq := columns ht (by omega) part two (C := C) rfl
  apply fail
  apply rowBound hn ht part two small defh med
  intro x hx
  change R.card ≤ degIn G Hᶜ x
  have := deg x hx
  omega

/-- The first open layer, equal classes. -/
theorem four (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : A.card = Aᶜ.card)
    (defh : H = univ.filter fun i => k ≤ G.degree i) (med : n ≤ 2*H.card)
    (layer : (univ.filter fun i => 2 ≤ T.degree i).card ≤ Aᶜ.card+3)
    (deg : ∀ x ∈ H, 4 ≤ degIn G Hᶜ x) :
    Nonempty (T.Copy G) := by
  apply width hn ht part two (by omega) defh med (s := 1) layer
  intro x hx
  have := deg x hx
  omega

end LKS.LowRows
