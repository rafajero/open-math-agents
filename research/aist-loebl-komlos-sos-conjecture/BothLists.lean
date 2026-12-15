import Both

/-!
# Counting with two lists and all parents
LKS-20, @rafajero with Codex. A host vertex in either list pays the
nonleaf count on the opposite side, plus that side's leaf count if low.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving LKS.Demand
namespace LKS.Interval
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

omit [DecidableRel T.Adj] in
/-- All original leaves can be grouped by parent. The sum taken over a
color of parents is exactly the opposite color's number of removed leaves. -/
theorem split {D A : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    {B : Finset ↥(D : Set (Fin (k+1)))} (memB : ∀ i, i ∈ B ↔ i.val ∈ A)
    (p : Fin (k+1) → (D : Set (Fin (k+1))))
    (hp : ∀ w, w ∉ D → T.Adj w (p w).val) :
    (∑ i ∈ B, (Dᶜ.filter fun w => p w = i).card) = (Aᶜ \ D).card := by
  have h := card_eq_sum_card_fiberwise (f := p) (s := Aᶜ \ D) (t := B)
    (fun w hw => (memB _).mpr ((part _ _ (hp w (mem_sdiff.mp hw).2).symm).mpr
      (mem_compl.mp (mem_sdiff.mp hw).1)))
  rw [h]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext w
  simp only [mem_filter,mem_sdiff,mem_compl]
  refine ⟨?_,fun h => ⟨h.1.2,h.2⟩⟩
  rintro ⟨wd,rfl⟩
  exact ⟨⟨(part _ _ (hp w wd).symm).mp ((memB _).mp hi),wd⟩,rfl⟩

/-- Ordered edges in all rectangles of the host. Low rows and low
columns are both allowed. The extra charge is opposite-color leaves. -/
theorem rectangle (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D R C : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (defr : R = A.filter fun i => 2 ≤ T.degree i)
    (defc : C = Aᶜ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G))
    (X Y : Finset (Fin n)) :
    (∑ x ∈ X, degIn G Y x) ≤
      (C.card-1)*X.card+(R.card-1)*Y.card+
      ((Aᶜ \ D).card*(X ∩ Hᶜ).card+(A \ D).card*(Y ∩ Hᶜ).card) := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  obtain ⟨_,dm,rc,cc,eq⟩ := Far.shape hn ht orig fail part defc defr defd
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
  obtain ⟨p,hp⟩ := parent ht ne leaf
  let t (i : U) := (Dᶜ.filter fun w => p w = i).card
  have l : (∑ i ∈ B,t i) = (Aᶜ \ D).card := split part memB p (fun w h => (hp w h).1)
  have flip (x y) (e : T.Adj x y) : x ∈ Aᶜ ↔ y ∉ Aᶜ := by
    simp only [mem_compl,not_not]
    exact (part _ _ e.symm).symm
  have memC (i : U) : i ∈ Bᶜ ↔ i.val ∈ Aᶜ := by simp only [mem_compl,memB]
  have r : (∑ i ∈ Bᶜ,t i) = (A \ D).card := by
    have h := split flip memC p (fun w h => (hp w h).1)
    rwa [compl_compl] at h
  have miss : ¬ Both.valid (T.induce U) B G X Y Hᶜ t := by
    rintro ⟨f,_,_,W,sz,ok,away⟩
    let S := Dᶜ.filter fun w => f (p w) ∈ Hᶜ
    apply fail
    refine complete p (fun w h => (hp w h).2) f S (fun w h => mem_compl.mp (mem_filter.mp h).1)
      ?_ W ?_ (fun i v h => (ok i v h).2) away
    · intro w wd ws
      have good : f (p w) ∈ H := by
        by_contra h
        exact ws (mem_filter.mpr ⟨mem_compl.mpr wd,mem_compl.mpr h⟩)
      rw [defh] at good
      exact (mem_filter.mp good).2
    intro i
    rw [sz]
    exact filter_fiber Dᶜ p (fun i => f i) Hᶜ i
  have count := Both.bound (T.induce U) tree two B colors G X Y Hᶜ t miss
  rw [l,r,cb,com] at count
  exact count

end LKS.Interval
