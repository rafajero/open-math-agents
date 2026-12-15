import Almost

/-!
# Boundary conditions and positive demands at tip vertices
LKS-18, @rafajero with Codex. A tip is a leaf of the tree of nonleaves.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving LKS.Demand
namespace LKS.Tight
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- A single system of demands attached to the second color works for
every choice of the allowed lists. In particular we can remove a vertex
from the list without changing the demands. -/
theorem withTips (ht : T.IsTree) {D A : Finset (Fin (k+1))} (ne : D.Nonempty)
    (leaf : ∀ w, w ∉ D → T.degree w ≤ 1)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    {R : Finset ↥(D : Set (Fin (k+1)))} (memR : ∀ i, i ∈ R ↔ i.val ∈ A)
    (core : ∀ i ∈ D, 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ t : ↥(D : Set (Fin (k+1))) → ℕ, (∀ i ∈ R, t i = 0) ∧
      (∑ i, t i) = (A \ D).card ∧
      (∀ s ∈ Rᶜ, ∀ r, (∀ z, (T.induce (D : Set (Fin (k+1)))).Adj s z → z = r) →
        0 < t s) ∧
      ∀ X Y H : Finset (Fin n), X ⊆ H → (∀ x ∈ H, k ≤ G.degree x) →
       ¬ Charged.valid (T.induce (D : Set (Fin (k+1)))) R G X Y Hᶜ t := by
  classical
  let U := (D : Set (Fin (k+1)))
  obtain ⟨p,hp⟩ := parent ht ne leaf
  let S := A \ D
  let t (i : U) := (S.filter fun w => p w = i).card
  refine ⟨t,?_,?_,?_,?_⟩
  · intro i hi
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨mem,rfl⟩ := mem_filter.mp hw
    obtain ⟨wa,wd⟩ := mem_sdiff.mp mem
    exact (part _ _ (hp w wd).1).mp wa ((memR _).mp hi)
  · exact (card_eq_sum_card_fiberwise (f := p) (s := S) (t := univ)
      (fun _ _ => mem_univ _)).symm
  · intro s hs r uniq
    by_contra! bad
    have sub : T.neighborFinset s.val ⊆ {r.val} := by
      intro w hw
      have sw := (T.mem_neighborFinset _ _).mp hw
      by_cases wd : w ∈ D
      · exact mem_singleton.mpr (congrArg Subtype.val (uniq ⟨w,wd⟩ sw))
      have wa := (part _ _ sw.symm).mpr (fun h => mem_compl.mp hs ((memR _).mpr h))
      have e : p w = s := Subtype.ext ((hp w wd).2 _ sw.symm).symm
      exact ((Nat.not_le_of_lt (card_pos.mpr (show (S.filter fun w => p w = s).Nonempty from
        ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨wa,wd⟩,e⟩⟩))) bad).elim
    have bound := card_le_card sub
    rw [card_neighborFinset_eq_degree,card_singleton] at bound
    exact (show ¬ 2 ≤ 1 by decide) ((core _ s.property).trans bound)
  intro X Y H sub high allow
  obtain ⟨f,ok,_,W,size,edge,apart⟩ := allow
  let B := S.filter fun w => f (p w) ∈ Hᶜ
  refine fail (complete p (fun w h => (hp w h).2) f B ?_ ?_ W ?_ ?_ apart)
  · exact fun w hw => (mem_sdiff.mp (mem_filter.mp hw).1).2
  · intro w wd wb
    apply high
    by_cases a : w ∈ A
    · by_contra nl
      exact wb (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,wd⟩,mem_compl.mpr nl⟩)
    have ap : (p w).val ∈ A := (part _ _ (hp w wd).1.symm).mpr a
    exact sub (ok _ ((memR _).mpr ap))
  · intro i
    rw [size i]
    exact filter_fiber S p (fun i => f i) Hᶜ i
  · exact fun i v hv => (edge i v hv).2



/-- Joint equality data, with the exact sum of the local demands. -/
theorem equality (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (atBound : D.card = Aᶜ.card+2)
    {B : Finset ↥(D : Set (Fin (k+1)))} (memB : ∀ i, i ∈ B ↔ i.val ∈ A)
    (fail : ¬ Nonempty (T.Copy G)) :
    5 ≤ D.card ∧ 2 ≤ B.card ∧ 2 ≤ Bᶜ.card ∧
    (T.induce (D : Set (Fin (k+1)))).IsTree ∧
    Hᶜ.card = H.card ∧ (∀ x ∈ H, G.degree x = k) ∧
    (∀ y ∈ H, B.card-1 ≤ degIn G H y) ∧
    ∃ t : ↥(D : Set (Fin (k+1))) → ℕ, (∀ i ∈ B, t i = 0) ∧
      (∀ s ∈ Bᶜ, ∀ r, (∀ z, (T.induce (D : Set (Fin (k+1)))).Adj s z → z = r) →
        0 < t s) ∧
      (¬ Charged.valid (T.induce (D : Set (Fin (k+1)))) B G H univ Hᶜ t) ∧
      (∑ x ∈ H, G.degree x) =
        (Bᶜ.card-1)*H.card + (B.card-1)*n + (∑ i,t i)*Hᶜ.card := by
  classical
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  obtain ⟨_,dm,rc,cc,eq⟩ := Far.shape hn ht orig fail part (C := C) rfl (R := R) rfl defd
  have ne := card_pos.mp (show 0 < D.card by omega)
  have leaf (w) (hw : w ∉ D) : T.degree w ≤ 1 := by
    rw [defd] at hw
    simp only [mem_filter,mem_univ,true_and] at hw
    omega

  have core (i) (hi : i ∈ D) : 2 ≤ T.degree i := by
    rw [defd] at hi
    exact (mem_filter.mp hi).2
  obtain ⟨br,tot,aa⟩ := sizes memB
  have cb : B.card = R.card := by rw [br]; simp [R,defd]
  have order := card_add_card_compl A
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at order host
  have high (x) (h : x ∈ H) : k ≤ G.degree x := by rw [defh] at h; exact (mem_filter.mp h).2
  have cap := obstruction hn ht defh med part defd (R := R) rfl fail
  rw [← cb] at cap
  obtain ⟨bal,reg,large,_⟩ := rigid high (by omega) (by omega) (by omega) cap
  obtain ⟨t,zero,sz,pos,miss⟩ := withTips ht ne leaf part memB core fail
  refine ⟨dm,by omega,by omega,Core.prune ht ne leaf,bal,reg,large,t,zero,pos,
    miss H univ H (Subset.refl _) high,?_⟩
  have e : Bᶜ.card-1 + ((B.card-1)+(B.card-1)) + (∑ i,t i) = k := by omega
  rw [sum_const_nat reg, Nat.mul_comm H.card k, ← congrArg (fun j => (B.card-1)*j) host, bal,
      Nat.mul_add,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,e]

/-- At the boundary the lower bound from a deleted tip cannot hold
at every head when A is the smaller color. -/
theorem tooMany {H : Finset (Fin n)} (hn : 1 ≤ n)
    (bal : Hᶜ.card = H.card) (reg : ∀ x ∈ H, G.degree x = k)
    {b : ℕ} (sm : k < 2*b) (all : ∀ y, b ≤ degIn G H y) : False := by
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have tot : (∑ y, degIn G H y) = ∑ x ∈ H, G.degree x := by
    rw [sum_degIn_comm]
    exact sum_congr rfl (fun _ _ => degIn_univ _ _)
  have h := sum_le_sum (s := univ) (f := fun _ => b) (g := degIn G H) (fun y _ => all y)
  rw [tot,sum_const_nat reg,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    congrArg (fun j => j*b) (show n = H.card*2 by omega),Nat.mul_assoc] at h
  exact (Nat.mul_lt_mul_of_pos_left sm (show 0 < H.card by omega)).not_ge h


/-- A leaf in a nontrivial pruned tree, with the quantifiers on the
original vertex type. -/
theorem tipExists (ht : T.IsTree) {D : Finset (Fin (k+1))}
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (big : 2 ≤ D.card) :
    ∃ r ∈ D, ∃ s ∈ D, T.Adj r s ∧ ∀ z ∈ D, T.Adj r z → z=s := by
  classical
  let U := (D : Set (Fin (k+1)))
  have su : Fintype.card U = D.card := by simp [U]
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have leaf (w) (hw : w ∉ D) : T.degree w ≤ 1 := by
    rw [defd] at hw
    simp only [mem_filter,mem_univ,true_and] at hw
    omega
  have tree : (T.induce U).IsTree := Core.prune ht (card_pos.mp (by omega)) leaf
  obtain ⟨r,hr⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨s,rs,tip⟩ := degree_eq_one_iff_existsUnique_adj.mp hr
  exact ⟨r.val,r.property,s.val,s.property,rs,fun z hz e =>
    congrArg Subtype.val (tip ⟨z,hz⟩ e)⟩

end LKS.Tight
