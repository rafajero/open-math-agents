import CoreTree
import Erdos548

/-!
# Loebl–Komlós–Sós via the tree of nonleaves
LKS-16. @rafajero with Codex. The external input is the proved
Erdos548.tree_free_edge_bound. See ES-NOTICE.md and ES-LICENSE.
No minimum degree in the induced graph on high vertices is assumed.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Third
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- An upper bound in every set of high vertices, not just the whole
high set. D may result from deleting any collection of leaves. -/
theorem upper (ht : T.IsTree) {D : Finset (Fin (k+1))} (two : 2 ≤ D.card)
    (leaf : ∀ w, w ∉ D → T.degree w ≤ 1) {H : Finset (Fin n)}
    (high : ∀ x ∈ H, k ≤ G.degree x) (fail : ¬ Nonempty (T.Copy G)) :
    vol G H ≤ (D.card-2)*H.card := by
  classical
  by_cases nil : H = ∅
  · simp [vol,nil]
  have ne := card_pos.mp (show 0 < D.card by omega)
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr nil)
  have tree := LKS.Core.prune ht ne leaf
  have miss : ¬ (T.induce (D : Set (Fin (k+1)))).IsContained
      (G.induce (H : Set (Fin n))) :=
    fun e => fail (LKS.Core.lift_copy ht ne leaf high e)
  have cd : Fintype.card (D : Set (Fin (k+1))) = D.card := by simp
  have ch : Fintype.card (H : Set (Fin n)) = H.card := by simp
  have h := Erdos548.tree_free_edge_bound _ tree (by omega) _ (by omega) miss
  rw [LKS.Core.volume, ← cd, ← ch]
  exact h

/-- If one side of the tree has size b and there are m nonleaves,
3m ≤ 2b+6 suffices. -/
theorem side (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (enough : 3*D.card ≤ 2*Aᶜ.card+6) : Nonempty (T.Copy G) := by
  let H := univ.filter fun v => k ≤ G.degree v
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  by_contra fail
  obtain ⟨_,dm,rc,cc,eq⟩ := Far.shape hn ht med fail part (C := C) (R := R) rfl rfl defd
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have bound := upper ht (D := D) (by omega)
    (fun i hi => by rw [defd] at hi; simp only [mem_filter,mem_univ,true_and] at hi; omega)
    (H := H) (fun _ h => (mem_filter.mp h).2) fail
  exact fail (Far.volume_bound hn ht (H := H) rfl med part (C := C) (R := R) rfl rfl rc
    (by omega) bound (by omega))

/-- A condition on the number of nonleaves alone. The rounding works
for either parity, giving 3m ≤ k+7 if k is odd and 3m ≤ k+8 if k is even. -/
theorem few (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (few : 3*(univ.filter fun x => 2 ≤ T.degree x).card ≤ 2*((k+2)/2)+6) :
    Nonempty (T.Copy G) := by
  obtain ⟨A,sm,part⟩ := small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  exact side hn ht med part rfl (by omega)

/-- A sufficient condition involving only one color class. The degree
count follows Moving.small_class, now combined with the sharper bound. -/
theorem quarter (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree)
    (A : Finset (Fin (k+1)))
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (shape : 4*A.card ≤ k+5) : Nonempty (T.Copy G) := by
  classical
  by_cases tiny : n ≤ k+5
  · exact Finish.up_to_five n k hn tiny G med T ht
  by_contra fail
  by_cases zero : k = 0
  · subst k
    exact fail (lks_of_min_deg hn G (fun _ => Nat.zero_le _) T ht)
  have large := (Bridge.necessary hn (by omega : 1 ≤ k) G med T ht fail).1
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  have hs' : Fintype.card (Fin n) = Fintype.card (Fin (k+1))+(n-(k+1)) := by
    simp only [Fintype.card_fin]; omega
  have md : Fintype.card (Fin n) ≤ 2*(univ.filter fun x =>
      Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
    simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med
  obtain ⟨_,sum,_⟩ := Five.setup ht part (by omega) (by omega) hs' md
  let C := Aᶜ.filter fun x => 2 ≤ T.degree x
  let D := univ.filter fun x => 2 ≤ T.degree x
  have an := card_pos.mp (show 0 < A.card by omega)
  have count : C.card ≤ ∑ x ∈ Aᶜ, (T.degree x-1) := by
    calc
      _ = ∑ _ ∈ C, 1 := by simp
      _ ≤ ∑ x ∈ C, (T.degree x-1) := by
        apply sum_le_sum
        intro x hx
        have : 2 ≤ T.degree x := (mem_filter.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have cover : D ⊆ A ∪ C := by
    intro z hz
    by_cases a : z ∈ A
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr a, (mem_filter.mp hz).2⟩)
  have up := (card_le_card cover).trans (card_union_le _ _)
  apply fail
  exact side hn ht med part (D := D) rfl (by omega)

end LKS.Third
