import CutTree
import Pruned
/-!
# Irregular cuts after removing terminal pairs
LKS-21. This proves Theorem 2 in Spider.md, including the version with
a selected cut. In the latter version the total degree into H and Y₀
can be used directly even when the high degrees exceed k.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.PairCut
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {A Q : Finset (Fin (k+1))} {H X₀ Y₀ : Finset (Fin n)}

/-- Arbitrary selected row set, with only the retained neighbors counted.
The original host need not be minimal, and its high degrees can vary. -/
theorem irregular (ht : T.IsTree) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (selected : ∀ j ∈ Q, j ∉ A ∧ T.degree j = 2 ∧ ∃ l, T.Adj j l ∧ T.degree l ≤ 1)
    (common : ∃ r ∈ A, ∀ j ∉ A, 3 ≤ T.degree j → T.Adj r j)
    (high : ∀ x ∈ H, k ≤ G.degree x)
    (sub : X₀ ⊆ H) (dis : Disjoint H Y₀) (ne : X₀.Nonempty)
    (bal : Y₀.card ≤ X₀.card)
    (deg : ∀ x ∈ X₀, A.card ≤ degIn G Y₀ x + Q.card)
    (room : ∀ x ∈ X₀, 2*A.card ≤ degIn G H x + degIn G Y₀ x + 2) :
    Nonempty (T.Copy G) := by
  obtain ⟨K,S,r,rk,rs,size,color,two,near,done,outer⟩ := CutTree.prune part selected common
  have reach := Pruned.reach ht rk (fun j out d => (outer j out d).2)
  have cap : (K \ S).card + (Q \ K).card ≤ A.card :=
    by
    have := card_le_card (sdiff_subset : Q \ K ⊆ Q)
    omega
  apply Restore.complete ht rk rs reach color two near done cap _ high sub dis ne bal _ room
  · intro j out dj
    obtain ⟨jq,d,i,ik,ij,_⟩ := outer j out dj
    exact ⟨jq,d,i,ik,ij⟩
  intro x hx
  have := deg x hx
  omega

/-- Original median with the additional local cut on low neighbors.
No restriction on n. The selected columns can be any subset of the
degree-two columns adjacent to a leaf. -/
theorem median (hn : 1 ≤ n) (ht : T.IsTree) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (selected : ∀ j ∈ Q, j ∉ A ∧ T.degree j = 2 ∧ ∃ l, T.Adj j l ∧ T.degree l ≤ 1)
    (common : ∃ r ∈ A, ∀ j ∉ A, 3 ≤ T.degree j → T.Adj r j)
    (small : A.card ≤ Aᶜ.card+1)
    (defh : H = univ.filter fun i => k ≤ G.degree i) (med : n ≤ 2*H.card)
    (deg : ∀ x ∈ H, A.card ≤ degIn G Hᶜ x + Q.card) :
    Nonempty (T.Copy G) := by
  have host := card_add_card_compl H
  have tree := card_add_card_compl A
  rw [Fintype.card_fin] at host tree
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := by
    rw [defh] at hx
    exact (mem_filter.mp hx).2
  apply irregular ht part selected common high (Subset.refl H) disjoint_compl_right
    (card_pos.mp (by omega)) (by omega) deg
  intro x hx
  rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
  have := high x hx
  omega

end LKS.PairCut
