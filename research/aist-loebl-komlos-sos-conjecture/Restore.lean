import Harvest
import Branches
/-!
# From a cut to a copy of the whole tree
LKS-21. The core K has row positions K \ S and column positions K ∩ S.
The remaining nonleaves are terminal positions. See Spider.md §1.
-/
open SimpleGraph Finset LKS_H2 LKS.MatchCut
namespace LKS.Restore
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {r : Fin (k+1)} {K S D : Finset (Fin (k+1))}
variable {H X₀ Y₀ : Finset (Fin n)} {a : ℕ}

/-- Neither a return-degree condition nor an input matching is required. -/
theorem complete (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    (settled : ∀ i ∈ K, i ∈ S → T.neighborFinset i ⊆ K)
    (cap : (K \ S).card + (D \ K).card ≤ a)
    (remaining : ∀ j ∉ K, 2 ≤ T.degree j → j ∈ D ∧ T.degree j = 2 ∧ ∃ i ∈ K, T.Adj i j)
    (high : ∀ x ∈ H, k ≤ G.degree x)
    (sub : X₀ ⊆ H) (dis : Disjoint H Y₀) (ne : X₀.Nonempty)
    (bal : Y₀.card ≤ X₀.card)
    (deg : ∀ x ∈ X₀, (K \ S).card ≤ degIn G Y₀ x)
    (room : ∀ x ∈ X₀, 2*a ≤ degIn G H x + degIn G Y₀ x + 2) :
    Nonempty (T.Copy G) := by
  have pos : 1 ≤ (K \ S).card := card_pos.mpr ⟨r,mem_sdiff.mpr ⟨rk,rs⟩⟩
  obtain ⟨X,xh,Y,m,dy,own,large,rank,keep⟩ :=
    Harvest.select sub dis ne bal pos deg room
  obtain ⟨p,f,par,closed,placed⟩ :=
    Branches.embed ht rk rs reach part two common (dy.mono_left xh) own large rank
  exact Terminal.planted ht ⟨r,rk⟩ par closed settled dy high xh own f placed cap remaining
    (by simpa only [card_empty,Nat.add_zero] using keep)

/-- The median special case has a simple cutoff on the number of low
neighbors. In particular the high-to-high degrees may vary arbitrarily
subject to this cutoff. -/
theorem median (ht : T.IsTree) (rk : r ∈ K) (rs : r ∉ S)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i ∈ K, ∀ j ∈ K, T.Adj i j → (i ∈ S ↔ j ∉ S))
    (two : ∀ i ∈ K, i ∈ S → 2 ≤ degIn T K i)
    (common : ∀ i ∈ K, i ∈ S → 3 ≤ degIn T K i → T.Adj r i)
    (settled : ∀ i ∈ K, i ∈ S → T.neighborFinset i ⊆ K)
    (cap : (K \ S).card + (D \ K).card ≤ a)
    (remaining : ∀ j ∉ K, 2 ≤ T.degree j → j ∈ D ∧ T.degree j = 2 ∧ ∃ i ∈ K, T.Adj i j)
    (hn : 1 ≤ n) (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) (small : 2*a ≤ k+2)
    (deg : ∀ x ∈ H, (K \ S).card ≤ degIn G Hᶜ x) :
    Nonempty (T.Copy G) := by
  have hcard := card_add_card_compl H
  rw [Fintype.card_fin] at hcard
  have high : ∀ x ∈ H, k ≤ G.degree x := by
    intro x hx
    rw [defh] at hx
    exact (mem_filter.mp hx).2
  apply complete ht rk rs reach part two common settled cap remaining high (Subset.refl H)
    disjoint_compl_right (card_pos.mp (by omega)) (by omega) deg
  intro x hx
  rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
  exact small.trans (Nat.add_le_add_right (high x hx) 2)

end LKS.Restore
