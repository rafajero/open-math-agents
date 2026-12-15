import Terminal
/-!
# A balanced subcut keeping the local capacity for terminal extensions
LKS-21. See Spider.md §1, @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2 LKS.MatchCut
namespace LKS.Harvest
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X₀ Y₀ : Finset (Fin n)} {a p : ℕ}

/-- Select a matching without losing any of the counted neighbors at
a surviving row. Both the planting condition p and extension condition
2a - 2 are local. -/
theorem select (sub : X₀ ⊆ H) (dis : Disjoint H Y₀) (ne : X₀.Nonempty)
    (bal : Y₀.card ≤ X₀.card) (pos : 1 ≤ p)
    (deg : ∀ x ∈ X₀, p ≤ degIn G Y₀ x)
    (room : ∀ x ∈ X₀, 2*a ≤ degIn G H x + degIn G Y₀ x + 2) :
    ∃ X ⊆ H, ∃ Y, ∃ m : Fin n → Fin n, Disjoint H Y ∧ Owner G X Y m ∧
      (∀ x ∈ X, p ≤ degIn G Y x) ∧ (∃ x ∈ X, Ranked G X Y x) ∧
      ∀ x ∈ X, 2*a ≤ degIn G H x + degIn G Y x + 2 := by
  obtain ⟨X,xs,Y,ys,live,eq,keep,expand⟩ :=
    core ne bal (G := G) (fun x hx => pos.trans (deg x hx))
  have same (x) (hx : x ∈ X) : degIn G Y x = degIn G Y₀ x :=
    congrArg card (Subset.antisymm (inter_subset_inter (Subset.refl _) ys) (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,keep x hx h⟩))
  obtain ⟨z,zx⟩ := live
  obtain ⟨w,hw⟩ := card_pos.mp (pos.trans (deg z (xs zx)))
  obtain ⟨m,own,_⟩ := prescribed eq expand (keep z zx hw) zx
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1).symm
  refine ⟨X,xs.trans sub,Y,m,dis.mono_right ys,own,?_,ranked ⟨z,zx⟩ eq.le,?_⟩
  · intro x hx
    rw [same x hx]
    exact deg _ (xs hx)
  intro x hx
  rw [same x hx]
  exact room _ (xs hx)

end LKS.Harvest
