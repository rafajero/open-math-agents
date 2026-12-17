import MultiRoute79
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P E H I Z D U Y : Finset V} {k : ℕ} {f g : V → Fin k}

/- Move the first deleted set and an arbitrary part of the disagreement
to g. Only edges crossing the two parts can cause a conflict. -/
omit [Fintype V] in
theorem patch (sub : Y ⊆ P)
    (p : TihanySeparator.Proper G (P \ E) f)
    (q : TihanySeparator.Proper G (P \ H) g)
    (a : ∀ v ∈ Y, v ∈ E → v ∈ U) (b : ∀ v ∈ Y, v ∈ U → v ∉ H)
    (sep : ∀ v ∈ Y, v ∈ U → ∀ w ∈ Y, w ∉ U → G.Adj v w → g v ≠ f w) :
    rk G Y ≤ k := by
  have m : ∀ v ∈ Y, v ∈ U → v ∈ P \ H :=
    fun v h j => mem_sdiff.mpr ⟨sub h,b v h j⟩
  have n : ∀ v ∈ Y, v ∉ U → v ∈ P \ E :=
    fun v h j => mem_sdiff.mpr ⟨sub h,fun l => j (a v h l)⟩
  apply TihanySeparator.lower G (f:=fun v => if v ∈ U then g v else f v)
  intro v hv w hw e
  by_cases r : v ∈ U <;> by_cases s : w ∈ U
  · simpa only [if_pos r,if_pos s] using q _ (m _ hv r) _ (m _ hw s) e
  · simpa only [if_pos r,if_neg s] using sep _ hv r _ hw s e
  · simpa only [if_neg r,if_pos s] using (sep _ hw s _ hv r e.symm).symm
  · simpa only [if_neg r,if_neg s] using p _ (n _ hv r) _ (n _ hw s) e

omit [Fintype V] in
theorem shielded (sub : Y ⊆ P)
    (p : TihanySeparator.Proper G (P \ E) f)
    (q : TihanySeparator.Proper G (P \ H) g)
    (dis : ∀ v ∈ Y, v ∈ E → v ∉ H)
    (st : Stable G Z) (zh : Disjoint Z H)
    (matchEnd : ∀ v ∈ E, ∀ w ∈ H, G.Adj v w → g v ≠ f w)
    (agree : ∀ v ∈ Y, v ∉ E → v ∉ H → v ∉ Z → f v = g v)
    (safe : ∀ z ∈ Z, (∀ v ∈ E, G.Adj v z → g v ≠ f z) ∨
      (∀ w ∈ H, G.Adj z w → g z ≠ f w)) :
    rk G Y ≤ k := by
  classical
  let T := Z.filter fun z => ∀ w ∈ H, G.Adj z w → g z ≠ f w
  apply patch G sub p q (U:=E ∪ T) (fun _ _ h => mem_union_left _ h)
  · intro v hv a
    rcases mem_union.mp a with i|i
    · exact dis _ hv i
    exact disjoint_left.mp zh (mem_filter.mp i).1
  intro v hv a w hw n e
  have ne : w ∉ E := fun t => n (mem_union_left _ t)
  have nt : w ∉ T := fun t => n (mem_union_right _ t)
  by_cases l : w ∈ H
  · rcases mem_union.mp a with i|i
    · exact matchEnd v i w l e
    exact (mem_filter.mp i).2 w l e
  by_cases wz : w ∈ Z
  · have ok := (safe w wz).resolve_right (fun r => nt (mem_filter.mpr ⟨wz,r⟩))
    rcases mem_union.mp a with i|i
    · exact ok v i e
    exact False.elim (st v (mem_filter.mp i).1 w wz e)
  have vh : v ∉ H := by
    rcases mem_union.mp a with i|i
    · exact dis _ hv i
    exact disjoint_left.mp zh (mem_filter.mp i).1
  rw [agree w hw ne l wz]
  exact q _ (mem_sdiff.mpr ⟨sub hv,vh⟩) _ (mem_sdiff.mpr ⟨sub hw,l⟩) e

theorem residualCost (h : rk G Y ≤ k) (cov : P ⊆ Y ∪ I)
    (dp : D ⊆ P) : rk G D ≤ k + rk G (D ∩ I) := by
  have incl : D ⊆ Y ∪ (D ∩ I) := by
    intro v hv
    rcases mem_union.mp (cov (dp hv)) with m|m
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_inter.mpr ⟨hv,m⟩)
  exact ((rmono G incl).trans (runion G _ _)).trans (Nat.add_le_add_right h _)

#print axioms patch
#print axioms shielded
#print axioms residualCost
end E628.Six79
