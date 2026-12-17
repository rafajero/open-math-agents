import Loads80
namespace E628.Cuts80
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {U L R S T : Finset V} {a b c d : V}

/-- Two fixed stable terminal classes. A bipartite component can be
extended if either shore has no vertex seeing both classes. -/
theorem extendShore (sl : Stable G L) (sr : Stable G R)
    (s : Stable G S) (t : Stable G T)
    (no : ∀ y ∈ L, (∀ v ∈ S, ¬ G.Adj y v) ∨ (∀ v ∈ T, ¬ G.Adj y v))
    (cov : U ⊆ S ∪ T ∪ (L ∪ R)) : rk G U ≤ 3 := by
  classical
  let A := L.filter (fun y => ∀ v ∈ S, ¬ G.Adj y v)
  let B := L \ A
  have merge : ∀ X Y : Finset V, Stable G X → Stable G Y →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → Stable G (X ∪ Y) := by
    intro X Y x y n i hi j hj e
    rcases mem_union.mp hi with p | p <;> rcases mem_union.mp hj with q | q
    · exact x i p j q e
    · exact n i p j q e
    · exact n j q i p e.symm
    · exact y i p j q e
  have l : Stable G (A ∪ S) := merge A S (fun _ m _ n =>
    sl _ (mem_filter.mp m).1 _ (mem_filter.mp n).1) s fun _ m => (mem_filter.mp m).2
  have r : Stable G (B ∪ T) := by
    apply merge B T (fun _ m _ n =>
      sl _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1) t
    intro x hx
    obtain ⟨h,j⟩ := mem_sdiff.mp hx
    exact (no x h).resolve_left fun q => j (mem_filter.mpr ⟨h,q⟩)
  have all : U ⊆ (A ∪ S) ∪ (B ∪ T) ∪ R := by
    intro x hx
    have h := cov hx
    simp only [B,mem_sdiff,mem_union] at h ⊢
    tauto
  have w := (rmono G all).trans (runion G _ _)
  have j := runion G (A ∪ S) (B ∪ T)
  have := stableLow G sr
  have := stableLow G l
  have := stableLow G r
  omega

omit [Fintype V] [DecidableEq V] in
def sees (y a b : V) := G.Adj y a ∧ G.Adj y b

theorem mixedShore (sl : Stable G L) (sr : Stable G R)
    (s : Stable G {a,c}) (t : Stable G {b,d})
    (cov : U ⊆ ({a,c} : Finset V) ∪ {b,d} ∪ (L ∪ R))
    (high : 4 ≤ rk G U) (avoid : ∀ v ∈ L, ¬ G.Adj v c) :
    ∃ y ∈ L, sees G y a b ∨ sees G y a d := by
  by_contra! bad
  apply high.not_gt
  apply Nat.lt_succ_of_le
  refine extendShore G sl sr s t ?_ cov
  intro v m
  by_cases h : G.Adj v a
  · right
    intro w n j
    have z := bad v m
    simp only [mem_insert,mem_singleton] at n
    unfold sees at z
    grind
  · left
    intro w n j
    have f := avoid v m
    simp only [mem_insert,mem_singleton] at n
    grind

#print axioms extendShore
#print axioms mixedShore
end E628.Cuts80
