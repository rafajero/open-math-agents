import Crossed79
namespace E628.Six79
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P R A B D J U W : Finset V} {k : ℕ} {f : V → Fin k} {a b x : V}

theorem stableLoss (P B : Finset V) (h : Stable G B) :
    rk G P ≤ rk G (P \ B) + 1 := by
  have cov : P ⊆ P \ B ∪ B := by
    intro v hv
    simp only [mem_union,mem_sdiff]
    tauto
  exact ((rmono G cov).trans (runion G _ _)).trans (Nat.add_le_add_left (stableLow G h) _)

theorem sideRank (hi : k + 2 ≤ rk G D) (dp : D ⊆ P) (st : Stable G B)
    (hb : b ∈ B) (p : TihanySeparator.Proper G (P \ {a,b}) f) :
    rk G (D \ B) = k+1 ∧ (∀ U ⊆ D \ B, k+1 ≤ rk G U → a ∈ U) := by
  have sub : (D \ B).erase a ⊆ P \ {a,b} := by
    intro v hv
    obtain ⟨u,w⟩ := mem_erase.mp hv
    obtain ⟨d,n⟩ := mem_sdiff.mp w
    exact mem_sdiff.mpr ⟨dp d,fun t => n ((mem_singleton.mp
      ((mem_insert.mp t).resolve_left u)).symm ▸ hb)⟩
  have low : rk G ((D \ B).erase a) < k+1 := Nat.lt_succ_of_le
    (TihanySeparator.lower G (TihanySeparator.restrict G p sub))
  have z := stableLoss G D B st
  exact ⟨le_antisymm (upperOne G low) (by omega),fun _ h j => pin G low h j⟩

theorem forceLink (ns : ¬ Split G W 6 3) (xb : ({x,b} : Finset V) ⊆ W)
    (edge : G.Adj x b) (sub : U ⊆ W.erase x \ B) (hb : b ∈ B)
    (high : 6 ≤ rk G U) : common G W {x,b} ⊆ U := by
  have pair : G.IsClique (({x,b} : Finset V) : Set V) := by simp [edge.ne,edge]
  have two : ({x,b} : Finset V).card = 2 := by simp [edge.ne]
  apply E628.PinnedEdge.pinned G ns xb pair two _ high
  intro v hv
  obtain ⟨u,n⟩ := mem_sdiff.mp (sub hv)
  obtain ⟨d,w⟩ := mem_erase.mp u
  exact mem_sdiff.mpr ⟨w,fun t => n ((mem_singleton.mp
    ((mem_insert.mp t).resolve_left d)).symm ▸ hb)⟩

def locked (R : Finset V) (f : V → Fin k) (v : V) :=
  ∀ i : Fin k, ∃ w ∈ R, G.Adj v w ∧ f w = i

omit [Fintype V] in
theorem lock (high : k < rk G U) (s : Stable G A) (p : TihanySeparator.Proper G (U.erase a) f) :
    locked G (U \ A) f a ∨ a ∉ A := by
  by_cases ha : a ∈ A
  · left
    intro i
    by_contra miss
    have forbid : ∀ y ∈ U, G.Adj a y → f y ≠ i := by
      intro y hy e eq
      exact miss ⟨y,mem_sdiff.mpr ⟨hy,fun t => s _ ha _ t e⟩,e,eq⟩
    apply high.not_ge
    apply TihanySeparator.lower G (f:=fun v => if v = a then i else f v)
    intro y hy z hz adj
    by_cases ey : y = a
    · subst y
      simpa [adj.ne.symm] using (forbid z hz adj).symm
    by_cases ez : z = a
    · subst z
      simpa [ey] using (forbid y hy adj.symm)
    simpa only [if_neg ey,if_neg ez] using p _ (mem_erase.mpr ⟨ey,hy⟩) _
      (mem_erase.mpr ⟨ez,hz⟩) adj
  · exact Or.inr ha

omit [Fintype V] in
theorem exactLock (p : TihanySeparator.Proper G (P \ {a,b}) f)
    (r : R ⊆ P \ {a,b}) (h : locked G R f a) (j : locked G R f b)
    {v : V} (m : v ∈ P) : locked G R f v ↔ v ∈ ({a,b} : Finset V) := by
  constructor
  · intro l
    by_contra n
    obtain ⟨w,u,e,t⟩ := l (f v)
    exact p _ (r u) _ (mem_sdiff.mpr ⟨m,n⟩) e.symm t
  intro i
  rcases mem_insert.mp i with q|q
  · exact q.symm ▸ h
  exact (mem_singleton.mp q).symm ▸ j

#print axioms stableLoss
#print axioms sideRank
#print axioms forceLink
#print axioms lock
#print axioms exactLock
end E628.Six79
