import Profile

/- Erdős 628 P39. Rafael Jerônimo (@rafajero) with Codex.
   Four vertices of the P37 obstruction. Adapted from the boundary
   omission argument in Overlap (P30). -/
namespace E628.Blocks
open Finset E628.Block E628.UniformCut E628.Wide
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W X S Q : Finset V} {v : V}

omit [Fintype V] in
/-- A four-clique disjoint from S cannot have a common neighbour there. -/
theorem cover (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (sw : S ⊆ W) (sub : Q ⊆ W \ S) (cl : G.IsClique (Q : Set V))
    (four : Q.card = 4) : S ⊆ Q.biUnion (holes G S) := by
  intro s ss
  by_contra miss
  have no : s ∉ Q := fun h => (mem_sdiff.mp (sub h)).2 ss
  have big : G.IsClique (↑(insert s Q) : Set V) := by
    rw [coe_insert]
    apply cl.insert
    intro x hx _
    by_contra bad
    exact miss (mem_biUnion.mpr ⟨x,hx,(holeMem G).mpr ⟨ss,fun e => bad e.symm⟩⟩)
  have count := cap _ (insert_subset (sw ss) (sub.trans sdiff_subset)) big
  rw [card_insert_of_notMem no,four] at count
  omega

/-- Every vertex of a four-clique meeting the boundary sees at least
eight of its vertices, provided that the omissions cover it. -/
theorem eight (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (qx : Q ⊆ X) (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (touch : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) (cov : S ⊆ Q.biUnion (holes G S)) :
    ∀ x ∈ Q, (holes G S x).card + 8 ≤ S.card := by
  obtain ⟨x,xq,mx⟩ := exists_max_image Q (fun u => (holes G S u).card)
    (card_pos.mp (by omega))
  obtain ⟨t,ts,xt⟩ := touch x xq
  have strict : (holes G S x).card < S.card := by
    have sub : holes G S x ⊆ S.erase t := by
      intro z hz
      obtain ⟨zs,no⟩ := (holeMem G).mp hz
      exact mem_erase.mpr ⟨fun e => no (e.symm ▸ xt),zs⟩
    exact (card_le_card sub).trans_lt (card_erase_lt_of_mem ts)
  have bound := Overlap.unionBound G flex st sx qx cl four xq mx
  dsimp only at bound
  have small := card_le_card cov
  intro y yq
  have le := mx y yq
  omega

theorem five (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (qx : Q ⊆ X) (cl : G.IsClique (Q : Set V))
    (lim : ∀ x ∈ Q, (holes G S x).card + 5 ≤ S.card) :
    ∀ x ∈ Q, ∀ y ∈ Q, (holes G S x ∪ holes G S y).card + 5 ≤ S.card := by
  intro x xq y yq
  by_cases xy : holes G S x ⊆ holes G S y
  · rw [union_eq_right.mpr xy]
    exact lim _ yq
  by_cases yx : holes G S y ⊆ holes G S x
  · rw [union_eq_left.mpr yx]
    exact lim _ xq
  have ne : x ≠ y := fun e => xy (e ▸ Subset.refl _)
  exact Overlap.commonFive G flex st sx (qx xq) (qx yq) (cl xq yq ne) xy yx

/-- The omission bounds for the first branch of StarFour.profile.
The degree restriction is used only to obtain stability of the neighbourhood. -/
theorem bounds (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (vw : v ∈ W) (eq : S = nb G W v) (small : S.card ≤ 14)
    (sub : Q ⊆ (W \ {v}) \ S) (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (touch : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) :
    S ⊆ Q.biUnion (holes G S) ∧ (∀ x ∈ Q, (holes G S x).card + 8 ≤ S.card) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, (holes G S x ∪ holes G S y).card + 5 ≤ S.card := by
  have sx : S ⊆ W \ {v} := by
    rw [eq]
    intro x hx
    obtain ⟨xw,e⟩ := (nbMem G).mp hx
    exact mem_sdiff.mpr ⟨xw,fun h => e.ne.symm (mem_singleton.mp h)⟩
  have cov := cover G cap (sx.trans sdiff_subset)
    (sub.trans (sdiff_subset_sdiff sdiff_subset (Subset.refl S))) cl four
  have flex := Wide.byPoint G ns vw (Point.pointFull G rank)
  have st := Degree.stableBelow G rank ns cap vw (by rw [← eq]; omega)
  rw [← eq] at flex st
  have qx := sub.trans sdiff_subset
  have lim := eight G flex st sx qx cl four touch cov
  exact ⟨cov,lim,five G flex st sx qx cl (fun x hx => by have h := lim x hx; omega)⟩

#print axioms cover
#print axioms eight
#print axioms five
#print axioms bounds
end E628.Blocks
