import CrossPrivate
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
variable [Fintype V] {F : V → V → Fin 5} {i j : Fin 5}

noncomputable def partitions (D : Finset V) (k : ℕ) : Finset (Set (V × V)) := by
  classical
  exact univ.filter (fun r => ∃ g : V → ℕ, Proper G D g ∧ (D.image g).card ≤ k ∧ trace D g = r)

omit [DecidableEq V] in
theorem canonical (D : Finset V) (k : ℕ) : Covers G D k (partitions G D k) := by
  classical
  intro g hg small
  exact mem_filter.mpr ⟨mem_univ _,g,hg,small,rfl⟩

theorem exactRank (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (fam : Family G (W \ K) (common G W K) F) (ur : u ∈ common G W K) :
    rk G (W \ region G W K u (F u) i j) = 5 := by
  let L := (W \ K).erase u
  let A := band L (F u) i
  let D := band (far G W K) (F u) j
  let Z := W \ (A ∪ (D ∪ K))
  have sa := bandStable G (i:=i) (fam u ur) (Subset.refl _)
  have sd := bandStable G (i:=j) (fam u ur) (farSub G ur)
  have low := PinnedEdge.shield G (a:=6) rank two
    (show D ⊆ far G W K from filter_subset _ _) sd
  have sub : (W \ K) \ D ⊆ A ∪ Z := by
    intro x h
    simp only [Z,mem_union,mem_sdiff] at *
    tauto
  have t := low.trans ((rmono G sub).trans (runion G _ _))
  have aa : rk G A ≤ 1 := stableLow G sa
  obtain ⟨v,p,e⟩ := AllCores.force G rank kw ck two ur (fam u ur) i
  have vj := ((commonMem G).mp p).1
  have va : v ∈ A := mem_filter.mpr ⟨mem_erase.mpr ⟨e.1.ne.symm,vj⟩,e.2⟩
  have sub' : Z ⊆ W \ insert v K := by
    intro x h
    obtain ⟨xw,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨xw,fun q => n ((mem_insert.mp q).elim
      (fun m => mem_union_left _ (m.symm ▸ va)) (fun b => mem_union_right _ (mem_union_right _ b)))⟩
  obtain ⟨b,c⟩ := PinnedEdge.triple G kw ck two p
  have upper' := (rmono G sub').trans_lt (lowOutside G ns b c.ge)
  change rk G Z = 5
  omega

/-- Canonical conclusion, with actual colour partitions and no
assumption about the availability of lists of colourings. -/
theorem twelvePartitions (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (fam : Family G (W \ K) (common G W K) F) (ur : u ∈ common G W K) :
    ∃ i j, j ≠ i ∧ rk G (W \ region G W K u (F u) i j) = 5 ∧
      12 ≤ (partitions G (W \ region G W K u (F u) i j) 5).card := by
  obtain ⟨i,j,n,h⟩ := dozen G rank ns cap kw ck two fam ur
    (P:=fun i j => partitions G (W \ region G W K u (F u) i j) 5)
    (fun _ _ _ => canonical G _ _)
  exact ⟨i,j,n,exactRank G rank ns kw ck two fam ur,h⟩

#print axioms canonical
#print axioms exactRank
#print axioms twelvePartitions
end E628.Cross
