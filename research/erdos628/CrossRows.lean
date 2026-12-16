import CrossPacking
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
variable [Fintype V] {P : Finset (Set (V × V))}

/-- Count cliques by their unique point in a stable class. -/
theorem rows (rank : rk G W = k + 3) (ns : ¬ Split G W (k+1) 3)
    (aw : A ⊆ W) (bw : B ⊆ W) (dis : Disjoint A B) (sa : Stable G A)
    (b2 : rk G B ≤ 2) (E : V → Finset (Finset V))
    (data : ∀ x ∈ A, ∀ T ∈ E x, T ⊆ nb G B x ∧ G.IsClique (T : Set V) ∧ T.card = 2)
    (cov : Covers G (W \ (A ∪ B)) k P) :
    ∑ x ∈ A, (E x).card ≤ P.card := by
  let L := fun x => (E x).image (insert x)
  have sub : ∀ x ∈ A, ∀ T ∈ E x, T ⊆ B :=
    fun x i t j => (data x i t j).1.trans (included G)
  have no : ∀ x ∈ A, ∀ T ∈ E x, x ∉ T :=
    fun x i t j h => disjoint_left.mp dis i (sub x i t j h)
  have count (x) (i : x ∈ A) : (L x).card = (E x).card := by
    apply card_image_of_injOn
    intro T j U h e
    have q := congrArg (fun l : Finset V => l.erase x) e
    simpa only [erase_insert (no x i T j),erase_insert (no x i U h)] using q
  have sep : Set.PairwiseDisjoint (↑A : Set V) L := by
    intro x i y j n
    apply disjoint_left.mpr
    intro S hs ks
    obtain ⟨T,m,eq⟩ := mem_image.mp hs
    obtain ⟨U,l,h⟩ := mem_image.mp ks
    have a : x ∈ insert y U := by rw [h,← eq];exact mem_insert_self _ _
    exact disjoint_left.mp dis i (sub y j U l ((mem_insert.mp a).resolve_left n))
  have cap : ∀ T ⊆ A ∪ B, G.IsClique (T : Set V) → T.card ≤ 3 := by
    intro T h q
    rw [← clRank G q]
    exact (rmono G h).trans ((runion G _ _).trans (Nat.add_le_add (stableLow G sa) b2))
  rw [← sum_congr rfl count,← card_biUnion sep]
  apply packing G rank ns (union_subset aw bw) cap _ _ cov
  intro S hs
  obtain ⟨x,i,m⟩ := mem_biUnion.mp hs
  obtain ⟨T,j,rfl⟩ := mem_image.mp m
  obtain ⟨s,c,t⟩ := data x i T j
  refine ⟨insert_subset (mem_union_left _ i) ((sub x i T j).trans subset_union_right),
    ?_,by rw [card_insert_of_notMem (no x i T j),t]⟩
  rw [coe_insert]
  exact c.insert (fun _ l _ => ((nbMem G).mp (s l)).2)

#print axioms rows
end E628.Cross
