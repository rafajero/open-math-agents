import Block

/-!
# The total leaf condition, including equality
LKS-19, @rafajero with Codex.
-/
open SimpleGraph Finset LKS_H2 LKS.Moving LKS.Demand
namespace LKS.Boundary
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- End of the equality proof. If the chosen tip is in the first class,
use the sum over all heads. Otherwise use a terminal edge and a biclique. -/
theorem boundary (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (sm : A.card ≤ Aᶜ.card) (bound : D.card ≤ Aᶜ.card+2) :
    Nonempty (T.Copy G) := by
  classical
  by_cases easy : D.card ≤ Aᶜ.card+1
  · exact side hn ht med part defd easy
  have atBound : D.card = Aᶜ.card+2 := by omega
  let H := univ.filter fun v => k ≤ G.degree v
  let U := (D : Set (Fin (k+1)))
  let B : Finset U := univ.filter fun i => i.val ∈ A
  have memB (i : U) : i ∈ B ↔ i.val ∈ A := by simp [B]
  have colors (x y : U) (e : (T.induce U).Adj x y) : x ∈ B ↔ y ∉ B := by
    rw [memB,memB]; exact part _ _ e
  have cs : Fintype.card U = D.card := by simp [U]
  by_contra fail
  obtain ⟨dm,rc,cc,tree,bal,reg,large,t,zero,pos,miss,eq⟩ :=
    Tight.equality hn ht (H := H) rfl med part defd atBound memB fail
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  obtain ⟨s,sd,r,rd,sr,leaf⟩ := Tight.tipExists ht defd (by omega)
  by_cases sa : s ∈ A
  · exact fail (Tight.tip hn ht med part defd sm bound ⟨s,sd,sa,r,rd,sr,leaf⟩)
  let i : U := ⟨s,sd⟩
  let j : U := ⟨r,rd⟩
  have ns : i ∉ B := fun h => sa ((memB i).mp h)
  have edge : (T.induce U).Adj j i := sr.symm
  have jr : j ∈ B := (colors _ _ edge).mpr ns
  have ls (z : U) (e : (T.induce U).Adj i z) : z = j :=
    Subtype.ext (leaf _ z.property e)
  have pp := pos i (mem_compl.mpr ns) j ls
  have lo := Saturate.low (T.induce U) tree B colors (by omega) i ns G H t zero pp miss eq
  have same := common (T.induce U) tree B colors (by omega) cc j i jr edge ls G H t zero eq miss pp
  obtain ⟨X,Y,xh,yl,bx,by',complete⟩ :=
    block hn bal (fun x hx => (show 1 ≤ B.card-1 by omega).trans (large x hx))
      (b := Aᶜ.card) (by rw [show Aᶜ.card+1=Fintype.card U-1 by omega]; exact lo) same
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  have ca : C.card ≤ Aᶜ.card := card_le_card (filter_subset _ _)
  have ab : B.card ≤ A.card := by
    rw [(sizes memB).1]
    exact card_le_card (filter_subset _ _)
  refine fail (GrowCut.grow ht part (C := C) rfl (card_pos.mp (by omega)) (X := X)
    (Y := Y) (disjoint_compl_right.mono xh yl) (card_pos.mp (by omega))
    (fun x hx => (reg x (xh hx)).ge) ?_ ?_)
  · intro x hx
    exact (show C.card ≤ Y.card by omega).trans (card_le_card (fun y hy =>
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (complete x hx y hy),hy⟩))
  intro y hy
  exact (show A.card ≤ X.card by omega).trans (card_le_card (fun x hx =>
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (complete x hx y hy).symm,hx⟩))

/-- No choice of smaller class is needed in this formulation. -/
theorem sidePlus (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (enough : D.card ≤ Aᶜ.card+2) : Nonempty (T.Copy G) := by
  by_cases sm : A.card ≤ Aᶜ.card
  · exact boundary hn ht med part defd sm enough
  have flip (x y) (e : T.Adj x y) : x ∈ Aᶜ ↔ y ∉ Aᶜ := by
    simp only [mem_compl,not_not]; exact (part _ _ e.symm).symm
  exact Demand.side hn ht med flip defd (by rw [compl_compl]; omega)


/-- Uniform nonleaf bound. This includes all diameters, host orders and
both parities. -/
theorem halfPlus (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (few : 2*(univ.filter fun x => 2 ≤ T.degree x).card ≤ k+6) :
    Nonempty (T.Copy G) := by
  obtain ⟨A,sm,part⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  exact sidePlus hn ht med part rfl (by omega)

/-- A condition on the total number of leaves. -/
theorem leavesPlus (hn : 1 ≤ n) (ht : T.IsTree)
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    {A : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (many : A.card ≤ (univ.filter fun i => T.degree i = 1).card+2) :
    Nonempty (T.Copy G) := by
  let L := univ.filter fun i => T.degree i = 1
  let D := univ.filter fun i => 2 ≤ T.degree i
  have dis : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro i hi hd
    have a : T.degree i = 1 := (mem_filter.mp hi).2
    have b : 2 ≤ T.degree i := (mem_filter.mp hd).2
    omega
  have order := card_add_card_compl A
  have tot := card_le_univ (L ∪ D)
  rw [card_union_of_disjoint dis] at tot
  change A.card ≤ L.card+2 at many
  exact sidePlus hn ht med part (D := D) rfl (by omega)


open scoped Classical in
/-- Total leaf criterion under the median-degree condition, with neither
coloring nor decidable adjacency on the tree needed as extra input. -/
theorem totalLeaves (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree)
    (many : k ≤ 2 * (univ.filter fun i => T.degree i = 1).card + 4) :
    Nonempty (T.Copy G) := by
  obtain ⟨A,sm,part⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.small_side ht
  have order := card_add_card_compl A
  rw [Fintype.card_fin] at order
  exact leavesPlus hn ht med part (by omega)

end LKS.Boundary
