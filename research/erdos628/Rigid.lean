import Eight
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex.
   Select a component without changing the boundary. -/
namespace E628.Rigid
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

def Fixed (A : Finset V) : Prop :=
  ∀ f g : V → Fin 2, TihanySeparator.Proper G A f → TihanySeparator.Proper G A g →
    ∀ x ∈ A, ∀ y ∈ A, (f x = f y ↔ g x = g y)

omit [Fintype V] in
theorem piece (an : A.Nonempty) :
    ∃ D ⊆ A, D.Nonempty ∧ Fixed G D ∧ ∀ x ∈ D, ∀ y ∈ A, G.Adj x y → y ∈ D := by
  classical
  let P := fun D : Finset V => D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ A, G.Adj x y → y ∈ D
  let F := A.powerset.filter P
  have af : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A),an,fun _ _ _ i _ => i⟩
  obtain ⟨D,df,mn⟩ := exists_min_image F card ⟨A,af⟩
  obtain ⟨da,dn,cl⟩ := mem_filter.mp df
  refine ⟨D,mem_powerset.mp da,dn,?_,cl⟩
  intro f g hf hg x xd y yd
  let J := D.filter fun z => f z = f x ↔ g z = g x
  have jf : J ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans (mem_powerset.mp da)),
      ⟨x,mem_filter.mpr ⟨xd,by simp⟩⟩,?_⟩
    intro u hu v va e
    obtain ⟨ud,eq⟩ := mem_filter.mp hu
    have vd := cl u ud v va e
    have ne := hf u ud v vd e
    have ne' := hg u ud v vd e
    exact mem_filter.mpr ⟨vd,by omega⟩
  have same : J = D := eq_of_subset_of_card_le (filter_subset _ _) (mn J jf)
  have yj : y ∈ J := same.symm ▸ yd
  exact (eq_comm.trans (mem_filter.mp yj).2).trans eq_comm

omit [Fintype V] in
theorem smaller (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    ∃ D ⊆ A, ∃ E, D.Nonempty ∧ Fixed G D ∧ E ⊆ W ∧ Disjoint D E ∧
      (∀ x ∈ D, ∀ y ∈ E, ¬ G.Adj x y) ∧ D ∪ E = A ∪ B := by
  obtain ⟨D,da,dn,fx,cl⟩ := piece G an
  refine ⟨D,da,B ∪ (A \ D),dn,fx,union_subset bw (sdiff_subset.trans aw),?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ d e => (mem_union.mp e).elim
      (disjoint_left.mp dis (da d)) (fun z => (mem_sdiff.mp z).2 d)
  · intro x xd y ye h
    exact (mem_union.mp ye).elim (fun yb => anti x (da xd) y yb h)
      (fun j => (mem_sdiff.mp j).2 (cl x xd y (mem_sdiff.mp j).1 h))
  · ext x
    have a : x ∈ D → x ∈ A := fun h => da h
    simp only [mem_union,mem_sdiff]
    tauto
#print axioms Fixed
#print axioms piece
#print axioms smaller
end E628.Rigid
