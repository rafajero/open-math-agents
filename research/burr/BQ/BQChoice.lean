import BQKey
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable (D : Digraph V) (A : Set V) (p q w s : V)
set_option maxHeartbeats 800000

theorem choice [Fintype V] (st : Start D A p q w s) (tour : Complete D A)
    (many : 4≤(side A p q w).ncard) : Fixed D A p ∨ Fixed D A q := by
  apply or_iff_not_imp_left.mpr
  intro bad
  have no := mt (fixedIff D A p q w s st tour many).mpr bad
  let H := side A p q w
  let G := Winners D H
  have first (x) (hx : x ∈ H) : D.Adj x p :=
    (tour x hx.1 p st.ip hx.2.1).resolve_right (fun e => no (.inl ⟨x,hx,e⟩))
  have good (x) (hx : x ∈ G) : x ∈ eligible D A p q w := by
    obtain ⟨h,y,k,_,e⟩ := hx
    exact ⟨h, ready D A k.1 st.ip k.2.1 e (first _ h)⟩
  have links (x) (hx : x ∈ Winners D G) : D.Adj q x ∧ D.Adj w x := by
    obtain ⟨h,y,k,ne,e⟩ := hx
    have r : x ∈ Winners D (eligible D A p q w) := ⟨good _ h,y,good _ k,ne,e⟩
    exact ⟨(tour x h.1.1 q st.iq h.1.2.2.1).resolve_left (fun a => no (.inr ⟨x,r,.inl a⟩)),
      (tour x h.1.1 w st.iw h.1.2.2.2).resolve_left (fun a => no (.inr ⟨x,r,.inr a⟩))⟩
  have l := loseOne D H (fun i hi j hj => tour i hi.1 j hj.1)
  change H.ncard ≤ G.ncard+1 at l
  change 4 ≤ H.ncard at many
  have l' := loseOne D G (fun i hi j hj => tour i hi.1.1 j hj.1.1)
  obtain ⟨x,hx,y,hy,xy⟩ := (Set.one_lt_ncard (s:=Winners D G) (Set.toFinite _)).mp (by omega)
  let U := H \ {x,y}
  have bound := (Set.ncard_le_ncard (show H ⊆ U ∪ {x,y} from fun _ h =>
    or_iff_not_imp_right.mpr (fun a => ⟨h,a⟩))).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_pair xy] at bound
  obtain ⟨i,hi,j,hj,ij⟩ := (Set.one_lt_ncard (s:=U) (Set.toFinite _)).mp (by omega)
  have extra : ∃ z ∈ U,D.Adj q z := by
    by_contra! none
    have el (a) (ha : a∈U) : a ∈ eligible D A p q w ∧ D.Adj a q := by
      have e := (tour a ha.1.1 q st.iq ha.1.2.2.1).resolve_right (none _ ha)
      have old := st.old
      exact ⟨⟨ha.1,ready D A st.ip st.iq (by simp at old;tauto) (first _ ha.1) e⟩,e⟩
    rcases tour i hi.1.1 j hj.1.1 ij with e|e
    · exact no (.inr ⟨i,⟨(el _ hi).1,j,(el _ hj).1,ij,e⟩,.inl (el _ hi).2⟩)
    exact no (.inr ⟨j,⟨(el _ hj).1,i,(el _ hi).1,ij.symm,e⟩,.inl (el _ hj).2⟩)
  obtain ⟨z,⟨⟨za,_,zq,zw⟩,n⟩,qz⟩ := extra
  obtain ⟨⟨xa,_,xq,xw⟩,rx⟩ := good _ hx.1
  obtain ⟨⟨ya,_,yq,yw⟩,ry⟩ := good _ hy.1
  refine ⟨x,w,y,z,?_,st.iq,xa,st.iw,ya,za,qz,(links _ hx).1,(links _ hx).2,
    (links _ hy).2,st.rq,rx,st.rw,ry⟩
  have old := st.old
  simp at old n ⊢;grind

theorem seven [Fintype V] (st : Start D A p q w s) (tour : Complete D A)
    (many : 7 ≤ A.ncard) : Fixed D A p ∨ Fixed D A q := by
  apply choice D A p q w s st tour
  have sub : A ⊆ side A p q w ∪ {p,q,w} := by
    intro x hx
    simp [side,hx];tauto
  have b := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have e := Set.ncard_insert_le p ({q,w} : Set V)
  have t := Set.ncard_insert_le q ({w} : Set V)
  rw [Set.ncard_singleton] at t
  omega
#print axioms choice
#print axioms seven
end BurrP1.Batch.LocalMove.Replant
