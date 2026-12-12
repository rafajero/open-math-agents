import Half
import Mixed
import Join
import ComponentPacking
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Bridge
open Degrees FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

structure ThreeParts (D : Digraph W) (o z : W) (A B C : Finset W) : Prop where
  diff : o ≠ z
  part : A ∪ B ∪ C = (univ.erase o).erase z
  dis : Disjoint A B
  apart : Disjoint (A ∪ B) C
  arcs : ∀ i j, D.Adj i j → (i=o ∧ j=z) ∨ (i=o ∧ j ∈ A) ∨
    (i=z ∧ j ∈ B) ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨
    (i ∈ C ∧ j=o) ∨ (i ∈ C ∧ j ∈ C)

/-- The side B is embedded first; the center z is selected afterwards. -/
theorem delayed_mixed {n k : ℕ} (hn : k+2 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B C : Finset W} (plan : ThreeParts D o z A B C)
    (w : B) (only : ∀ j, D.Adj z j → j=w.val)
    (c : FitsAvailableRoom D C k) (a : FitsAvailableRoom D A (n-2-k))
    (b : FitsAvailableRoom D B (n-2-k-C.card)) : Embeds D G := by
  classical
  have size : A.card+B.card+C.card=n-2 := by
    rw [← card_union_of_disjoint plan.dis,← card_union_of_disjoint plan.apart,plan.part,
      card_erase_of_mem (mem_erase.mpr ⟨plan.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  obtain ⟨L,_,lc,high⟩ := screened G.Adj tour univ (n-1-k) k
    (by rw [card_univ,host]; omega)
  obtain ⟨y,yl,P,py,cp,M,hm,cm,dis,hit⟩ := half G.Adj tour L (n-1-k) lc (by omega)
  obtain ⟨I,it,ic⟩ := exists_subset_card_eq (high y yl)
  obtain ⟨v,hv⟩ := pack_by_available_room ih tree tour C I (by omega) (by rw [ic]; exact c)
  let val : C → V := fun x => (v x).val
  have vi : Function.Injective val := fun _ _ e => hv (Subtype.ext e)
  let J := univ.image val
  have jc : J.card=C.card := by simp [J,card_image_of_injective _ vi]
  have ji : J ⊆ I := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (v i).property
  have jp : Disjoint P J := by
    apply disjoint_left.mpr
    intro x hx hy
    have yx := (mem_filter.mp (py hx)).2
    exact (tour.2 y x (by rintro rfl; exact tour.1 _ yx)).mp yx (mem_filter.mp (it (ji hy))).2
  have room : M.card ≤ (M \ J).card+J.card := card_le_card_sdiff_add_card
  obtain ⟨Z,zq,cz⟩ := exists_subset_card_eq (show n-2-k-C.card ≤ (M \ J).card by omega)
  have zm : Z ⊆ M := zq.trans sdiff_subset
  have hz : Z ⊆ L.erase y := zm.trans hm
  have zj : Disjoint Z J := sdiff_disjoint.mono_left zq
  obtain ⟨g,hg⟩ := pack_by_available_room ih tree tour B Z (by omega) (by rw [cz]; exact b)
  obtain ⟨r,hr,rg⟩ := hit _ (zm (g w).property)
  have yr := (mem_filter.mp (py hr)).2
  let U := P.erase r
  have sep : Disjoint U Z := dis.mono (erase_subset _ _) zm
  have uj : Disjoint U J := jp.mono_left (erase_subset _ _)
  have uy (x : V) (hx : x ∈ U) : G.Adj y x ∧ x ≠ r :=
    ⟨(mem_filter.mp (py (mem_erase.mp hx).2)).2,(mem_erase.mp hx).1⟩
  obtain ⟨f,hf⟩ := pack_by_available_room ih tree tour A U (by omega)
    (by rw [show U=P.erase r from rfl,card_erase_of_mem hr,cp]; convert a using 1; omega)
  let F (x : W) : V := if x=o then y else if x=z then r else if h : x ∈ A then
    (f ⟨x,h⟩).val else if k : x ∈ B then (g ⟨x,k⟩).val else if d : x ∈ C then val ⟨x,d⟩ else y
  have fo : F o = y := by simp [F]
  have fz : F z = r := by simp [F,plan.diff.symm]
  have ext (x : W) (m : x ∈ A ∪ B ∪ C) : x ≠ o ∧ x ≠ z := by
    rw [plan.part] at m
    exact ⟨(mem_erase.mp (mem_erase.mp m).2).1,(mem_erase.mp m).1⟩
  have fa (x : W) (h : x ∈ A) : F x = (f ⟨x,h⟩).val := by
    obtain ⟨i,j⟩ := ext x (mem_union_left _ (mem_union_left _ h))
    simp [F,i,j,h]
  have fb (x : W) (h : x ∈ B) : F x = (g ⟨x,h⟩).val := by
    obtain ⟨i,j⟩ := ext x (mem_union_left _ (mem_union_right _ h))
    have k : x ∉ A := fun w => disjoint_left.mp plan.dis w h
    simp [F,i,j,h,k]
  have fc (x : W) (h : x ∈ C) : F x = val ⟨x,h⟩ := by
    obtain ⟨i,j⟩ := ext x (mem_union_right _ h)
    have e : x ∉ A := fun k => disjoint_left.mp plan.apart (mem_union_left _ k) h
    have d : x ∉ B := fun k => disjoint_left.mp plan.apart (mem_union_right _ k) h
    simp [F,i,j,e,d,h]
  refine ⟨⟨F,?_⟩,?_⟩
  · intro i j e
    rcases plan.arcs i j e with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨u,m⟩|⟨u,m⟩|⟨u,rfl⟩|⟨u,m⟩
    · rw [fo,fz]; exact yr
    · rw [fo,fa j h]
      exact (uy _ (f ⟨j,h⟩).property).1
    · rw [fz,fb j h]
      have e : (⟨j,h⟩ : B) = w := Subtype.ext (only j e)
      rw [e]; exact rg
    · rw [fa i u,fa j m]
      exact f.map_adj' (u:=⟨i,u⟩) (v:=⟨j,m⟩) e
    · rw [fb i u,fb j m]
      exact g.map_adj' (u:=⟨i,u⟩) (v:=⟨j,m⟩) e
    · rw [fc i u,fo]
      exact (mem_filter.mp (it (v ⟨i,u⟩).property)).2
    · rw [fc i u,fc j m]
      exact v.map_adj' (u:=⟨i,u⟩) (v:=⟨j,m⟩) e
  · have ne : y ≠ r := by rintro rfl; exact tour.1 y yr
    have yu : y ∉ U := fun h => tour.1 _ (uy _ h).1
    have ru : r ∉ U := fun h => (uy _ h).2 rfl
    have yz : y ∉ Z := fun h => (mem_erase.mp (hz h)).1 rfl
    have rz : r ∉ Z := disjoint_left.mp (dis.mono_right zm) hr
    have rj : r ∉ J := disjoint_left.mp jp hr
    have yj : y ∉ J := fun h => tour.1 _ (mem_filter.mp (it (ji h))).2
    have split (x : W) : x=o ∨ x=z ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C := by
      by_cases i : x=o
      · exact Or.inl i
      by_cases j : x=z
      · exact Or.inr (Or.inl j)
      right; right
      have m : x ∈ A ∪ B ∪ C := by rw [plan.part]; simp [i,j]
      simpa only [mem_union,or_assoc] using m
    have ma (x : W) (h : x ∈ A) : F x ∈ U := by rw [fa x h]; exact (f ⟨x,h⟩).property
    have mb (x : W) (h : x ∈ B) : F x ∈ Z := by rw [fb x h]; exact (g ⟨x,h⟩).property
    have ia (i j : W) (u : i ∈ A) (v : j ∈ A) (e : F i=F j) : i=j := by
      rw [fa i u,fa j v] at e
      exact congrArg Subtype.val (hf (show f ⟨i,u⟩=f ⟨j,v⟩ from Subtype.ext e))
    have ib (i j : W) (u : i ∈ B) (v : j ∈ B) (e : F i=F j) : i=j := by
      rw [fb i u,fb j v] at e
      exact congrArg Subtype.val (hg (show g ⟨i,u⟩=g ⟨j,v⟩ from Subtype.ext e))
    have mc (x : W) (h : x ∈ C) : F x ∈ J := by rw [fc x h]; exact mem_image_of_mem val (mem_univ _)
    have same (i j : W) (u : i ∈ C) (m : j ∈ C) (e : F i=F j) : i=j := by
      rw [fc i u,fc j m] at e
      exact congrArg Subtype.val (vi e)
    have du := disjoint_left.mp uj
    have dz := disjoint_left.mp zj
    intro i j eq
    change F i = F j at eq
    have di := disjoint_left.mp sep
    have x := split i
    have rightSide := split j
    grind (splits := 24)


#print axioms delayed_mixed
end SumnerLowDegree.Bridge
