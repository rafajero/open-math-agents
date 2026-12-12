import Half
import Join
import ComponentPacking
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Bridge
open Degrees FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

/-- The side B is embedded first; the center z is selected afterwards. -/
theorem delayed {n : ℕ} (hn : 3 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B : Finset W} (plan : CutPlan D o z A B)
    (w : B) (only : ∀ j, D.Adj z j → j=w.val)
    (a : FitsAvailableRoom D A (n-2))
    (b : FitsAvailableRoom D B (n-2)) : Embeds D G := by
  classical
  have size : A.card+B.card=n-2 := by
    rw [← card_union_of_disjoint plan.dis,plan.part,
      card_erase_of_mem (mem_erase.mpr ⟨plan.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  obtain ⟨y,_,P,py,cp,Z,hz,cz,dis,hit⟩ := half G.Adj tour univ (n-1)
    (by rw [card_univ,host]; omega) (by omega)
  obtain ⟨g,hg⟩ := pack_by_available_room ih tree tour B Z (by omega) (by rw [cz]; exact b)
  obtain ⟨r,hr,rg⟩ := hit _ (g w).property
  have yr := (mem_filter.mp (py hr)).2
  let U := P.erase r
  have sep : Disjoint U Z := dis.mono_left (erase_subset _ _)
  have uy (x : V) (hx : x ∈ U) : G.Adj y x ∧ x ≠ r :=
    ⟨(mem_filter.mp (py (mem_erase.mp hx).2)).2,(mem_erase.mp hx).1⟩
  obtain ⟨f,hf⟩ := pack_by_available_room ih tree tour A U (by omega)
    (by rw [show U=P.erase r from rfl,card_erase_of_mem hr,cp]; exact a)
  let F (x : W) : V := if x=o then y else if x=z then r else if h : x ∈ A then
    (f ⟨x,h⟩).val else if k : x ∈ B then (g ⟨x,k⟩).val else y
  have fo : F o = y := by simp [F]
  have fz : F z = r := by simp [F,plan.diff.symm]
  have ext (x : W) (m : x ∈ A ∪ B) : x ≠ o ∧ x ≠ z := by
    rw [plan.part] at m
    exact ⟨(mem_erase.mp (mem_erase.mp m).2).1,(mem_erase.mp m).1⟩
  have fa (x : W) (h : x ∈ A) : F x = (f ⟨x,h⟩).val := by
    obtain ⟨i,j⟩ := ext x (mem_union_left _ h)
    simp [F,i,j,h]
  have fb (x : W) (h : x ∈ B) : F x = (g ⟨x,h⟩).val := by
    obtain ⟨i,j⟩ := ext x (mem_union_right _ h)
    have k : x ∉ A := fun w => disjoint_left.mp plan.dis w h
    simp [F,i,j,h,k]
  refine ⟨⟨F,?_⟩,?_⟩
  · intro i j e
    rcases plan.arcs i j e with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨u,v⟩|⟨u,v⟩
    · rw [fo,fz]; exact yr
    · rw [fo,fa j h]
      exact (uy _ (f ⟨j,h⟩).property).1
    · rw [fz,fb j h]
      have e : (⟨j,h⟩ : B) = w := Subtype.ext (only j e)
      rw [e]; exact rg
    · rw [fa i u,fa j v]
      exact f.map_adj' (u:=⟨i,u⟩) (v:=⟨j,v⟩) e
    · rw [fb i u,fb j v]
      exact g.map_adj' (u:=⟨i,u⟩) (v:=⟨j,v⟩) e
  · have ne : y ≠ r := by rintro rfl; exact tour.1 y yr
    have yu : y ∉ U := fun h => tour.1 _ (uy _ h).1
    have ru : r ∉ U := fun h => (uy _ h).2 rfl
    have yz : y ∉ Z := fun h => (mem_erase.mp (hz h)).1 rfl
    have rz : r ∉ Z := disjoint_left.mp dis hr
    have split (x : W) : x=o ∨ x=z ∨ x ∈ A ∨ x ∈ B := by
      by_cases i : x=o
      · exact Or.inl i
      by_cases j : x=z
      · exact Or.inr (Or.inl j)
      right; right
      apply mem_union.mp
      rw [plan.part]
      exact mem_erase.mpr ⟨j,mem_erase.mpr ⟨i,mem_univ _⟩⟩
    have ma (x : W) (h : x ∈ A) : F x ∈ U := by rw [fa x h]; exact (f ⟨x,h⟩).property
    have mb (x : W) (h : x ∈ B) : F x ∈ Z := by rw [fb x h]; exact (g ⟨x,h⟩).property
    have ia (i j : W) (u : i ∈ A) (v : j ∈ A) (e : F i=F j) : i=j := by
      rw [fa i u,fa j v] at e
      exact congrArg Subtype.val (hf (show f ⟨i,u⟩=f ⟨j,v⟩ from Subtype.ext e))
    have ib (i j : W) (u : i ∈ B) (v : j ∈ B) (e : F i=F j) : i=j := by
      rw [fb i u,fb j v] at e
      exact congrArg Subtype.val (hg (show g ⟨i,u⟩=g ⟨j,v⟩ from Subtype.ext e))
    intro i j eq
    change F i = F j at eq
    have di := disjoint_left.mp sep
    have x := split i
    have rightSide := split j
    grind

theorem half_tree {n : ℕ} (hn : 3 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B : Finset W} (plan : CutPlan D o z A B)
    (w : B) (only : ∀ j, D.Adj z j → j=w.val)
    (small : HasSmallPieces D A (B.card+2))
    (size : 2*B.card ≤ n) : Embeds D G := by
  have count : A.card+B.card=n-2 := by
    rw [← card_union_of_disjoint plan.dis,plan.part,
      card_erase_of_mem (mem_erase.mpr ⟨plan.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  apply delayed hn ih pat tree host tour plan w only
  · intro S sub pos
    obtain ⟨C,u,v,k,l⟩ := small S sub pos
    have := card_le_card sub
    exact ⟨C,u,v,by omega,l⟩
  · intro S sub pos
    have := card_le_card sub
    refine ⟨S,Subset.rfl,pos,by omega,?_⟩
    intro i hi j hj
    exact ((mem_sdiff.mp hj).2 (mem_sdiff.mp hj).1).elim
#print axioms delayed
#print axioms half_tree
end SumnerLowDegree.Bridge
