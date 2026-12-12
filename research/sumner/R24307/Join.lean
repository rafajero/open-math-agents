import Bridge
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Bridge
open Degrees FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

/-- Two adjacent centers with outward connections to two arbitrary forests. -/
structure CutPlan (D : Digraph W) (o z : W) (A B : Finset W) : Prop where
  diff : o ≠ z
  part : A ∪ B = (univ.erase o).erase z
  dis : Disjoint A B
  arcs : ∀ i j, D.Adj i j → (i=o ∧ j=z) ∨ (i=o ∧ j ∈ A) ∨
    (i=z ∧ j ∈ B) ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)

theorem pack {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o z : W} {A B : Finset W} (plan : CutPlan D o z A B)
    (sa : A.card < n) (sb : B.card < n)
    {y r : V} (yr : G.Adj y r) {U Z : Finset V}
    (uy : ∀ x ∈ U, G.Adj y x ∧ x ≠ r) (zr : ∀ x ∈ Z, G.Adj r x)
    (sep : Disjoint U Z) (a : FitsAvailableRoom D A U.card)
    (b : FitsAvailableRoom D B Z.card) : Embeds D G := by
  classical
  obtain ⟨f,hf⟩ := pack_by_available_room ih tree tour A U sa a
  obtain ⟨g,hg⟩ := pack_by_available_room ih tree tour B Z sb b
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
      exact zr _ (g ⟨j,h⟩).property
    · rw [fa i u,fa j v]
      exact f.map_adj' (u:=⟨i,u⟩) (v:=⟨j,v⟩) e
    · rw [fb i u,fb j v]
      exact g.map_adj' (u:=⟨i,u⟩) (v:=⟨j,v⟩) e
  · have ne : y ≠ r := by rintro rfl; exact tour.1 y yr
    have yu : y ∉ U := fun h => tour.1 _ (uy _ h).1
    have ru : r ∉ U := fun h => (uy _ h).2 rfl
    have yz : y ∉ Z := fun h => (tour.2 _ _ ne).mp yr (zr _ h)
    have rz : r ∉ Z := fun h => tour.1 _ (zr _ h)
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
    have w := split j
    grind

theorem embeds {n t : ℕ} (hn : 2 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B : Finset W} (plan : CutPlan D o z A B)
    (a : FitsAvailableRoom D A (n-2)) (b : FitsAvailableRoom D B (t+1))
    (big : 4*(n-1)*t+t*t < 2*(n-1)*(n-1-1)) : Embeds D G := by
  have size : A.card+B.card=n-2 := by
    rw [← card_union_of_disjoint plan.dis,plan.part,
      card_erase_of_mem (mem_erase.mpr ⟨plan.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  obtain ⟨y,_,r,hr,U,hu,Z,hz,cu,cz,d⟩ := pools G.Adj tour univ (n-1) t
    (by rw [card_univ,host]; omega) big
  apply pack ih tree tour plan (by omega) (by omega) (mem_filter.mp hr).2 _ _ d
  · rw [cu]; exact a
  · rw [cz]; exact b
  · intro x hx
    obtain ⟨ne,h⟩ := mem_erase.mp (hu hx)
    exact ⟨(mem_filter.mp h).2,ne⟩
  · exact fun x hx => (mem_filter.mp (hz hx)).2

theorem one_fifth (N t : ℕ) (size : 5*(t+1) ≤ 2*N) :
    4*N*t+t*t < 2*N*(N-1) := by
  have p := Nat.mul_le_mul_left N size
  have q := Nat.mul_le_mul_left t size
  have r := congrArg (fun x => x*N) (Nat.sub_add_cancel (show 1 ≤ N by omega))
  grind

theorem embeds_fifth {n : ℕ} (hn : 2 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B : Finset W} (plan : CutPlan D o z A B)
    (a : FitsAvailableRoom D A (n-2))
    (size : 5*(B.card+1) ≤ n-1) : Embeds D G := by
  apply embeds (t:=2*B.card+1) hn ih pat tree host tour plan a
  · intro S sub pos
    have := card_le_card sub
    refine ⟨S,Subset.rfl,pos,by omega,?_⟩
    intro i hi j hj
    exact ((mem_sdiff.mp hj).2 (mem_sdiff.mp hj).1).elim
  · exact one_fifth _ _ (by omega)

#print axioms pack
#print axioms embeds
#print axioms one_fifth
#print axioms embeds_fifth
end SumnerLowDegree.Bridge
