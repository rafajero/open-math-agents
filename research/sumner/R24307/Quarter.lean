import Join
import Relay
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Bridge
open Degrees FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

/-- A path of three centers with outward connections to two arbitrary forests. -/
structure PathPlan (D : Digraph W) (o z w : W) (A B : Finset W) : Prop where
  diff : o ≠ z
  ow : o ≠ w
  zw : z ≠ w
  part : A ∪ B = ((univ.erase o).erase z).erase w
  dis : Disjoint A B
  arcs : ∀ i j, D.Adj i j → (i=o ∧ j=z) ∨ (i=o ∧ j ∈ A) ∨
    (i=z ∧ j=w) ∨ (i=w ∧ j ∈ B) ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)

theorem pack_path {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o z w : W} {A B : Finset W} (plan : PathPlan D o z w A B)
    (sa : A.card < n) (sb : B.card < n)
    {y r l : V} (yr : G.Adj y r) (rl : G.Adj r l) (ly : G.Adj l y) {U Z : Finset V}
    (uy : ∀ x ∈ U, G.Adj y x ∧ x ≠ r) (zr : ∀ x ∈ Z, G.Adj l x ∧ x ≠ y)
    (sep : Disjoint U Z) (a : FitsAvailableRoom D A U.card)
    (b : FitsAvailableRoom D B Z.card) : Embeds D G := by
  classical
  obtain ⟨f,hf⟩ := pack_by_available_room ih tree tour A U sa a
  obtain ⟨g,hg⟩ := pack_by_available_room ih tree tour B Z sb b
  let F (x : W) : V := if x=o then y else if x=z then r else if x=w then l else if h : x ∈ A then
    (f ⟨x,h⟩).val else if k : x ∈ B then (g ⟨x,k⟩).val else y
  have fo : F o = y := by simp [F]
  have fz : F z = r := by simp [F,plan.diff.symm]
  have fw : F w = l := by simp [F,plan.ow.symm,plan.zw.symm]
  have ext (x : W) (m : x ∈ A ∪ B) : x ≠ o ∧ x ≠ z ∧ x ≠ w := by
    rw [plan.part] at m
    simp only [mem_erase] at m
    exact ⟨m.2.2.1,m.2.1,m.1⟩
  have fa (x : W) (h : x ∈ A) : F x = (f ⟨x,h⟩).val := by
    obtain ⟨i,j,gap⟩ := ext x (mem_union_left _ h)
    simp [F,i,j,gap,h]
  have fb (x : W) (h : x ∈ B) : F x = (g ⟨x,h⟩).val := by
    obtain ⟨i,j,gap⟩ := ext x (mem_union_right _ h)
    have k : x ∉ A := fun w => disjoint_left.mp plan.dis w h
    simp [F,i,j,gap,h,k]
  refine ⟨⟨F,?_⟩,?_⟩
  · intro i j e
    rcases plan.arcs i j e with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,h⟩|⟨u,v⟩|⟨u,v⟩
    · rw [fo,fz]; exact yr
    · rw [fo,fa j h]
      exact (uy _ (f ⟨j,h⟩).property).1
    · rw [fz,fw]; exact rl
    · rw [fw,fb j h]
      exact (zr _ (g ⟨j,h⟩).property).1
    · rw [fa i u,fa j v]
      exact f.map_adj' (u:=⟨i,u⟩) (v:=⟨j,v⟩) e
    · rw [fb i u,fb j v]
      exact g.map_adj' (u:=⟨i,u⟩) (v:=⟨j,v⟩) e
  · have ne : y ≠ r := by rintro rfl; exact tour.1 y yr
    have yu : y ∉ U := fun h => tour.1 _ (uy _ h).1
    have ru : r ∉ U := fun h => (uy _ h).2 rfl
    have nl : l ≠ y := by rintro rfl; exact tour.1 _ ly
    have nr : r ≠ l := by rintro rfl; exact tour.1 _ rl
    have lu : l ∉ U := fun h => (tour.2 _ _ nl).mp ly (uy _ h).1
    have yz : y ∉ Z := fun h => (zr _ h).2 rfl
    have rz : r ∉ Z := fun h => (tour.2 _ _ nr).mp rl (zr _ h).1
    have lz : l ∉ Z := fun h => tour.1 _ (zr _ h).1
    have split (x : W) : x=o ∨ x=z ∨ x=w ∨ x ∈ A ∨ x ∈ B := by
      by_cases i : x=o
      · exact Or.inl i
      by_cases j : x=z
      · exact Or.inr (Or.inl j)
      by_cases k : x=w
      · exact Or.inr (Or.inr (Or.inl k))
      right; right; right
      apply mem_union.mp
      rw [plan.part]
      simp [i,j,k]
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
    have ww := split j
    grind (splits := 20)

theorem embeds_relay {n t : ℕ} (hn : 3 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z w : W} {A B C : Finset W} (first : CutPlan D o z A B)
    (second : PathPlan D o z w A C)
    (a : FitsAvailableRoom D A (n-2)) (b : FitsAvailableRoom D B (t+1))
    (c : FitsAvailableRoom D C (t+1)) (big : 2*t+2 ≤ n-1) : Embeds D G := by
  have size : A.card+B.card=n-2 := by
    rw [← card_union_of_disjoint first.dis,first.part,
      card_erase_of_mem (mem_erase.mpr ⟨first.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  have cs : C.card < n := by
    have sub : C ⊆ (univ.erase o) := by
      intro x hx
      have q := mem_union_right A hx
      rw [second.part] at q
      exact (mem_erase.mp (mem_erase.mp q).2).2
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_univ o),card_univ,pat] at h
    omega
  obtain ⟨y,_,p,r,hr,k⟩ := relay G.Adj tour univ (n-1) t
    (by rw [card_univ,host]; omega) big
  have e := card_erase_of_mem hr
  have yr := (mem_filter.mp hr).2
  have base : n-2 ≤ ((out G.Adj univ y).erase r).card := by omega
  rcases k with ⟨g,j⟩|⟨l,hl,rl,ly,g,j⟩
  · have u := card_le_card (show out G.Adj univ r \ out G.Adj univ y ⊆
        out G.Adj univ r \ (out G.Adj univ y).erase r from
        sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _))
    have i := card_sdiff_add_card_inter (out G.Adj univ r) ((out G.Adj univ y).erase r)
    have v := card_union_add_card_inter ((out G.Adj univ y).erase r) (out G.Adj univ r)
    rw [inter_comm] at v
    obtain ⟨U,hu,Z,hz,cu,cz,d⟩ := split_pools base
      (show t+1 ≤ (out G.Adj univ r).card by omega) (by omega)
    apply pack ih tree tour first (by omega) (by omega) yr _ _ d
    · rw [cu]; exact a
    · rw [cz]; exact b
    · intro x hx
      obtain ⟨ne,h⟩ := mem_erase.mp (hu hx)
      exact ⟨(mem_filter.mp h).2,ne⟩
    · exact fun x hx => (mem_filter.mp (hz hx)).2
  · let K := (out G.Adj univ l).erase y
    let L := (out G.Adj univ y).erase r
    have sub : out G.Adj (inc G.Adj univ y) l ⊆ K \ L := by
      intro x hx
      obtain ⟨m,lx⟩ := mem_filter.mp hx
      obtain ⟨xu,xy⟩ := mem_filter.mp m
      have ne : x ≠ y := by rintro rfl; exact tour.1 _ xy
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨xu,lx⟩⟩,
        fun h => (tour.2 _ _ ne).mp xy (mem_filter.mp (mem_erase.mp h).2).2⟩
    have u := card_le_card sub
    have i := card_sdiff_add_card_inter K L
    have v := card_union_add_card_inter L K
    rw [inter_comm] at v
    have len : L.card=(out G.Adj univ y).card-1 := e
    have high : t+1 ≤ K.card := by
      have q : K.card=(out G.Adj univ l).card-1 :=
        card_erase_of_mem (mem_filter.mpr ⟨mem_univ y,ly⟩)
      omega
    obtain ⟨U,hu,Z,hz,cu,cz,d⟩ := split_pools (show n-2 ≤ L.card from base) high (by omega)
    apply pack_path ih tree tour second (by omega) cs yr rl ly _ _ d
    · rw [cu]; exact a
    · rw [cz]; exact c
    · intro x hx
      obtain ⟨ne,h⟩ := mem_erase.mp (hu hx)
      exact ⟨(mem_filter.mp h).2,ne⟩
    · intro x hx
      obtain ⟨ne,h⟩ := mem_erase.mp (hz hx)
      exact ⟨(mem_filter.mp h).2,ne⟩

#print axioms pack_path
#print axioms embeds_relay
end SumnerLowDegree.Bridge
