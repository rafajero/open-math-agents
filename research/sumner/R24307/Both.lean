import Half
import Joint
import Join
import ComponentPacking
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Bridge
open Degrees FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

structure BothPlan (D : Digraph W) (o z : W) (A B C : Finset W) : Prop where
  diff : o ≠ z
  part : A ∪ B ∪ C = (univ.erase o).erase z
  dis : Disjoint A B
  apart : Disjoint (A ∪ B) C
  arcs : ∀ i j, D.Adj i j → (i=o ∧ j=z) ∨ (i=o ∧ j ∈ A) ∨
    (i=z ∧ j ∈ B) ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨
    (i ∈ C ∧ j=z) ∨ (i=z ∧ j ∈ C) ∨ (i ∈ C ∧ j ∈ C)

/-- The side B is embedded first; the center z is selected afterwards. -/
theorem both_screened {n k l m : ℕ} (hn : m+2 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B C : Finset W} (plan : BothPlan D o z A B C)
    (loss : (univ.filter fun x => (inc G.Adj univ x).card < k+1 ∨
        (out G.Adj univ x).card < l).card ≤ 2*m)
    (w : B) (only : ∀ j ∈ B, D.Adj z j → j=w.val)
    (E : Finset W) (es : E ⊆ C)
    (separate : ∀ i ∈ E, ∀ j ∈ C \ E, ¬D.Adj i j ∧ ¬D.Adj j i)
    (arrive : ∀ i ∈ C, D.Adj i z → i ∈ E)
    (leave : ∀ i ∈ C, D.Adj z i → i ∉ E)
    (c : FitsAvailableRoom D E k) (d : FitsAvailableRoom D (C \ E) l) (a : FitsAvailableRoom D A (n-2-m-C.card))
    (b : FitsAvailableRoom D B (n-2-m-((k*(k+1)+l*(l+1))/2))) : Embeds D G := by
  classical
  have size : A.card+B.card+C.card=n-2 := by
    rw [← card_union_of_disjoint plan.dis,← card_union_of_disjoint plan.apart,plan.part,
      card_erase_of_mem (mem_erase.mpr ⟨plan.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  let bad := univ.filter fun x => (inc G.Adj univ x).card < k+1 ∨
        (out G.Adj univ x).card < l
  have cap : bad.card ≤ 2*m := loss
  have free : 2*(n-1-m) ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,host]
    omega
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq free
  obtain ⟨y,_,P,py,cp,M,hm,cm,dis,hit⟩ := half G.Adj tour L (n-1-m) lc (by omega)
  have safe (x : V) (hx : x ∈ P) : x ∉ bad := (mem_sdiff.mp (ls (mem_filter.mp (py hx)).1)).2
  have avail (x : V) (hx : x ∈ P) : k ≤ (inc G.Adj (univ.erase y) x).card := by
    have e : inc G.Adj (univ.erase y) x = (inc G.Adj univ x).erase y := by
      ext i
      simp [inc]
    have m : y ∈ inc G.Adj univ x := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (py hx)).2⟩
    rw [e,card_erase_of_mem m]
    have : k+1 ≤ (inc G.Adj univ x).card := le_of_not_gt fun e =>
      safe x hx (mem_filter.mpr ⟨mem_univ _,Or.inl e⟩)
    omega
  have other (x : V) (hx : x ∈ P) : l ≤ (out G.Adj (univ.erase y) x).card := by
    have yx := (mem_filter.mp (py hx)).2
    have no := (tour.2 y x (by rintro rfl; exact tour.1 _ yx)).mp yx
    have low : l ≤ (out G.Adj univ x).card := le_of_not_gt fun e =>
      safe x hx (mem_filter.mpr ⟨mem_univ _,Or.inr e⟩)
    apply le_trans low
    apply card_le_card
    intro a ha
    obtain ⟨m,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact no e,m⟩,e⟩
  obtain ⟨H,hh,hc,allP⟩ := joint G.Adj tour _ P k l avail other
  have room : M.card ≤ (M \ H).card+H.card := card_le_card_sdiff_add_card
  obtain ⟨Z,zq,cz⟩ := exists_subset_card_eq (show n-2-m-((k*(k+1)+l*(l+1))/2) ≤ (M \ H).card by omega)
  have zm : Z ⊆ M := zq.trans sdiff_subset
  have hz := zm.trans hm
  obtain ⟨g,hg⟩ := pack_by_available_room ih tree tour B Z (by omega) (by rw [cz]; exact b)
  obtain ⟨r,hr,rg⟩ := hit _ (zm (g w).property)
  have yr := (mem_filter.mp (py hr)).2
  obtain ⟨I,it,ic⟩ := exists_subset_card_eq (allP r hr).1
  obtain ⟨O,ot,oc⟩ := exists_subset_card_eq (allP r hr).2
  have ec := card_le_card es
  have dc := card_le_card (show C \ E ⊆ C from sdiff_subset)
  obtain ⟨v,hv⟩ := pack_by_available_room ih tree tour E I (by omega) (by rw [ic]; exact c)
  obtain ⟨u,hu⟩ := pack_by_available_room ih tree tour (C \ E) O (by omega) (by rw [oc]; exact d)
  let val : C → V := fun x => if m : x.val ∈ E then (v ⟨x.val,m⟩).val
      else (u ⟨x.val,mem_sdiff.mpr ⟨x.property,m⟩⟩).val
  have incoming (x : C) (m : x.val ∈ E) : G.Adj (val x) r := by
    simp only [val,dif_pos m]
    exact (mem_filter.mp (it (v ⟨x.val,m⟩).property)).2
  have outgoing (x : C) (m : x.val ∉ E) : G.Adj r (val x) := by
    simp only [val,dif_neg m]
    exact (mem_filter.mp (ot (u ⟨x.val,mem_sdiff.mpr ⟨x.property,m⟩⟩).property)).2
  have conflict (x y : C) (a : x.val ∈ E) (b : y.val ∉ E) (eq : val x=val y) : False := by
    have e := incoming x a
    have ne : val x ≠ r := fun h => tour.1 _ (h ▸ e)
    exact (tour.2 _ _ ne).mp e (eq.symm ▸ outgoing y b)
  have vi : Function.Injective val := by
    intro x y h
    by_cases e : x.val ∈ E <;> by_cases m : y.val ∈ E
    · simp only [val,dif_pos e,dif_pos m] at h
      exact Subtype.ext (congrArg (fun x : E => x.val) (hv (show v ⟨x.val,e⟩=v ⟨y.val,m⟩ from Subtype.ext h)))
    · exact (conflict x y e m h).elim
    · exact (conflict y x m e h.symm).elim
    · simp only [val,dif_neg e,dif_neg m] at h
      apply Subtype.ext
      exact congrArg (fun x : ↥(C \ E) => x.val) (hu (show u ⟨x.val,mem_sdiff.mpr ⟨x.property,e⟩⟩ =
        u ⟨y.val,mem_sdiff.mpr ⟨y.property,m⟩⟩ from Subtype.ext h))
  have arcs (x y : C) (h : D.Adj x.val y.val) : G.Adj (val x) (val y) := by
    by_cases e : x.val ∈ E <;> by_cases m : y.val ∈ E
    · simp only [val,dif_pos e,dif_pos m]
      exact v.map_adj' (u:=⟨x.val,e⟩) (v:=⟨y.val,m⟩) h
    · exact ((separate _ e _ (mem_sdiff.mpr ⟨y.property,m⟩)).1 h).elim
    · exact ((separate _ m _ (mem_sdiff.mpr ⟨x.property,e⟩)).2 h).elim
    · simp only [val,dif_neg e,dif_neg m]
      exact u.map_adj' (u:=⟨x.val,mem_sdiff.mpr ⟨x.property,e⟩⟩)
        (v:=⟨y.val,mem_sdiff.mpr ⟨y.property,m⟩⟩) h
  let J := univ.image val
  have jc : J.card=C.card := by simp [J,card_image_of_injective _ vi]
  have js (x : V) (h : x ∈ J) : x ∈ P ∪ H := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    by_cases e : i.val ∈ E
    · simp only [val,dif_pos e]
      exact (mem_filter.mp (it (v ⟨i.val,e⟩).property)).1
    · simp only [val,dif_neg e]
      exact (mem_filter.mp (ot (u ⟨i.val,mem_sdiff.mpr ⟨i.property,e⟩⟩).property)).1
  have zj : Disjoint Z J := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp (js x hy) with u|u
    · exact disjoint_left.mp dis u (zm hx)
    · exact (mem_sdiff.mp (zq hx)).2 u
  have room2 : (P.erase r).card ≤ (P.erase r \ J).card + J.card := card_le_card_sdiff_add_card
  rw [card_erase_of_mem hr,cp] at room2
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show n-2-m-C.card ≤ (P.erase r \ J).card by omega)
  have up : U ⊆ P.erase r := us.trans sdiff_subset
  have sep : Disjoint U Z := dis.mono (up.trans (erase_subset _ _)) zm
  have uj : Disjoint U J := sdiff_disjoint.mono_left us
  have uy (x : V) (hx : x ∈ U) : G.Adj y x ∧ x ≠ r :=
    ⟨(mem_filter.mp (py (mem_erase.mp (up hx)).2)).2,(mem_erase.mp (up hx)).1⟩
  obtain ⟨f,hf⟩ := pack_by_available_room ih tree tour A U (by omega) (by rw [uc]; exact a)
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
    rcases plan.arcs i j e with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨u,m⟩|⟨u,m⟩|⟨u,rfl⟩|⟨rfl,u⟩|⟨u,m⟩
    · rw [fo,fz]; exact yr
    · rw [fo,fa j h]
      exact (uy _ (f ⟨j,h⟩).property).1
    · rw [fz,fb j h]
      have e : (⟨j,h⟩ : B) = w := Subtype.ext (only j h e)
      rw [e]; exact rg
    · rw [fa i u,fa j m]
      exact f.map_adj' (u:=⟨i,u⟩) (v:=⟨j,m⟩) e
    · rw [fb i u,fb j m]
      exact g.map_adj' (u:=⟨i,u⟩) (v:=⟨j,m⟩) e
    · rw [fc i u,fz]
      exact incoming ⟨i,u⟩ (arrive i u e)
    · rw [fz,fc j u]
      exact outgoing ⟨j,u⟩ (leave j u e)
    · rw [fc i u,fc j m]
      exact arcs ⟨i,u⟩ ⟨j,m⟩ e
  · have ne : y ≠ r := by rintro rfl; exact tour.1 y yr
    have yu : y ∉ U := fun h => tour.1 _ (uy _ h).1
    have ru : r ∉ U := fun h => (uy _ h).2 rfl
    have yz : y ∉ Z := fun h => (mem_erase.mp (hz h)).1 rfl
    have rz : r ∉ Z := disjoint_left.mp (dis.mono_right zm) hr
    have rj : r ∉ J := by
      intro h
      obtain ⟨x,_,e⟩ := mem_image.mp h
      by_cases m : x.val ∈ E
      · exact tour.1 r (e ▸ incoming x m)
      · exact tour.1 r (e ▸ outgoing x m)
    have yj : y ∉ J := by
      intro h
      rcases mem_union.mp (js y h) with m|m
      · exact tour.1 _ (mem_filter.mp (py m)).2
      · exact (mem_erase.mp (hh m)).1 rfl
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


#print axioms both_screened
end SumnerLowDegree.Bridge
