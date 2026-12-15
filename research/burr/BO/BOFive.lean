import BOFiveInner
/- BO. Adapt the reconstruction from BORegular.fromParts to t parents.
   Place their private leaves before restoring the free initial vertex. -/
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b : ℕ}
set_option maxHeartbeats 2600000

theorem restoreLate (F : Finset V) (a : Fin t → Fin c) (w : Fin b → Fin t)
    (u : Fin 0 → Fin (c+1)) (hc : 0<c) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) t F) (ok : Ready A F b a hc) :
    ∃ f : Tree (c+1) t 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  obtain ⟨p,g,pi,gi,disjoint,path,targets,gF,many⟩ := ok
  let o : Fin c := ⟨0,hc⟩
  have zero : o.val=0 := rfl
  have att (z) : A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
    refine ⟨targets z,?_⟩
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact disjoint i z eq
  have size : (univ.image p ∪ univ.image g).card ≤ c+t+0 := by
    have := card_union_le (univ.image p) (univ.image g)
    have ga : (univ.image g).card ≤ t := card_image_le.trans (by simp)
    have pa : (univ.image p).card ≤ c := card_image_le.trans (by simp)
    omega
  obtain ⟨l,li,la⟩ := privateLeaves A (d:=0) (c:=c) exp size g gi gF
    (fun z => mem_union_right _ (mem_image_of_mem _ (mem_univ z))) w onto
  have room : (univ.image g ∪ univ.image l).card < (inc A univ (p o) \ univ.image p).card := by
    have := card_union_le (univ.image g) (univ.image l)
    have ga : (univ.image g).card ≤ t := card_image_le.trans (by simp)
    have lb : (univ.image l).card ≤ b := card_image_le.trans (by simp)
    unfold o
    omega
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp hv
  have first := (mem_filter.mp mem).2
  have ng (j) : g j ≠ v := fun h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩))
  have nl (j) : l j ≠ v := fun h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩))
  let P : Fin (c+1) → V := Fin.cons v p
  let G : Branch t 0 → V := Sum.elim g Fin.elim0
  have pii : Function.Injective P := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [P]
    · intro e;exfalso;exact fresh (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)
    · intro e;exfalso;exact fresh (mem_image.mpr ⟨_,mem_univ _,e⟩)
    exact fun e => pi e
  have gii : Function.Injective G := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (gi h)
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 j
  have dis (i : Fin (c+1)) (z : Branch t 0) : P i ≠ G z := by
    rcases z with z|z
    · cases i using Fin.cases with
      | zero => simpa [P,G] using (ng z).symm
      | succ i =>
        simp only [P,G,Fin.cons_succ,Sum.elim_inl]
        exact fun e => (att z).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)
    exact Fin.elim0 z
  have edges (i j : Fin (c+1)) (eq : i.val+1=j.val) : A (P i) (P j) := by
    cases j using Fin.cases with
    | zero => simp at eq
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        rw [show j=o from Fin.ext (by simp at eq;omega)]
        simpa [P] using first
      | succ i => simpa [P] using path i j (by simp at eq;omega)
  let root := Sum.elim P G
  refine ⟨Sum.elim root l,joinInj (joinInj pii gii dis) li ?_,?_⟩
  · intro i j
    have hi := (la j).1
    rcases i with i|(z|z)
    · cases i using Fin.cases with
      | zero => simpa [root,P] using (nl j).symm
      | succ i =>
        simp only [root,P,Fin.cons_succ,Sum.elim_inl]
        exact fun e => hi (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
    · exact fun e => hi (mem_union_right _ (mem_image.mpr ⟨z,mem_univ _,e⟩))
    exact Fin.elim0 z
  rintro ((i|(i|i))|i) ((j|(j|j))|j) h <;> simp only [Edge] at h
  · exact edges i j h
  · subst j;simpa [root,G,P] using (att i).1
  · subst i;exact (la j).2
  · exact Fin.elim0 i
#print axioms restoreLate

include ori in
theorem five (a : Fin t → Fin c) (w : Fin b → Fin t)
    (u : Fin 0 → Fin (c+1)) (hc : 0<c) (ht : 0<t)
    (ai : Function.Injective a) (pos : ∀ z,(a z).val < allowance t+2)
    (onto : Function.Surjective w)
    (chi : ((2*(c+t+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f : Tree (c+1) t 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  let m := c+t+b-1
  have sz : m+2=c+t+b+1 := by unfold m;omega
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  apply restoreLate A F a w u hc onto exp
  by_cases pal : Density.colours A F (c+2*(t+b))
  · rw [show 2*(c+t+b+1)-2=2*m+2 by omega] at chi
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*m+1) (by omega) chi
    apply late A ori Z F a hc ht ai pos sz thin _ bad pal (by omega)
    intro x hx
    obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
    have eq : 2*m+1 ≤ (inc A Z x).card+(out A Z x).card := deg x xZ
    have := (thin x xF).2
    have := liftOut A x Z
    have eq' : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
    omega
  exact lateInside A ori F a hc (fun z => by have := pos z;unfold allowance at this;omega) pal
#print axioms five
end BurrP1.Twin.Spine.Multi
