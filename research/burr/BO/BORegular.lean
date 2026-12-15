import BORescue
import BORegPath
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y,A x y → ¬ A y x) {c b : ℕ}

omit [Fintype V] [DecidableRel A] in
theorem fromParts (p : Fin c → V) (pi : Function.Injective p)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (u : Fin 0 → Fin (c+1))
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (g : Fin 2 → V) (l : Fin b → V) (v : V) (gi : Function.Injective g)
    (att : ∀ z, A (g z) (p (a z)) ∧ g z ∉ univ.image p)
    (ok : Seats A (univ.image p) g w l)
    (o : Fin c) (zero : o.val=0)
    (first : A v (p o)) (fresh : v ∉ univ.image p)
    (ng : ∀ j,g j ≠ v) (nl : ∀ i,l i ≠ v) :
    ∃ f : Tree (c+1) 2 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  let P : Fin (c+1) → V := Fin.cons v p
  let G : Branch 2 0 → V := Sum.elim g Fin.elim0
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
  have dis (i : Fin (c+1)) (z : Branch 2 0) : P i ≠ G z := by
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
  refine ⟨Sum.elim root l,joinInj (joinInj pii gii dis) ok.1 ?_,?_⟩
  · intro i j
    have hi := (ok.2 j).1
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
  · subst i;exact (ok.2 j).2
  · exact Fin.elim0 i
#print axioms fromParts

include ori in
theorem regularPair (S : Finset V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, b+c-1 ≤ (inc A S x).card ∧ b+c-1 ≤ (out A S x).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (u : Fin 0 → Fin c)
    (ai : Function.Injective a) (pos : ∀ z,0<(a z).val)
    (onto : Function.Surjective w) :
    ∃ f : Tree c 2 0 b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → A (f x) (f y) := by
  obtain _|c := c
  · exact Fin.elim0 (a 0)
  let r : Fin 2 → Fin c := fun j => ⟨(a j).val-1,by have := pos j;omega⟩
  have eq : (fun j => (r j).succ) = a := by
    funext j
    apply Fin.ext
    have := pos j
    simp only [Fin.val_succ,r];omega
  have ri : Function.Injective r := fun i j e => ai (by rw [←eq];exact congrArg Fin.succ e)
  have hb : 2 ≤ b := by simpa using Fintype.card_le_of_surjective w onto
  rw [show b+(c+1)-1=b+c by omega] at deg
  obtain ⟨p,j,pi,_,path,h0,big,pick⟩ := regPath A ori S ne deg r ri hb
  let J := fun z => inc A S (p (r z)) \ univ.image p
  have js : ∀ z, J z ⊆ S := fun _ => sdiff_subset.trans (filter_subset _ _)
  obtain ⟨g,l,v,gi,att,seats,hv,ng,nl⟩ := rescue A ori S (univ.image p) _
    (c:=c) (card_image_le.trans (by simp)) (fun x hx => (deg x hx).2) J js j big pick w hb onto h0
  rw [← eq]
  exact fromParts A p pi r w u path g l v gi
    (fun z => ⟨(mem_filter.mp (mem_sdiff.mp (att z)).1).2,(mem_sdiff.mp (att z)).2⟩) seats
    ⟨0,by have := (r 0).isLt;omega⟩ rfl (mem_filter.mp (mem_sdiff.mp hv).1).2
    (mem_sdiff.mp hv).2 ng nl
#print axioms regularPair
end BurrP1.Twin.Spine.Multi
