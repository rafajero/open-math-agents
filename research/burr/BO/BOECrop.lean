import BOEOuter
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t b d m : ℕ}

/-- An unused initial vertex may be treated as a direct leaf of the next
    vertex. Neither the target order nor the set of active parents changes. -/
def Shifted (a : Fin t → Fin c) (u : Fin d → Fin c) : Prop :=
  (∀ z, 0 < (a z).val) ∧ (∀ z, 0 < (u z).val) ∧
  ∀ z, (univ.filter fun w => (a z).val ≤ (a w).val).card + (a z).val ≤ allowance t+1

theorem shiftedDistinct (a : Fin t → Fin c) (u : Fin d → Fin c) (sparse : Function.Injective a)
    (span : ∀ z, 1 ≤ (a z).val ∧ (a z).val ≤ allowance t)
    (away : ∀ z, 0 < (u z).val) : Shifted a u := by
  refine ⟨fun z => (span z).1,away,fun z => ?_⟩
  let S := univ.filter fun w => (a z).val ≤ (a w).val
  have sub : S.image (Fin.val ∘ a) ⊆ Ico (a z).val (allowance t+1) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨(mem_filter.mp hw).2,Nat.lt_succ_of_le (span w).2⟩
  have := card_le_card sub
  rw [card_image_of_injective _ (Fin.val_injective.comp sparse),Nat.card_Ico] at this
  have := (span z).2
  change S.card + _ ≤ _
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem prepend (F : Finset V) (a : Fin t → Fin c) (u : Fin (d+1) → Fin c)
    (start : (u 0).val = 0) (ok : Chosen A F a u) :
    Chosen A F (fun z => (a z).succ) (fun z : Fin d => (u z.succ).succ) := by
  obtain ⟨p,g,pi,gi,dis,path,att,active⟩ := ok
  let P : Fin (c+1) → V := Fin.cons (g (.inr 0)) p
  let G : Branch t d → Branch t (d+1) := Sum.map id Fin.succ
  have ge : Function.Injective G := by
    rintro (i|i) (j|j) h <;> simp [G] at h ⊢ <;> assumption
  have nz (z : Branch t d) : Sum.inr 0 ≠ G z := by cases z <;> simp [G,Ne.symm (Fin.succ_ne_zero _)]
  refine ⟨P,g ∘ G,?_,gi.comp ge,?_,?_,?_,fun z => active z⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [P]
    · exact fun h => (dis _ _ h.symm).elim
    · exact fun h => (dis _ _ h).elim
    exact fun h => pi h
  · intro i z
    cases i using Fin.cases with
    | zero => exact fun e => nz z (gi e)
    | succ i => simpa [P] using dis i (G z)
  · intro i j e
    cases j using Fin.cases with
    | zero => simp at e
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have zj : j=u 0 := Fin.ext (by simp at e;omega)
        rw [zj]
        simpa [P] using att (.inr 0)
      | succ i => simpa [P] using path i j (by simp at e;omega)
  rintro (z|z)
  · simpa [P,G] using att (.inl z)
  simpa [P,G] using att (.inr z.succ)

include ori in
theorem outerShift (Z F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (hc : 0<c) (ht : 0<t) (early : Shifted a u) (sz : m+2=c+t+d+b)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+d+c-1 ∧
      (out A univ x).card ≤ b+d+c-1 + (t-1)/2)
    (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (bad : ¬ Density.colours A Z (2*m+1))
    {n : ℕ} (pal : Density.colours A F n) (short : c-2+n≤2*m+1) : Chosen A F a u := by
  obtain _|c := c
  · omega
  have big := early.1 ⟨0,ht⟩
  have hc' : 0<c := by omega
  let a' (z : Fin t) : Fin c := ⟨(a z).val-1,by omega⟩
  let u' (z : Fin d) : Fin c := ⟨(u z).val-1,by omega⟩
  let v : Fin (d+1) → Fin c := Fin.cons ⟨0,hc'⟩ u'
  have gates : Gates a' := by
    intro z
    have e : (univ.filter fun w => (a' z).val ≤ (a' w).val) =
        univ.filter fun w => (a z).val ≤ (a w).val := by
      ext w
      simp only [mem_filter,mem_univ,true_and,a']
      have := early.1 z
      have := early.1 w
      omega
    rw [e]
    have := early.2.2 z
    have := early.1 z
    dsimp only [a']
    omega
  have ch : b+(d+1)+c-1=b+d+(c+1)-1 := by omega
  have path := route A ori Z F hc' ht (d:=d+1) (b:=b) (m:=m)
    (by omega) (by rw [ch];exact thin) bad pal (by omega)
  have ok := assign A ori Z F a' v gates (m:=m) (by omega) high path
  have ext := prepend A F a' v (by simp [v]) ok
  have ea : (fun z => (a' z).succ)=a := by
    funext z
    apply Fin.ext
    have := early.1 z
    dsimp only [a',Fin.val_succ]
    omega
  have eu : (fun z : Fin d => (v z.succ).succ)=u := by
    funext z
    apply Fin.ext
    have := early.2.1 z
    simp [v,u']
    omega
  rw [ea,eu] at ext
  exact ext

#print axioms shiftedDistinct
#print axioms prepend
#print axioms outerShift
end BurrP1.Twin.Spine.Multi
