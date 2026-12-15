import BOEFan
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c b m : ℕ}
set_option maxHeartbeats 2500000

include ori in
theorem fanPath (S : Finset V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, b+c ≤ (inc A S x).card)
    (up : ∀ x ∈ S, (out A univ x).card ≤ b+c)
    (a : Fin 2 → Fin (c+1)) (ai : Function.Injective a) (hc : 2≤c) (hb : 2≤b)
    (i : Fin 2) (zero : (a i).val=0) :
    ∃ (p : Fin (c+1) → V) (g : Fin 2 → V),
      Function.Injective p ∧ Function.Injective g ∧
      (∀ j, p j ∈ S) ∧ (∀ j l,j.val+1=l.val → A (p j) (p l)) ∧
      (∀ z, A (g z) (p (a z)) ∧ g z ∉ univ.image p) ∧
      ∀ z, g z ∈ S ∧ ∃ w ∈ univ.image p, ¬ A (g z) w := by
  let j : Fin 2 := if i=0 then 1 else 0
  have ji : j≠i := by unfold j;split <;> omega
  have dj := ai.ne ji
  let r : Fin c := ⟨(a j).val-1,by omega⟩
  have er : a j = r.succ := Fin.ext (by simp only [Fin.val_succ,r];omega)
  obtain ⟨q,qi,qs,qe⟩ := regSequence A (n:=c) S ne
    (fun x hx => (Nat.le_add_left _ _).trans (deg x hx))
  let B := univ.image q
  have mem (l) : q l ∈ B := mem_image_of_mem _ (mem_univ _)
  have bs : B ⊆ S := image_subset_iff.mpr (fun l _ => qs l)
  have len : B.card = c := by rw [show B=univ.image q from rfl,
    card_image_of_injective _ qi,card_univ,Fintype.card_fin]
  let o : Fin c := ⟨0,by omega⟩
  obtain ⟨x,xs,xu,y,ys,z,zs,yz,yx,zv,noy,noz⟩ :=
    fan A ori S B bs len hc hb deg up _ _ (mem o) (mem r)
  let p : Fin (c+1) → V := Fin.cons x q
  let g := fun k : Fin 2 => if k=i then y else z
  have gi : Function.Injective g := by
    intro k l eq
    unfold g at eq
    split_ifs at eq <;> first | omega | exact (yz eq).elim | exact (yz eq.symm).elim
  have sep (l) : x ≠ q l := fun e => (mem_sdiff.mp xs).2 (e.symm ▸ mem l)
  have image : univ.image p = insert x B := by
    ext w
    constructor
    · intro h
      obtain ⟨l,_,rfl⟩ := mem_image.mp h
      cases l using Fin.cases with
      | zero => simp [p]
      | succ l => rw [show p l.succ=q l by simp [p]];exact mem_insert_of_mem (mem l)
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [p]⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨l.succ,mem_univ _,by simp [p]⟩
  refine ⟨p,g,?_,gi,?_,?_,?_,?_⟩
  · intro l k
    cases l using Fin.cases <;> cases k using Fin.cases <;> simp [p]
    · exact fun h => (sep _ h).elim
    · exact fun h => (sep _ h.symm).elim
    exact fun h => qi h
  · intro k
    cases k using Fin.cases with
    | zero => simpa [p] using (mem_sdiff.mp xs).1
    | succ l => simpa [p] using qs l
  · intro l k e
    cases k using Fin.cases with
    | zero => simp at e
    | succ k =>
      cases l using Fin.cases with
      | zero =>
        rw [show k=o from Fin.ext (by simp at e;unfold o;omega)]
        simpa [p] using xu
      | succ l => simpa [p] using qe l k (by simp at e;omega)
  · intro k
    rw [image]
    by_cases h : k=i
    · subst k
      have a0 : a i = 0 := Fin.ext zero
      simpa [g,p,a0] using And.intro yx (mem_sdiff.mp ys).2
    have jk : k=j := by omega
    subst k
    simpa [g,p,ji,er] using And.intro zv (mem_sdiff.mp zs).2
  intro k
  rw [image]
  unfold g
  split
  · obtain ⟨w,m,n⟩ := noy
    exact ⟨(mem_sdiff.mp ys).1,w,mem_insert_of_mem m,n⟩
  exact ⟨(mem_sdiff.mp zs).1,noz⟩

#print axioms fanPath
end BurrP1.Twin.Spine.Multi
