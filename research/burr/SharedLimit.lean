import JointComb
namespace BurrP1.Twin.Spine.SharedLimit
open Finset
abbrev W := Fin 24

/-- The instance with a=2, g=5, four occupied positions and three common slots. -/
def A (x y : W) : Prop :=
  if x.val < 5 then
    if y.val < 5 then y.val < x.val else y.val < 9 ∧ ¬(x.val=4 ∧ y.val=5)
  else if y.val < 5 then 9 ≤ x.val ∨ (y.val=4 ∧ x.val=5)
  else if x.val < 9 then
    if y.val < 9 then (y.val < x.val ∧ ¬(x.val=8 ∧ y.val=5)) ∨ (x.val=5 ∧ y.val=8)
    else 12 ≤ y.val
  else if y.val < 9 then x.val < 12
  else y.val < x.val

instance : DecidableRel A := fun x y => by unfold A;split <;> split <;> infer_instance

def p (i : Fin 9) : W := ⟨i.val,by omega⟩
def u (z : Fin 4) : Fin 9 := ⟨5+z.val,by omega⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem tournament : ∀ x y : W, x ≠ y → (A x y ↔ ¬A y x) := by decide

theorem blocked :
    (∀ i : Fin 9, 23 ≤ 2*(inc A univ (p i)).card+i.val) ∧
    (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
    (∀ z, inc A univ (p (u z)) \ univ.image p = {9,10,11}) := by decide

theorem noExtension (g : Fin 4 → W) (inj : Function.Injective (Sum.elim p g))
    (arcs : ∀ z, A (g z) (p (u z))) : False := by
  have sub : univ.image g ⊆ ({9,10,11} : Finset W) := by
    intro x h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    rw [← blocked.2.2 z]
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arcs z⟩,?_⟩
    intro e
    obtain ⟨i,_,v⟩ := mem_image.mp e
    have bad : Sum.inl i = (Sum.inr z : Fin 9 ⊕ Fin 4) := inj v
    contradiction
  have gi : Function.Injective g := fun i j h =>
    Sum.inr.inj (inj (a₁:=Sum.inr i) (a₂:=Sum.inr j) h)
  have := card_le_card sub
  rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin] at this
  exact (by decide : ¬ 4 ≤ ({9,10,11} : Finset W).card) this

def q (i : Fin 9) : W := ⟨9+i.val,by omega⟩
def r (z : Fin 4) : W := ⟨18+z.val,by omega⟩
theorem moved : Function.Injective (Sum.elim q r) ∧
    (∀ i j, i.val+1=j.val → A (q j) (q i)) ∧ (∀ z, A (r z) (q (u z))) := by
  refine ⟨?_,by decide,by decide⟩
  rintro (i|i) (j|j) e <;> simp only [Sum.elim_inl,Sum.elim_inr,q,r,Fin.mk.injEq] at e <;>
    first | solve | omega | apply congrArg;exact Fin.ext (by omega)
#print axioms tournament
#print axioms blocked
#print axioms noExtension
#print axioms moved
end BurrP1.Twin.Spine.SharedLimit
