import Mathlib.Data.Finset.Card
open Finset
namespace BurrRotation
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A] (S : Finset V)
def outN (x : V) := S.filter (A x)
def inN (y : V) := S.filter fun x => A x y
def Ready (r s : ℕ) (x y : V) :=
  A x y ∧ r ≤ ((outN A S x).erase y).card ∧ s ≤ ((inN A S y).erase x).card ∧
  r+s ≤ (((outN A S x).erase y) ∪ ((inN A S y).erase x)).card
theorem rotate {r s : ℕ} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (e : A x y)
    (deg : ∀ z ∈ S, 2*(r+s)+1 ≤ (outN A S z).card + (inN A S z).card)
    (l : r ≤ ((outN A S x).erase y).card) (h : s ≤ ((inN A S y).erase x).card)
    (bad : (((outN A S x).erase y) ∪ ((inN A S y).erase x)).card < r+s) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ (Ready A S r s z y ∨ Ready A S r s x z) := by
  have t := card_union_add_card_inter ((outN A S x).erase y) ((inN A S y).erase x)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (((outN A S x).erase y) ∩ ((inN A S y).erase x)).card by omega)
  obtain ⟨hl,hr⟩ := mem_inter.mp hz
  obtain ⟨ny,oz⟩ := mem_erase.mp hl
  obtain ⟨nx,iz⟩ := mem_erase.mp hr
  obtain ⟨zs,xz⟩ := mem_filter.mp oz
  have zy := (mem_filter.mp iz).2
  refine ⟨z,zs,nx,ny,?_⟩
  have d := deg z zs
  by_cases g : r+s < (outN A S z).card
  · have p : r+s ≤ ((outN A S z).erase y).card := by
      rw [card_erase_of_mem (show y ∈ outN A S z from mem_filter.mpr ⟨hy,zy⟩)]
      omega
    rw [card_erase_of_mem (show x ∈ inN A S y from mem_filter.mpr ⟨hx,e⟩)] at h
    refine Or.inl ⟨zy,by omega,?_,p.trans (card_le_card subset_union_left)⟩
    rwa [card_erase_of_mem iz]
  · have p : r+s ≤ ((inN A S z).erase x).card := by
      rw [card_erase_of_mem (show x ∈ inN A S z from mem_filter.mpr ⟨hx,xz⟩)]
      omega
    rw [card_erase_of_mem (show y ∈ outN A S x from mem_filter.mpr ⟨hy,e⟩)] at l
    refine Or.inr ⟨xz,?_,by omega,p.trans (card_le_card subset_union_right)⟩
    rwa [card_erase_of_mem oz]
end BurrRotation
#print axioms BurrRotation.rotate
