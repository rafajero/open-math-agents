import AXHigh
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
/-- Freeing the bottom position gives one extra choice well above
    the pivot. The positive cut does not need even that exception. -/
theorem surplus (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (budget : c+d=m+2) (b : Frame A f r p w) (hr : 4≤r.val)
    (o i : Fin c) (oz : o.val=0) (hi : r.val+2≤ i.val) :
    d+1≤(inc A univ (p i) \ (insert w (univ.image p)).erase (p o)).card := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  by_cases pos : 0<q
  · have ct := ArmFree.poolCount ori b i q
    rw [if_neg (show i≠r by omega)] at ct
    have := ArmFree.ranks b cut
    have := discount b i q
    have := b.cap i
    have := cert.2 pos
    exact le_trans (by omega : d+1≤(inc A univ (p i) \ insert w (univ.image p)).card)
      (card_le_card (sdiff_subset_sdiff Subset.rfl (erase_subset _ _)))
  let B := insert w (univ.image p)
  let I := inc A univ (p i)
  let j : Fin c := ⟨i.val-1,by omega⟩
  have ij : j.val+1=i.val := by dsimp [j];omega
  have pi : Function.Injective p := Function.Injective.of_comp b.base.inj
  have elem (v : Fin c) : p v∈B := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have h1 := card_erase_add_one (elem o)
  have h2 := card_erase_add_one (show p i∈B.erase (p o) from
    mem_erase.mpr ⟨fun e => by have := pi e;omega,elem i⟩)
  have h3 := card_erase_add_one (show p j∈(B.erase (p o)).erase (p i) from
    mem_erase.mpr ⟨fun e => by have := pi e;omega,
      mem_erase.mpr ⟨fun e => by have := pi e;omega,elem j⟩⟩)
  have incl : I ∩ B.erase (p o) ⊆ ((B.erase (p o)).erase (p i)).erase (p j) := by
    intro v hv
    obtain ⟨h,u⟩ := mem_inter.mp hv
    have e := (mem_filter.mp h).2
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e (b.path _ _ ij),
      mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,u⟩⟩
  have := card_le_card incl
  have := card_sdiff_add_card_inter I (B.erase (p o))
  have cap : B.card≤c+1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (by simp : (univ : Finset (Fin c)).card≤c)) _)
  have le : (inc A (pool f q) (p i)).card ≤ I.card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have := cert.1.1.1
  change d+1≤(I \ B.erase (p o)).card
  omega
#print axioms surplus
end BurrP1.Twin.Spine.Side
