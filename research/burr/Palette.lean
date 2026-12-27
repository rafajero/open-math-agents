import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/- Rafael Jerônimo de Lima e Silva and Codex, Burr REC11.
   A tight witness charges distinct blocked colors. The coverage of all
   excluded centers by tight witnesses is a separate combinatorial step. -/
namespace BurrFive.Rec11.Palette
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]

theorem duplicateBound (W : Finset V) (f : V → C) (D : Finset C)
    (twice : ∀ c ∈ D, ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ f x = c ∧ f y = c) :
    D.card + (W.image f).card ≤ W.card := by
  induction W using Finset.induction_on generalizing D with
  | empty =>
    have h : D = ∅ := eq_empty_of_forall_notMem fun c hc => by
      obtain ⟨x,hx,_⟩ := twice c hc
      exact notMem_empty x hx
    simp [h]
  | @insert a W ha ih =>
    have h : ∀ c ∈ D.erase (f a), ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ f x = c ∧ f y = c := by
      intro c hc
      obtain ⟨ne,mem⟩ := mem_erase.mp hc
      obtain ⟨x,hx,y,hy,d,fx,fy⟩ := twice c mem
      exact ⟨x,(mem_insert.mp hx).resolve_left (fun e => ne (fx.symm.trans (congrArg f e))),
             y,(mem_insert.mp hy).resolve_left (fun e => ne (fy.symm.trans (congrArg f e))),
             d,fx,fy⟩
    have b := ih _ h
    rw [image_insert,card_insert_of_notMem ha]
    by_cases hd : f a ∈ D
    · obtain ⟨x,hx,y,hy,d,fx,fy⟩ := twice _ hd
      have m : f a ∈ W.image f := by
        rcases mem_insert.mp hx with hxa|hxw
        · exact mem_image.mpr ⟨y,(mem_insert.mp hy).resolve_left
            (fun hya => d (hxa.trans hya.symm)),fy⟩
        · exact mem_image.mpr ⟨x,hxw,fx⟩
      rw [insert_eq_of_mem m]
      rw [card_erase_of_mem hd] at b
      omega
    · rw [erase_eq_of_notMem hd] at b
      have c := card_insert_le (f a) (W.image f)
      omega

omit [DecidableEq V] in
theorem blockedPalette (D A : Finset C) {k r e t y : ℕ}
    (degree : A.card + y + t + r = k + e) :
    (A ∪ D).card < k ↔ (D \ A).card + e < r + t + y := by
  have h := card_sdiff_add_card_eq_card (show A ⊆ A ∪ D from subset_union_left)
  have d : (A ∪ D) \ A = D \ A := by
    ext x
    simp only [mem_sdiff, mem_union]
    grind
  rw [d] at h
  omega

end BurrFive.Rec11.Palette
