import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Tauto
/- Rafael Jerônimo de Lima e Silva and Codex. Burr REC11.
   A local certificate for choosing movable positions after coloring.
   Context: the outward branch of Burr's conjecture, reduction #290001
   by @zxcipo753. The balance identity is restated from REC10.
   mobileSlots assumes witness sets and a repeat budget. It does not
   construct a global coloring or prove the conjecture. tailCost checks
   only the arithmetic of a disjoint charging argument. -/
namespace BurrFive.Rec11
open Finset
variable {V C I : Type} [DecidableEq V] [DecidableEq C]

def repeatCount (W : Finset V) (f : V → C) : ℕ :=
  W.card - (W.image f).card

omit [DecidableEq V] in
theorem balance (W : Finset V) (f g : V → C) :
    repeatCount W f + (W.image f \ W.image g).card =
    repeatCount W g + (W.image g \ W.image f).card := by
  have a := card_sdiff_add_card_inter (W.image f) (W.image g)
  have b := card_sdiff_add_card_inter (W.image g) (W.image f)
  rw [inter_comm] at b
  have u : (W.image f).card ≤ W.card := card_image_le
  have v : (W.image g).card ≤ W.card := card_image_le
  unfold repeatCount
  omega

def saved (W R : Finset V) (f : V → C) : Finset C :=
  W.image f \ (W \ R).image f

theorem freezeBalance (W R : Finset V) (f : V → C) :
    repeatCount W f + (saved W R f).card =
      repeatCount (W \ R) f + (W ∩ R).card := by
  have sub : (W \ R).image f ⊆ W.image f := image_mono f sdiff_subset
  have a := card_sdiff_add_card_eq_card sub
  have b := card_sdiff_add_card_inter W R
  have h : (W.image f).card ≤ W.card := card_image_le
  have i : ((W \ R).image f).card ≤ (W \ R).card := card_image_le
  unfold repeatCount saved
  omega

theorem survives (W R : Finset V) (f g : V → C)
    (agree : ∀ x ∈ W, x ∉ R → f x = g x) :
    repeatCount W f + (saved W R f).card ≤
      repeatCount W g + (W ∩ R).card := by
  have eq : (W \ R).image f = (W \ R).image g :=
    image_congr fun x hx => agree x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have h := freezeBalance W R f
  have t := freezeBalance W R g
  unfold repeatCount at h t ⊢
  rw [eq] at h
  have small : saved W R g ⊆ (W ∩ R).image g := by
    intro c hc
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hin
    have hr : x ∈ R := by
      by_contra hnot
      exact hout (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx,hnot⟩,rfl⟩)
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,hr⟩,rfl⟩
  have bound : (saved W R g).card ≤ (W ∩ R).card :=
    (card_le_card small).trans card_image_le
  omega

theorem protectedBudget (W R : Finset V) (f : V → C) (b : ℕ) :
    b + (W ∩ R).card ≤ repeatCount W f + (saved W R f).card ↔
    b ≤ repeatCount (W \ R) f := by
  rw [freezeBalance]
  omega

theorem mobileSlots (W N : I → Finset V) (S R : Finset V) (f g : V → C)
    (e : I → ℕ) {k : ℕ}
    (deg : ∀ i, (N i).card ≤ k + e i) (sub : ∀ i, W i ⊆ N i)
    (agree : ∀ i, ∀ x ∈ W i, x ∉ R → f x = g x)
    (budget : ∀ i, e i + 2 + (W i ∩ R).card ≤
      repeatCount (W i) f + (saved (W i) R f).card) :
    ∀ i, ((N i ∩ S).image g).card + 2 ≤ k := by
  intro i
  have s := survives (W i) R f g (agree i)
  have b := budget i
  have u : (N i ∩ S).image g ⊆ (W i).image g ∪ (N i \ W i).image g := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    by_cases hw : x ∈ W i
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x,hw,rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp hx).1,hw⟩,rfl⟩))
  have c := (card_le_card u).trans (card_union_le _ _)
  have d : ((N i \ W i).image g).card ≤ (N i \ W i).card := card_image_le
  have v := card_sdiff_add_card_eq_card (sub i)
  have u' := deg i
  have bound : ((W i).image g).card ≤ (W i).card := card_image_le
  unfold repeatCount at s b
  omega

omit [DecidableEq V] in
theorem actualBudget (W : Finset V) (f g : V → C) (b : ℕ) :
    b + (W.image g \ W.image f).card ≤ repeatCount W f +
      (W.image f \ W.image g).card ↔ b ≤ repeatCount W g := by
  rw [balance]
  omega

theorem freeSingleton (W R : Finset V) (f : V → C) {x : V}
    (unique : ∀ y ∈ W \ R, f y = f x → y = x) :
    repeatCount (W \ insert x R) f = repeatCount (W \ R) f := by
  have eq : W \ insert x R = (W \ R).erase x := by
    ext a
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [eq]
  by_cases h : x ∈ W \ R
  · have hn : f x ∉ ((W \ R).erase x).image f := by
      intro hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      exact (mem_erase.mp hy).1 (unique y (mem_erase.mp hy).2 he)
    have im : (W \ R).image f = insert (f x) (((W \ R).erase x).image f) := by
      rw [← image_insert, insert_erase h]
    unfold repeatCount
    rw [im, card_insert_of_notMem hn, card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]

theorem tailCost {T Z n B F G : ℕ} (mass : T + 2*n + 2*Z = 2*B)
    (budget : 13*F + 4*G ≤ 4*T) (pos : 0 < B) :
    100*T + 540*G + 271*Z + 52*(5*T + 36*n) < 1900*(B-F) := by
  omega

end BurrFive.Rec11
