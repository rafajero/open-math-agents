import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/- Rafael Jerônimo de Lima e Silva and Codex, Burr REC12.
   A conditional certificate for a fixed partial coloring.
   The existence of appropriate witnesses is a separate question. -/
namespace BurrREC12
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]

def OK (N : V → Finset V) (S : Finset V) (f : V → C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, y ∈ N x → f x ≠ f y

def Ext (N : V → Finset V) (F S : Finset V) (f : V → C) (L : Finset C) : Prop :=
  ∃ g : V → C, OK N (F ∪ S) g ∧ (∀ x ∈ F, g x = f x) ∧ ∀ x ∈ S, g x ∈ L

theorem peel (N : V → Finset V) (F U : Finset V) (f : V → C) (L : Finset C)
    (sym : ∀ x y, y ∈ N x → x ∈ N y) (irr : ∀ x, x ∉ N x)
    (sep : ∀ x ∈ U, x ∉ F) (proper : OK N F f)
    (test : ∀ S ⊆ U, S.Nonempty → ∃ x ∈ S,
      ((N x ∩ F).image f).card + (N x ∩ S).card < L.card) :
    Ext N F U f L := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · obtain ⟨x,hx,bd⟩ := test U Subset.rfl ne
      have sub : U.erase x ⊆ U := erase_subset _ _
      obtain ⟨g,hg,same,legal⟩ := ih (U.erase x) (erase_ssubset hx)
        (fun y hy => sep y (sub hy)) (fun S h => test S (h.trans sub))
      let Z := (N x ∩ F).image f ∪ (N x ∩ U).image g
      have small : Z.card < L.card := by
        have hh := card_union_le ((N x ∩ F).image f) ((N x ∩ U).image g)
        have h : ((N x ∩ U).image g).card ≤ (N x ∩ U).card := card_image_le
        unfold Z
        omega
      obtain ⟨c,hc,out⟩ := exists_mem_notMem_of_card_lt_card small
      have fresh : ∀ y ∈ F ∪ U, y ∈ N x → c ≠ g y := by
        intro y hy adj eq
        apply out
        rw [eq]
        rcases mem_union.mp hy with hf|hu
        · rw [same y hf]
          exact mem_union_left _ (mem_image_of_mem _ (mem_inter.mpr ⟨adj,hf⟩))
        · exact mem_union_right _ (mem_image_of_mem _ (mem_inter.mpr ⟨adj,hu⟩))
      have old : ∀ y ∈ F ∪ U, y ≠ x → y ∈ F ∪ U.erase x := by
        intro y hy ny
        exact mem_union.mpr ((mem_union.mp hy).imp id (fun hu => mem_erase.mpr ⟨ny,hu⟩))
      refine ⟨fun y => if y = x then c else g y, ?_, ?_, ?_⟩
      · intro y hy z hz e
        by_cases yy : y = x
        · subst y
          have zz : z ≠ x := fun he => irr x (he ▸ e)
          simpa [zz] using fresh z hz e
        by_cases zz : z = x
        · subst z
          simpa [yy] using Ne.symm (fresh y hy (sym y x e))
        simpa only [if_neg yy, if_neg zz] using hg y (old y hy yy) z (old z hz zz) e
      · intro y hy
        have n : y ≠ x := fun he => sep x hx (he ▸ hy)
        simpa only [if_neg n] using same y hy
      · intro y hy
        by_cases yy : y = x
        · simpa only [if_pos yy] using hc
        simpa only [if_neg yy] using legal y (mem_erase.mpr ⟨yy,hy⟩)
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨f, by simpa using proper, fun _ _ => rfl, by simp⟩

theorem exactReduction (N : V → Finset V) (F U P : Finset V) (f : V → C) (L : Finset C)
    (sym : ∀ x y, y ∈ N x → x ∈ N y) (irr : ∀ x, x ∉ N x)
    (dis : ∀ x ∈ P, x ∉ F ∪ U)
    (slots : ∀ x ∈ P, ((N x ∩ F).image f).card +
      (N x ∩ U).card + (N x ∩ P).card < L.card) :
    Ext N F (U ∪ P) f L ↔ Ext N F U f L := by
  constructor
  · rintro ⟨g,hg,a,b⟩
    have inc : F ∪ U ⊆ F ∪ (U ∪ P) := by
      intro x hx
      exact mem_union.mpr ((mem_union.mp hx).imp id fun h => mem_union_left _ h)
    exact ⟨g,fun x hx y hy => hg x (inc hx) y (inc hy),a,fun x hx => b x (mem_union_left _ hx)⟩
  rintro ⟨g,hg,a,b⟩
  have aux : ∀ S ⊆ P, S.Nonempty → ∃ x ∈ S,
      ((N x ∩ (F ∪ U)).image g).card + (N x ∩ S).card < L.card := by
    intro S sub h
    obtain ⟨x,hx⟩ := h
    refine ⟨x,hx,?_⟩
    have inc : (N x ∩ (F ∪ U)).image g ⊆ (N x ∩ F).image f ∪ (N x ∩ U).image g := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      obtain ⟨e,hu⟩ := mem_inter.mp hy
      rcases mem_union.mp hu with hf|ht
      · rw [a y hf]
        exact mem_union_left _ (mem_image_of_mem _ (mem_inter.mpr ⟨e,hf⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_inter.mpr ⟨e,ht⟩))
    have u := (card_le_card inc).trans (card_union_le _ _)
    have v : ((N x ∩ U).image g).card ≤ (N x ∩ U).card := card_image_le
    have w : (N x ∩ S).card ≤ (N x ∩ P).card :=
      card_le_card (fun _ hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,sub (mem_inter.mp hi).2⟩)
    have t := slots x (sub hx)
    omega
  obtain ⟨h,hh,s,l⟩ := peel N (F ∪ U) P g L sym irr dis hg aux
  rw [union_assoc] at hh
  refine ⟨h,hh,fun x hx => (s x (mem_union_left _ hx)).trans (a x hx),?_⟩
  intro x hx
  rcases mem_union.mp hx with hu|hp
  · rw [s x (mem_union_right _ hu)]
    exact b x hu
  exact l x hp

end BurrREC12
