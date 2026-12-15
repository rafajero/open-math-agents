import AYUnion
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
theorem ranks (b : Loose A f s r p w) (cut : q<f (p i)) :
    (backers A f p i q).card + ((both A f q (p i)).image f).card < f (p i) := by
  let D := backers A f p i q
  have lo : (both A f q (p i)).image f ⊆ Icc 1 q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h : x∈Rich.Low f q := by
      rcases mem_union.mp hx with t|t <;> exact (mem_filter.mp t).1
    exact mem_Icc.mpr (mem_filter.mp h).2
  have hi : D.image (f ∘ p) ⊆ Ioo q (f (p i)) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨lt,u,_⟩ := (mem_filter.mp hj).2
    exact mem_Ioo.mpr ⟨u,b.mono _ _ lt⟩
  have x := card_le_card lo
  have y := card_le_card hi
  rw [Nat.card_Icc] at x
  rw [card_image_of_injective _ b.inj,Nat.card_Ioo] at y
  change D.card+_ < _
  omega

theorem poolCount (ori : ∀ x y,A x y → ¬ A y x)
    (b : Loose A f s r p w) (i : Fin c) (q : ℕ) :
    (inc A (pool f q) (p i)).card + i.val + 1 ≤
      (inc A (pool f q) (p i) \ insert w (univ.image p)).card + c +
      (backers A f p i q).card + (if i=r then 0 else 1) := by
  let I := inc A (pool f q) (p i)
  let B := insert w (univ.image p)
  let T := univ.filter fun j : Fin c => i.val<j.val
  let D := backers A f p i q
  let Z : Finset V := if i=r then ∅ else {w}
  have cz : Z.card ≤ if i=r then 0 else 1 := by unfold Z;split <;> simp
  have sub : I ∩ B ⊆ (T.image p ∪ D.image p) ∪ Z := by
    intro v hv
    obtain ⟨hx,hv⟩ := mem_inter.mp hv
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    rcases mem_insert.mp hv with eq|inpath
    · subst v
      have ne : i≠r := by rintro rfl;exact ori _ _ e b.br
      exact mem_union_right _ (by simp [Z,ne])
    obtain ⟨j,_,rfl⟩ := mem_image.mp inpath
    apply mem_union_left
    have neq : j≠i := by rintro rfl;exact ori _ _ e e
    by_cases high : i.val<j.val
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,high⟩))
    exact mem_union_right _ (mem_image_of_mem p
      (mem_filter.mpr ⟨mem_univ _,by omega, (mem_filter.mp mem).2.resolve_left (b.pos j).ne',e⟩))
  have ct := Ascent.width T (i.val+1) c (fun j hj => ⟨(mem_filter.mp hj).2,j.isLt⟩)
  have := card_image_le (s:=T) (f:=p)
  have := card_image_le (s:=D) (f:=p)
  have := card_union_le (T.image p) (D.image p)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter I B
  change I.card + i.val + 1 ≤ (I \ B).card + c + D.card + _
  omega

#print axioms ranks
#print axioms poolCount

end BurrP1.Twin.Spine.Rebook
