import AVPaint
namespace BurrP1.Twin.Spine.Unified
open Finset SimpleGraph Wide Notch Tier Nine Ascent Prefix
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

/-- Senders from earlier positions, above the cut. -/
noncomputable def backers (A : V → V → Prop) [DecidableRel A] (f : V → ℕ)
    (p : Fin c → V) (i : Fin c) (q : ℕ) :=
  univ.filter fun j : Fin c => j.val < i.val ∧ q<f (p j) ∧ A (p j) (p i)

theorem discount (b : Frame A f r p w) (i : Fin c) (q : ℕ) :
    (backers A f p i q).card ≤ Terminal.debit A f q (p i) := by
  rw [←card_image_of_injective _ (Function.Injective.of_comp b.base.inj : Function.Injective p)]
  apply card_le_card
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨lt,hi,ed⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,ed⟩,(b.mono j i lt).le⟩
#print axioms discount

theorem highCount (ori : ∀ x y, A x y → ¬A y x)
    (b : Frame A f r p w) (lex : Optimal A f r p w)
    (dl : Down A f w (p i) L) (lo : L<r.val) (il : i.val≤L) (q : ℕ) :
    let I := inc A (pool f q) (p i)
    I.card + (L+2) ≤ (I \ insert w (univ.image p)).card + c + 1 +
      (backers A f p i q).card+(if q<f w then 1 else 0) := by
  let I := inc A (pool f q) (p i)
  let B := insert w (univ.image p)
  let T := univ.filter fun j : Fin c => L+2≤j.val
  let D := backers A f p i q
  let k : Fin c := ⟨i.val+1,by omega⟩
  have kv : k.val=i.val+1 := rfl
  let Z : Finset V := if q<f w then {w} else ∅
  have cz : Z.card ≤ if q<f w then 1 else 0 := by unfold Z;split <;> simp
  have sub : I ∩ B ⊆ (T.image p ∪ insert (p k) (D.image p)) ∪ Z := by
    intro v hv
    obtain ⟨hx,hv⟩ := mem_inter.mp hv
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    have pl := (mem_filter.mp mem).2
    rcases mem_insert.mp hv with eq|inpath
    · subst v
      have lt := pl.resolve_left b.wp.ne'
      exact mem_union_right _ (by simp [Z,lt])
    obtain ⟨j,hj,rfl⟩ := mem_image.mp inpath
    apply mem_union_left
    by_cases high : L+2≤j.val
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,high⟩))
    apply mem_union_right
    by_cases same : j=k
    · exact mem_insert.mpr (.inl (congrArg p same))
    have neq : j≠i := by rintro rfl;exact ori _ _ e e
    have next : j.val≤ i.val+1 := by
      by_contra! gt
      exact Prefix.forbid b lex dl j gt (by omega) lo e
    exact mem_insert_of_mem (mem_image_of_mem p
      (mem_filter.mpr ⟨mem_univ _,by omega,pl.resolve_left (b.pos j).ne',e⟩))
  have ct := Ascent.width T (L+2) c (fun j hj => ⟨(mem_filter.mp hj).2,j.isLt⟩)
  have := card_image_le (s:=T) (f:=p)
  have := card_image_le (s:=D) (f:=p)
  have := card_insert_le (p k) (D.image p)
  have := card_union_le (T.image p) (insert (p k) (D.image p))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter I B
  change I.card + _ ≤ (I \ B).card + c + 1 + D.card + _
  omega
#print axioms highCount

theorem external (A : V → V → Prop) [DecidableRel A] (f : V → ℕ) (q : ℕ) (x : V) (B : Finset V) :
    (inc A (pool f q) x \ B).card+(inc A (Rich.Low f q) x \ B).card≤
      (inc A univ x \ B).card := by
  have dis : Disjoint (inc A (pool f q) x \ B) (inc A (Rich.Low f q) x \ B) := by
    apply Finset.disjoint_left.mpr
    intro y h g
    have := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
    have := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp g).1).1).2
    omega
  rw [←card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset <;> intro y h <;>
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sdiff.mp h).1).2⟩,
      (mem_sdiff.mp h).2⟩
#print axioms external
end BurrP1.Twin.Spine.Unified
