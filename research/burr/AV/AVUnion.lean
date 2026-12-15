import AVCharge
namespace BurrP1.Twin.Spine.Unified
open Finset SimpleGraph Wide Notch Tier Nine Ascent Prefix
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

omit [Fintype V] [DecidableRel A] in
theorem extendDown (b : Frame A f r p w) {j : Fin c} (le : j.val≤ i.val)
    (h : Down A f w (p j) n) : Down A f w (p i) (n+(i.val-j.val)) := by
  induction t : i.val-j.val generalizing i with
  | zero => rw [show i=j by omega];exact h
  | succ k ih =>
    let v : Fin c := ⟨i.val-1,by omega⟩
    have eq : v.val+1=i.val := by dsimp [v];omega
    exact prepend (b.path v i eq) (b.mono v i (by omega)) (b.sep i)
      (ih (i:=v) (by omega) (by omega))
#print axioms extendDown

/-- The two ranges are shared by senders earlier on the path and by
    outgoing low neighbours. An external low sender may cost one extra rank. -/
theorem unionBound (good : Wide.Good A f) (b : Frame A f r p w)
    (cut : q<f (p i)) (hw : f (p i)≤L+f w)
    (mx : ∀ n, Down A f w (p i) n → n≤L) :
    (backers A f p i q).card + ((both A f q (p i)).image f).card ≤
      2*L + (if q<f w then 0 else 1) +
      (inc A (Rich.Low f q) (p i) \ insert w (univ.image p)).card := by
  let D := backers A f p i q
  let G := D.image (f ∘ p)
  let U := (both A f q (p i)).image f
  let Z : Finset ℕ := if q<f w then ∅ else {f w}
  let B := insert w (univ.image p)
  let E := inc A (Rich.Low f q) (p i) \ B
  let C := Icc 1 L ∪ Ioc (f w) (f (p i))
  have rangeC (y : V) (po : 0<f y) (lo : f y<f (p i))
      (small : f y≤f w → f y≤L) : f y∈C := by
    rcases le_or_gt (f y) (f w) with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨po,small h⟩)
    exact mem_union_right _ (mem_Ioc.mpr ⟨h,lo.le⟩)
  have inside (j : Fin c) (lt : j.val < i.val) : f (p j)∈C := by
    have pj := b.pos j
    apply rangeC _ pj (b.mono j i lt)
    intro low
    have dl := uptoTip good (b.sep j) low (by omega : f (p j)-1<f (p j))
    have := mx _ (extendDown b lt.le dl)
    omega
  have low (y : V) (hy : y∈both A f q (p i)) : 0<f y ∧ f y≤q := by
    have mem : y∈Rich.Low f q := by
      rcases mem_union.mp hy with h|h <;> exact (mem_filter.mp h).1
    exact (mem_filter.mp mem).2
  have dis : Disjoint G U := by
    apply Finset.disjoint_left.mpr
    intro z hz hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hu
    have := (mem_filter.mp hj).2.2.1
    have := (low y hy).2
    simp only [Function.comp_apply] at eq
    omega
  have sub : G ∪ U ⊆ (C ∪ Z) ∪ E.image f := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_union_left _ (inside j (mem_filter.mp hj).2.1))
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨po,le⟩ := low y hy
    by_cases ne : y=w
    · subst y
      exact mem_union_left _ (mem_union_right _ (by simp [Z,not_lt.mpr le]))
    rcases mem_union.mp hy with e|e
    · apply mem_union_left
      apply mem_union_left
      apply rangeC y po (by omega)
      intro small
      have dl := uptoTip good ne small (by omega : f y-1<f y)
      have := mx _ (prepend (mem_filter.mp e).2 (by omega : f y<f (p i)) (b.sep i) dl)
      omega
    by_cases mem : y∈B
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp mem).resolve_left ne)
      have lt : j.val < i.val := by
        by_contra! ge
        rcases ge.eq_or_lt with eq|gt
        · rw [Fin.ext eq] at cut;omega
        have := b.mono i j gt
        omega
      exact mem_union_left _ (mem_union_left _ (inside j lt))
    exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨e,mem⟩))
  have gc : G.card=D.card := card_image_of_injective _ b.base.inj
  have cc : C.card≤2*L := by
    have h := card_union_le (Icc 1 L) (Ioc (f w) (f (p i)))
    rw [Nat.card_Icc,Nat.card_Ioc] at h
    unfold C
    omega
  have cz : Z.card≤ if q<f w then 0 else 1 := by unfold Z;split <;> simp
  have := card_image_le (s:=E) (f:=f)
  have := card_union_le C Z
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at h
  change D.card+U.card≤2*L+_+E.card
  omega
#print axioms unionBound
end BurrP1.Twin.Spine.Unified
