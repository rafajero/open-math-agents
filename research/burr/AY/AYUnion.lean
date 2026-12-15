import AYDown
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s C : ℕ}
theorem discount (b : Loose A f s r p w) (i : Fin c) (q : ℕ) :
    (backers A f p i q).card ≤ Terminal.debit A f q (p i) := by
  rw [←card_image_of_injective _ (Function.Injective.of_comp b.inj : Function.Injective p)]
  apply card_le_card
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨lt,hi,ed⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,ed⟩,(b.mono j i lt).le⟩

theorem highCount (ori : ∀ x y, A x y → ¬A y x)
    (b : Loose A f s r p w) (lex : Optimal A f s C r p w)
    (cheap : f (p i)≤C) (dl : Down A f w (p i) L) (lo : L<r.val) (il : i.val≤L) (q : ℕ) :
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
      exact forbid b lex dl j gt (by omega) cheap lo e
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

omit [Fintype V] [DecidableRel A] in
theorem extendDown (b : Loose A f s r p w) {j : Fin c} (le : j.val≤ i.val)
    (h : Down A f w (p j) n) : Down A f w (p i) (n+(i.val-j.val)) := by
  induction t : i.val-j.val generalizing i with
  | zero => rw [show i=j by omega];exact h
  | succ k ih =>
    let v : Fin c := ⟨i.val-1,by omega⟩
    have eq : v.val+1=i.val := by dsimp [v];omega
    exact prepend (b.path v i eq) (b.mono v i (by omega)) (b.sep i)
      (ih (i:=v) (by omega) (by omega))

/-- The two ranges are shared by senders earlier on the path and by
    outgoing low neighbours. An external low sender may cost one extra rank. -/
theorem unionBound (good : Wide.Good A f) (b : Loose A f s r p w)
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
    have dl := Prefix.uptoTip good (b.sep j) low (by omega : f (p j)-1<f (p j))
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
      have dl := Prefix.uptoTip good ne small (by omega : f y-1<f y)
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
  have gc : G.card=D.card := card_image_of_injective _ b.inj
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

#print axioms discount
#print axioms highCount
#print axioms extendDown
#print axioms unionBound

end BurrP1.Twin.Spine.Rebook
