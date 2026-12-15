import AVFirst
namespace BurrP1.Twin.Spine.ArmFree
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/-- At a positive cut, backers and the union of low neighbour ranks
    occupy disjoint parts of the ranks strictly below the target. -/
theorem ranks (b : Frame A f r p w) (cut : q<f (p i)) :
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
  rw [card_image_of_injective _ b.base.inj,Nat.card_Ioo] at y
  change D.card+_ < _
  omega
#print axioms ranks

theorem poolCount (ori : ∀ x y,A x y → ¬ A y x)
    (b : Frame A f r p w) (i : Fin c) (q : ℕ) :
    (inc A (pool f q) (p i)).card + i.val + 1 ≤
      (inc A univ (p i) \ insert w (univ.image p)).card + c +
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
  have ext : (I \ B).card ≤ (inc A univ (p i) \ B).card := by
    apply card_le_card
    intro v hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sdiff.mp hv).1).2⟩,
      (mem_sdiff.mp hv).2⟩
  change I.card + i.val + 1 ≤ (inc A univ (p i) \ B).card + c + D.card + _
  omega
#print axioms poolCount

/-- The full list size holds at every upper position on every frame
    with the unified certificate, with no optimization assumption. -/
theorem upper (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (budget : c+d=m+2) (b : Frame A f r p w) (hr : 1≤r.val)
    (i : Fin c) (hi : r.val ≤ i.val) :
    d≤(inc A univ (p i) \ insert w (univ.image p)).card := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have count := poolCount ori b i q
  by_cases pos : 0<q
  · have h := cert.2 pos
    have := ranks b cut
    have := discount b i q
    have := b.cap i
    by_cases e : i=r
    · rw [if_pos e] at count;omega
    rw [if_neg e] at count
    omega
  have dc := Ascent.width (backers A f p i q) 0 (i.val-1) (by
    intro j hj
    obtain ⟨lt,_,e⟩ := (mem_filter.mp hj).2
    have ne : j.val+1≠i.val := fun eq => ori _ _ e (b.path _ _ eq)
    exact ⟨by omega,by omega⟩)
  have := cert.1.1.1
  split at count <;> omega
#print axioms upper
end BurrP1.Twin.Spine.ArmFree
