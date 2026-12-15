import AXHigh
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
variable (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f) (rr : 4≤r.val)
  (b : Frame A f r p w) (best : Best A f r p)
include ori good rr b best in
theorem noSide (i : Fin c) (ir : i.val<r.val) (high : r.val<f (p i)) (none : ¬ A w (p i))
    (S : Finset V) (q : ℕ) (limit : q<f (p i)) (positive : ∀ j, p j∈S → q<f (p j)) :
    let N := (inc A S (p i) ∩ insert w (univ.image p)).card
    N+1<c ∧ N+r.val≤c+i.val ∧ N+r.val+q≤c+f (p i)+ (q-f (p i)) := by
  have ii : 0 < i.val := by have := b.cap i;omega
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈inc A S (p i)
  let K := univ.filter fun j : Fin c => r.val≤j.val
  let j : Fin c := ⟨i.val+1,by omega⟩
  have jv : j.val=i.val+1 := rfl
  have info (l : Fin c) (hl : l∈D) : l.val+1 < i.val ∧ q<f (p l) ∧ f (p l)<f (p i) := by
    obtain ⟨lt,h⟩ := (mem_filter.mp hl).2
    obtain ⟨mem,e⟩ := mem_filter.mp h
    have no : l.val+1≠i.val := fun g => ori _ _ e (b.path _ _ g)
    exact ⟨by omega,positive _ mem,b.mono l i lt⟩
  have di : D.card ≤ i.val-1 := by
    have := Ascent.width D 0 (i.val-1) fun l hl => ⟨by omega,by have := info l hl;omega⟩
    omega
  have dq : D.card ≤ f (p i)-1-q := by
    have h : D.image (f ∘ p) ⊆ Ioo q (f (p i)) := by
      intro v hv
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
      exact mem_Ioo.mpr (info l hl).2
    have := card_le_card h
    rw [card_image_of_injective _ b.base.inj,Nat.card_Ioo] at this
    omega
  have ks : K.card ≤ c-r.val := Ascent.width K _ _ fun l hl => ⟨(mem_filter.mp hl).2,l.isLt⟩
  let Z := inc A S (p i) ∩ insert w (univ.image p)
  let Y := if i.val+1<r.val then ({p j} : Finset V) else ∅
  have sub : Z ⊆ Y ∪ (D.image p ∪ K.image p) := by
    intro v hv
    obtain ⟨h,mem⟩ := mem_inter.mp hv
    rcases mem_insert.mp mem with e|e
    · subst v;exact False.elim (none (mem_filter.mp h).2)
    obtain ⟨l,_,rfl⟩ := mem_image.mp e
    by_cases up : r.val≤l.val
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,up⟩)))
    by_cases lo : l.val < i.val
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,lo,h⟩)))
    have edge := (mem_filter.mp h).2
    have ne : l≠i := by rintro rfl;exact ori _ _ edge edge
    have gap : ¬ i.val+1<l.val := fun a => noChord good rr b best i l (by omega) a high.le edge
    have e : l=j := by omega
    apply mem_union_left
    simp [Y,show i.val+1<r.val by omega,e]
  have est : Z.card≤Y.card+D.card+K.card := by
    have := card_le_card sub
    have := card_union_le Y (D.image p ∪ K.image p)
    have := card_union_le (D.image p) (K.image p)
    have := card_image_le (s:=K) (f:=p)
    have := card_image_le (s:=D) (f:=p)
    omega
  have eq : Y.card = if i.val+1<r.val then 1 else 0 := by unfold Y;split <;> simp
  change Z.card+1<c ∧ Z.card+r.val≤c+i.val ∧ Z.card+r.val+q≤c+f (p i)+(q-f (p i))
  split_ifs at eq <;> omega
#print axioms noSide

include ori good rr b best in
theorem lowerFull (strong : Rich.Strong A m f) (budget : c+d=m+2)
    (i : Fin c) (ir : i.val<r.val) (high : r.val<f (p i)) (none : ¬ A w (p i)) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card := by
  let B := insert w (univ.image p)
  let I := inc A univ (p i)
  let J := I ∩ B
  obtain ⟨small,le,_⟩ := noSide ori good rr b best i ir high none univ 0 (b.pos i) (fun j _ => b.pos j)
  change J.card+1<c at small
  change J.card+r.val≤c+i.val at le
  by_contra! fail
  change (I \ B).card<d at fail
  have eq : (I \ B).card+J.card=I.card := card_sdiff_add_card_inter I B
  have low : (inc A univ (p i)).card+0≤m := by change I.card+0≤m;omega
  obtain ⟨q,pos,lt,cert,diff⟩ := Rich.deficit A strong (b.pos i) low
  let P := inc A (pool f q) (p i)
  let U := P ∩ B
  have sub : P \ B ⊆ I \ B := sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have ld := card_le_card sub
  have ps : (P \ B).card+U.card=P.card := card_sdiff_add_card_inter P B
  obtain ⟨_,_,cnt⟩ := noSide ori good rr b best i ir high none (pool f q) q lt
    (fun j hj => (mem_filter.mp hj).2.resolve_left (b.pos j).ne')
  change U.card+r.val+q ≤ c+f (p i)+(q-f (p i)) at cnt
  have safe : 2*m+1 ≤ 2*P.card+q := cert.1
  have sz : U.card≤J.card := card_le_card (inter_subset_inter (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have ex := trapped good rr b best i ir (by omega) q lt
  have ss : P.card+(inc A (Rich.Low f q) (p i)).card=I.card := Rich.split A _ _ _
  have sm : 2*m+3≤2*P.card+(out A (Rich.Low f q) (p i)).card+(inc A (Rich.Low f q) (p i)).card := cert.2 pos
  omega
#print axioms lowerFull
end BurrP1.Twin.Spine.Side
