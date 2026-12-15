import BCOverlap
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


/-- Retain the exact number of later path positions pointing to i
in the cut estimate. -/
theorem later (ori : ∀ x y,A x y → ¬ A y x)
    (b : Loose A f s r p w) (i : Fin c) (q : ℕ) :
    let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
    (inc A (pool f q) (p i)).card + (c-T.card) ≤
      (inc A (pool f q) (p i) \ insert w (univ.image p)).card + c +
      (backers A f p i q).card + (if i=r ∨ f w≤q then 0 else 1) := by
  let I := inc A (pool f q) (p i)
  let B := insert w (univ.image p)
  let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
  let D := backers A f p i q
  let Z : Finset V := if i=r ∨ f w≤q then ∅ else {w}
  have cz : Z.card ≤ if i=r ∨ f w≤q then 0 else 1 := by unfold Z;split <;> simp
  have sub : I ∩ B ⊆ (T.image p ∪ D.image p) ∪ Z := by
    intro v hv
    obtain ⟨hx,hv⟩ := mem_inter.mp hv
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    rcases mem_insert.mp hv with eq|inpath
    · subst v
      have ne : i≠r := by rintro rfl;exact ori _ _ e b.br
      have lt := (mem_filter.mp mem).2.resolve_left b.wp.ne'
      exact mem_union_right _ (by simp [Z,ne,lt.not_ge])
    obtain ⟨j,_,rfl⟩ := mem_image.mp inpath
    apply mem_union_left
    have neq : j≠i := by rintro rfl;exact ori _ _ e e
    by_cases high : i.val<j.val
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,high,e⟩))
    exact mem_union_right _ (mem_image_of_mem p
      (mem_filter.mpr ⟨mem_univ _,by omega, (mem_filter.mp mem).2.resolve_left (b.pos j).ne',e⟩))
  have := card_image_le (s:=T) (f:=p)
  have := card_image_le (s:=D) (f:=p)
  have := card_union_le (T.image p) (D.image p)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter I B
  have : T.card≤c := by simpa using card_le_univ T
  change I.card + (c-T.card) ≤ (I \ B).card + c + D.card + _
  omega
#print axioms later

def count (r i : Fin c) (s t l : ℕ) :=
  t+l+1+(i.val+s-r.val)/2+(if i=r ∨ 2*t+2≤s then 1 else 0)

variable {Q : Finset V}
/-- A poor list at a single site implies many later entries, regardless
of the other requests. The rank cap at i can be smaller than the
one used for the rest of the path. -/
theorem excess {v : ℕ} (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Loose A f v r p w)
    (st : Stock A f r p w t Q) (hr : 4≤r.val) (i : Fin c) (l : ℕ) (pos : 1≤l)
    (prior : ∀ x∈Q, f x<f (p i)) (cap : f (p i)≤r.val-1+i.val+s)
    (ge : r.val≤ i.val+s) (small : i.val+s+1<c)
    (poor : (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + l < d) :
    (c-1-(i.val+s))+count r i s t l ≤
      (univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)).card := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have strict : 0<q := by
    have thin := Cross.smallList (p:=p) (w:=w) ori i Q st.size
      (d:=d) (by unfold used; rw [Finset.sdiff_sdiff_left',← Finset.sdiff_union_distrib]; omega)
    have := cert.1.1.1
    have : (inc A (pool f q) (p i)).card ≤ (inc A univ (p i)).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    omega
  let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
  have pay := charged b st bd cut strict cert (c-T.card) (if i=r ∨ f w≤q then 0 else 1)
    (later ori b i q)
  have zero : (Q.filter fun x => f (p i)<f x)=∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨a,e⟩ := mem_filter.mp h
    exact (prior x a).not_gt e
  rw [zero,card_empty] at pay
  change _+count r i s t l≤T.card
  unfold count
  by_cases hq : f w≤q
  · split_ifs at pay ⊢ <;> omega
  by_cases big : 2*t+2≤s
  · have lo : (both A f q (p i)).image f ⊆ Icc 1 q := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have h : x∈Rich.Low f q := by
        rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
      exact mem_Icc.mpr (mem_filter.mp h).2
    have low := card_le_card lo
    rw [Nat.card_Icc] at low
    have smallD := Ascent.width (backers A f p i q) 0 i.val
      (fun _ h => ⟨Nat.zero_le _,(mem_filter.mp h).2.1⟩)
    let I := inc A (pool f q) (p i)
    let U := insert w (univ.image p)
    let D := inc A univ (p i) \ (U ∪ Q)
    have sub : I \ U ⊆ D ∪ Q := by
      intro z hz
      by_cases zq : z∈Q
      · exact mem_union_right _ zq
      obtain ⟨iz,nz⟩ := mem_sdiff.mp hz
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp iz).2⟩,fun h => (mem_union.mp h).elim nz zq⟩)
    have ext := (card_le_card sub).trans (card_union_le _ _)
    have stt := st.size
    have bill := cert.2 strict
    change 2*m+1+_ ≤ 2*I.card+_ at bill
    have debit := Rebook.discount b i q
    have wh := b.wh
    have ct := later ori b i q
    change I.card + (c-T.card) ≤ (I \ U).card + c + (backers A f p i q).card +
      (if i=r ∨ f w≤q then 0 else 1) at ct
    change D.card+t+l<d at poor
    split_ifs at ct ⊢ <;> omega
  split_ifs at pay ⊢ <;> omega
#print axioms excess

end BurrP1.Twin.Spine.Packing
