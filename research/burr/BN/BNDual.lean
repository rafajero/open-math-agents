import BALocate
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
theorem twoBands (ori : ∀ x y,A x y → ¬ A y x)
    (b : Loose A f s r p w) (i : Fin c) (q : ℕ)
    (a b' : ℕ) (ir : i.val<r.val) (ra : r.val<a) (ab : a≤b') (bc : b'≤c)
    (first : ∀ j : Fin c,i.val+2≤j.val → j.val≤r.val → ¬ A (p j) (p i))
    (miss : ∀ j : Fin c, a≤j.val → j.val<b' → ¬ A (p j) (p i)) :
    (inc A (pool f q) (p i)).card + r.val + (b'-a) ≤
      (inc A (pool f q) (p i) \ insert w (univ.image p)).card + c +
      (backers A f p i q).card + (if i=r then 0 else 1) := by
  let I := inc A (pool f q) (p i)
  let B := insert w (univ.image p)
  let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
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
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,high,e⟩))
    exact mem_union_right _ (mem_image_of_mem p
      (mem_filter.mpr ⟨mem_univ _,by omega, (mem_filter.mp mem).2.resolve_left (b.pos j).ne',e⟩))
  let L := T.filter fun j => j.val<a
  let J := L.filter fun j => j.val≤r.val
  have head := Ascent.width J (i.val+1) (i.val+2) (by
    intro j hj
    obtain ⟨l,lim⟩ := mem_filter.mp hj
    obtain ⟨after,edge⟩ := (mem_filter.mp (mem_filter.mp l).1).2
    exact ⟨after,lt_of_not_ge fun z => first j z lim edge⟩)
  have tail := Ascent.width (L \ J) (r.val+1) a (by
    intro j hj
    obtain ⟨l,z⟩ := mem_sdiff.mp hj
    exact ⟨lt_of_not_ge fun b => z (mem_filter.mpr ⟨l,b⟩),(mem_filter.mp l).2⟩)
  have split := card_sdiff_add_card_eq_card (show J⊆L from filter_subset _ _)
  have rt := Ascent.width (T \ L) b' c (by
    intro j hj
    obtain ⟨t,h⟩ := mem_sdiff.mp hj
    have g : a≤j.val := le_of_not_gt fun z => h (mem_filter.mpr ⟨t,z⟩)
    exact ⟨le_of_not_gt (fun z => miss j g z (mem_filter.mp t).2.2),j.isLt⟩)
  have := card_sdiff_add_card_eq_card (show L⊆T from filter_subset _ _)
  have := card_image_le (s:=T) (f:=p)
  have := card_image_le (s:=D) (f:=p)
  have := card_union_le (T.image p) (D.image p)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter I B
  change I.card + r.val + (b'-a) ≤ (I \ B).card + c + D.card + _
  omega

variable {Q : Finset V}
#print axioms twoBands
theorem lowerBand (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Loose A f s r p w)
    (st : Stock A f r p w t Q) (i : Fin c) (a b' : ℕ) (ir : i.val<r.val)
    (ra : r.val<a) (ab : a≤b') (bc : b'≤c)
    (first : ∀ j : Fin c,i.val+2≤j.val → j.val≤r.val → ¬ A (p j) (p i))
    (miss : ∀ j : Fin c, a≤j.val → j.val<b' → ¬ A (p j) (p i))
    (cost : f (p i) ≤ 2*r.val-1+2*(b'-a)) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + 1 := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  by_cases pos : 0<q
  · have ct := twoBands ori b i q a b' ir ra ab bc first miss
    have pay := charged b st bd cut pos cert (r.val+(b'-a)) (if i=r then 0 else 1) (by
      dsimp only;omega)
    have hi := card_filter_le Q (fun x => f (p i)<f x)
    rw [st.size] at hi
    split at pay <;> omega
  let B := insert w (univ.image p) ∪ Q
  have sub : univ.image p ⊆ B := (subset_insert _ _).trans subset_union_left
  have size : B.card≤c+1+t := by
    have h := card_union_le (insert w (univ.image p)) Q
    have := card_insert_le w (univ.image p)
    have := card_image_le (s:=(univ : Finset (Fin c))) (f:=p)
    rw [card_univ,Fintype.card_fin] at this
    have := st.size
    unfold B;omega
  let I := inc A univ (p i)
  have le : (inc A (pool f q) (p i)).card ≤ I.card := by
    unfold I;exact card_le_card (filter_subset_filter _ (subset_univ _))
  have := cert.1.1.1
  have hit (v : Fin c) : p v∈B := sub (mem_image_of_mem _ (mem_univ _))
  have er := card_erase_add_one (hit i)
  have ct := card_sdiff_add_card_inter I B
  have safe : I ∩ B ⊆ B.erase (p i) := by
    intro x h
    obtain ⟨a,z⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨by rintro rfl;have e := (mem_filter.mp a).2;exact ori _ _ e e,z⟩
  have := card_le_card safe
  change d≤(I \ B).card+t+1
  omega
#print axioms lowerBand
end BurrP1.Twin.Spine.Rebook
