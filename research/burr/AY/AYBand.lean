import AYSkip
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
theorem forbidBand (ori : ∀ x y,A x y → ¬ A y x)
    (b : Loose A f s r p w) (i : Fin c) (q : ℕ)
    (a b' : ℕ) (ia : i.val<a) (ab : a≤b') (bc : b'≤c)
    (miss : ∀ j : Fin c, a≤j.val → j.val<b' → ¬ A (p j) (p i)) :
    (inc A (pool f q) (p i)).card + i.val + 1 + (b'-a) ≤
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
  have ct := Ascent.width L (i.val+1) a (fun j hj =>
    ⟨(mem_filter.mp (mem_filter.mp hj).1).2.1,(mem_filter.mp hj).2⟩)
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
  change I.card + i.val + 1 + (b'-a) ≤ (I \ B).card + c + D.card + _
  omega

variable {Q : Finset V}

theorem band (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Loose A f s r p w)
    (st : Stock A f r p w t Q) (hr : 4≤r.val) (i : Fin c) (loss : ℕ) (nz : i.val=0 → 1≤loss)
    (prior : ∀ x∈Q, f x<f (p i)) (a b' : ℕ) (ia : i.val<a) (ab : a≤b') (bc : b'≤c)
    (miss : ∀ j : Fin c, a≤j.val → j.val<b' → ¬ A (p j) (p i))
    (cost : r.val+s ≤ i.val+2*(t+loss+(b'-a)) ∨ (i=r ∧ s≤2*(t+loss+(b'-a))+2)) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + loss := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  by_cases pos : 0<q
  · have ct := forbidBand ori b i q a b' ia ab bc miss
    have pay := charged b st bd cut pos cert (i.val+1+(b'-a)) (if i=r then 0 else 1) (by
      dsimp only;omega)
    have zero : (Q.filter fun x => f (p i)<f x)=∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      obtain ⟨a,e⟩ := mem_filter.mp h
      exact (prior x a).not_gt e
    rw [zero,card_empty] at pay
    have := b.cap i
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
  have path := b.path
  have gi : Function.Injective p := Function.Injective.of_comp b.inj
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
  change d≤(I \ B).card+t+loss
  by_cases z : i.val=0
  · have := nz z;omega
  let l : Fin c := ⟨i.val-1,by omega⟩
  have lv : l.val+1=i.val := by dsimp [l];omega
  have := card_erase_add_one (show p l∈B.erase (p i) from
    mem_erase.mpr ⟨fun e => by have := gi e;omega,hit l⟩)
  have h : I ∩ B ⊆ (B.erase (p i)).erase (p l) := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (mem_filter.mp (mem_inter.mp hx).1).2 (path l i lv),safe hx⟩
  have := card_le_card h
  omega

#print axioms forbidBand
#print axioms band

end BurrP1.Twin.Spine.Rebook
