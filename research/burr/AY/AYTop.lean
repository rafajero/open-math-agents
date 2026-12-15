import AYBill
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
variable {Q : Finset V}

theorem top (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Loose A f s r p w)
    (st : Stock A f r p w t Q) (hr : 4≤r.val) (i : Fin c) (up : r.val≤ i.val)
    (loss : ℕ) (cost : r.val+s ≤ i.val+2*(t+loss) ∨ (i=r ∧ s≤2*(t+loss)+2)) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + loss := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  by_cases pos : 0<q
  · have ct := poolCount ori b i q
    have pay := charged b st bd cut pos cert (i.val+1) (if i=r then 0 else 1) (by
      dsimp only;rw [←Nat.add_assoc];exact ct)
    have zero : (Q.filter fun x => f (p i)<f x)=∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      obtain ⟨a,e⟩ := mem_filter.mp h
      have := st.before x a
      rcases up.eq_or_lt with h|h
      · rw [Fin.ext h] at this;omega
      have := b.mono _ _ h;omega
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
  let l : Fin c := ⟨i.val-1,by omega⟩
  have lv : l.val+1=i.val := by dsimp [l];omega
  have := card_erase_add_one (show p l∈B.erase (p i) from
    mem_erase.mpr ⟨fun e => by have := gi e;omega,hit l⟩)
  have h : I ∩ B ⊆ (B.erase (p i)).erase (p l) := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ (mem_filter.mp (mem_inter.mp hx).1).2 (path l i lv),safe hx⟩
  have := card_le_card h
  omega

#print axioms top

end BurrP1.Twin.Spine.Rebook
