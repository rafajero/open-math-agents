import BAGuard
namespace BurrP1.Twin.Spine.Cross
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


omit [Fintype V] [DecidableRel A] in
theorem separate (P : Fin n → V) (inj : Function.Injective P) (x j : Fin n) (xj : x.val+1=j.val)
    (sm : x.val+1<c) (xe : x.val=i.val+s) (edge : A (P j) (P x))
    (budget : d≤2*t+2)
    (obs : ∃ U : Finset V, (∀ a∈U, A a (P x)) ∧
      ∀ y : Fin n,x.val<y.val → y.val≤c → A (P y) (P x) →
      2*(c-1-x.val+d)+s≤2*U.card+1 ∧ ∃ D : Finset V, D.card+t+1<d ∧
      ∀ v∈U, v∈D ∨ ∃ l : Fin n,y.val≤l.val ∧ l.val<y.val+(c-1-i.val) ∧ P l=v) :
    ∃ y w z : Fin n, c≤y.val ∧ y.val+(c-1-x.val)≤w.val ∧ w.val+(c-1-x.val)≤z.val ∧ z.val<c+s ∧
      A (P w) (P x) ∧
      A (P y) (P x) ∧ A (P z) (P x) := by
  obtain ⟨U,arc,cut⟩ := obs
  obtain ⟨many,D,ds,dc⟩ := cut j (by omega) (by omega) edge
  let T := univ.filter fun l : Fin n => x.val<l.val ∧ l.val≤c ∧ A (P l) (P x)
  obtain ⟨k,hk,mk⟩ := T.exists_max_image Fin.val
    ⟨j,mem_filter.mpr ⟨mem_univ _,by omega,by omega,edge⟩⟩
  obtain ⟨_,xk,ks,ak⟩ := mem_filter.mp hk
  obtain ⟨_,F,fs,fc⟩ := cut k xk ks ak
  let Y := univ.filter fun l : Fin n => c<l.val ∧ l.val<c+s ∧ A (P l) (P x)
  have sub : U ⊆ insert (P k) (D ∪ F ∪ Y.image P) := by
    intro v hv
    rcases dc v hv with a|⟨l,lo,hi,el⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ a))
    rcases fc v hv with a|⟨o,fst,_,eo⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ a))
    have al : A (P l) (P x) := el.symm ▸ arc v hv
    by_cases le : l.val≤c
    · have small := mk l (mem_filter.mpr ⟨mem_univ _,by omega,le,al⟩)
      have equ : P l=P o := el.trans eo.symm
      have lop : l=o := by exact inj equ
      exact mem_insert.mpr (.inl (by rw [←el,show l=k from Fin.ext (by omega)]))
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
      ⟨l,mem_filter.mpr ⟨mem_univ _,by omega,by omega,al⟩,el⟩))
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le (D ∪ F) (Y.image P)
  have := card_union_le D F
  have : (Y.image P).card≤Y.card := card_image_le
  have small := Ascent.width Y c (c+s) (fun a ha => ⟨(mem_filter.mp ha).2.1.le,(mem_filter.mp ha).2.2.1⟩)
  have enough : 2*(c-1-x.val)<Y.card := by omega
  have ne : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy,miny⟩ := Y.exists_min_image Fin.val ne
  obtain ⟨z,hz,maxz⟩ := Y.exists_max_image Fin.val ne
  have := Ascent.width Y y.val (z.val+1) (fun a ha => ⟨miny a ha,Nat.lt_succ_of_le (maxz a ha)⟩)
  obtain ⟨_,yl,_,ay⟩ := mem_filter.mp hy
  obtain ⟨_,_,zh,az⟩ := mem_filter.mp hz
  let L := Y.filter fun a => a.val<y.val+(c-1-x.val)
  let H := Y.filter fun a => z.val<a.val+(c-1-x.val)
  have := Ascent.width L y.val (y.val+(c-1-x.val))
    (fun a ha => ⟨miny a (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
  have := Ascent.width H (z.val+1-(c-1-x.val)) (z.val+1) (by
    intro a ha
    have := maxz a (mem_filter.mp ha).1;have := (mem_filter.mp ha).2;omega)
  have mid : (Y \ (L ∪ H)).Nonempty := by
    have := card_union_le L H
    have := card_sdiff_add_card_inter Y (L ∪ H)
    have : (Y ∩ (L ∪ H)).card≤(L ∪ H).card := card_le_card inter_subset_right
    exact card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := mid
  obtain ⟨yw,out⟩ := mem_sdiff.mp hw
  have lo : ¬w.val<y.val+(c-1-x.val) := fun h => out (mem_union_left _ (mem_filter.mpr ⟨yw,h⟩))
  have hi : ¬z.val<w.val+(c-1-x.val) := fun h => out (mem_union_right _ (mem_filter.mpr ⟨yw,h⟩))
  exact ⟨y,w,z,by omega,by omega,by omega,zh,(mem_filter.mp yw).2.2.2,ay,az⟩

#print axioms separate

end BurrP1.Twin.Spine.Cross
