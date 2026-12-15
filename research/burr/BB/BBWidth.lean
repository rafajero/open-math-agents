import BALimit
namespace BurrP1.Twin.Spine.Detour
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
/-- Quantitative form of the two extreme tests from Cross.separate. -/
theorem openings (P : Fin n → V) (inj : Function.Injective P) (x j : Fin n) (xj : x.val+1=j.val)
    (sm : x.val+1<c) (xe : x.val=i.val+s) (edge : A (P j) (P x))
    (gain : ℕ)
    (obs : ∃ U : Finset V, (∀ a∈U, A a (P x)) ∧
      ∀ y : Fin n,x.val<y.val → y.val≤c → A (P y) (P x) →
      2*(c-1-x.val+d+gain)+s≤2*U.card+1 ∧ ∃ D : Finset V, D.card+t+1<d ∧
      ∀ v∈U, v∈D ∨ ∃ l : Fin n,y.val≤l.val ∧ l.val<y.val+(c-1-i.val) ∧ P l=v) :
    ∃ Y : Finset (Fin n), (∀ y∈Y, c<y.val ∧ y.val<c+s ∧ A (P y) (P x)) ∧
      (c-1-x.val)+2*t+3+s/2+gain≤Y.card+d := by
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

  exact ⟨Y,fun _ h => (mem_filter.mp h).2,by omega⟩
#print axioms openings

/-- Extract four disjoint half-open intervals of length N by taking
the extreme starts twice. -/
theorem fourGaps (Y : Finset (Fin n)) (N : ℕ) (large : 3*N<Y.card) :
    ∃ a b e z : Fin n, a∈Y ∧ b∈Y ∧ e∈Y ∧ z∈Y ∧ a.val+N≤b.val ∧
      b.val+N≤e.val ∧ e.val+N≤z.val := by
  have ne : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,mn⟩ := Y.exists_min_image Fin.val ne
  obtain ⟨z,hz,mx⟩ := Y.exists_max_image Fin.val ne
  let L := Y.filter fun j => j.val<a.val+N
  let H := Y.filter fun j => z.val<j.val+N
  have := Ascent.width L a.val (a.val+N)
    (fun j hj => ⟨mn j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
  have := Ascent.width H (z.val+1-N) (z.val+1) (by
    intro j hj
    have := mx j (mem_filter.mp hj).1
    have := (mem_filter.mp hj).2
    omega)
  let M := Y \ (L ∪ H)
  have enough : N<M.card := by
    have := card_union_le L H
    have := card_le_card_sdiff_add_card (s:=Y) (t:=L ∪ H)
    unfold M
    omega
  have pos : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,hb,mb⟩ := M.exists_min_image Fin.val pos
  obtain ⟨e,he,me⟩ := M.exists_max_image Fin.val pos
  have := Ascent.width M b.val (e.val+1)
    (fun j hj => ⟨mb j hj,Nat.lt_succ_of_le (me j hj)⟩)
  obtain ⟨by',outb⟩ := mem_sdiff.mp hb
  obtain ⟨ey,oute⟩ := mem_sdiff.mp he
  exact ⟨a,b,e,z,ha,by',ey,hz,
    le_of_not_gt (fun h => outb (mem_union_left _ (mem_filter.mpr ⟨by',h⟩))),by omega,
    le_of_not_gt (fun h => oute (mem_union_right _ (mem_filter.mpr ⟨ey,h⟩)))⟩
#print axioms fourGaps

/-- A pointwise test for four intervals, and a uniform test independent
of the location of the selected sender. The second test is sharp for
the two cardinal bounds alone, attained at N=2R, s=6R+1 and |Y|=6R. -/
theorem four (Y : Finset (Fin n)) (N R : ℕ)
    (zone : ∀ y∈Y, c<y.val ∧ y.val<c+s)
    (many : N+R+s/2≤Y.card)
    (ok : 2*N<R+s/2 ∨ N+s≤8*R) (pos : 0<N) :
    ∃ a b e z : Fin n, a∈Y ∧ b∈Y ∧ e∈Y ∧ z∈Y ∧ a.val+N≤b.val ∧
      b.val+N≤e.val ∧ e.val+N≤z.val := by
  have := Ascent.width Y (c+1) (c+s) zone
  exact fourGaps Y N (by omega)
#print axioms four

end BurrP1.Twin.Spine.Detour
