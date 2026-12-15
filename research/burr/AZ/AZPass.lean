import AZBand
namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}
theorem passGap (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+s)
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<R.val)
    (lex : Prefix.Optimal A f R P w)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (k : ℕ) (rk : r.val≤k) (small : k+1<c) (width : r.val+s<c)
    (edge : ∀ l h : Fin n, l.val=k → h.val=k+1+s → A (P h) (P l))
    (Z : Finset (Fin n)) (zc : Z.card=t)
    (send : ∀ j∈Z, k<j.val ∧ j.val≤k+s ∧ A (P j) w)
    (rest : ∀ z i, u z=Sum.inl i → i.val+1<c →
      k< i.val → Paid A P r i s t) :
    Trio.FitsHere A r u := by
  let idx (i : Fin c) : Fin n := ⟨if i.val≤k then i.val else i.val+s,by split <;> omega⟩
  have lt (i : Fin c) (h : i.val≤k) : (idx i).val=i.val := if_pos h
  have gt (i : Fin c) (h : k< i.val) : (idx i).val=i.val+s := if_neg (by omega)
  have inj : Function.Injective idx := by
    intro i j h;have := congrArg Fin.val h;dsimp only [idx] at this;split_ifs at this <;> omega
  have path (i j : Fin c) (ij : i.val+1=j.val) : A (P (idx j)) (P (idx i)) := by
    by_cases z : i.val=k
    · exact edge _ _ (by rw [lt i z.le,z]) (by rw [gt j (by omega)];omega)
    apply b.path
    dsimp only [idx];split_ifs <;> omega
  have br : A (P (idx r)) w := by rw [show idx r=R from Fin.ext ((lt r rk).trans rv.symm)];exact b.br
  apply Side.fill ori full bd b len hr rv src tt idx inj path br Z zc (fun j h => (send j h).2.2)
  · intro j h i e
    obtain ⟨g,l,_⟩ := send j h
    have := congrArg Fin.val e;dsimp only [idx] at this;split at this <;> omega
  · intro i h;exact ⟨gt i (by omega),by omega⟩
  intro z i e h B size
  by_cases ik : i.val≤k
  · let emb := Fin.castLE (by omega : c≤n)
    have ei : idx i=emb i := Fin.ext (lt i ik)
    rw [ei]
    apply prefixPay ori good full bd b (by omega) (by omega) i (k+1) (by omega) (by omega) (by omega) lex (by omega) B size
      (mem_union_left _ (mem_insert_self _ _))
    intro j hj
    let v : Fin c := ⟨j.val,by omega⟩
    have eq : idx v=j := Fin.ext (lt v (show j.val≤k by omega))
    apply mem_union_left
    exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_univ _,congrArg P eq⟩)
  have sub : B⊆insert w (univ.image P) := by
    intro v hv
    rcases mem_union.mp hv with a|a
    · rcases mem_insert.mp a with e|e
      · subst v;exact mem_insert_self _ _
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      exact mem_insert_of_mem (mem_image_of_mem P (mem_univ (idx j)))
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact mem_insert_of_mem (mem_image_of_mem P (mem_univ j))
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have incl : univ.image (P ∘ idx) ⊆ B := (subset_insert _ _).trans subset_union_left
  obtain ⟨l,e',il,le,ec,miss,cost⟩ := rest z i e h (by omega)
  have atI := gt i (by omega)
  apply slots ori full bd b len (by omega) _ atI (pi.comp inj) path rfl B incl sub size 1
      (by omega) low (l+s) (e'+s) (by omega) (by omega) (by omega)
  · intro y hy hv; exact miss _ y atI hy hv
  omega

#print axioms passGap

end BurrP1.Twin.Spine.Retry
