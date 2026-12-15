import BCPath
/- Adapted from BATail.lean for the extended path. -/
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


variable {g : Fin c → V}

theorem longRecover (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : c+(c-r.val-1)≤n)
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (good : Wide.Good A f) (opt : Prefix.Optimal A f r g w)
    (x : Fin n) (rk : r.val≤x.val) (sm : x.val+1<c) (no : ¬Trio.FitsHere A r u)
    (y : Fin n) (cy : c≤y.val) (yc : r.val+y.val≤c+x.val) (arc : A (P y) (P x))
    (sites : ∀ z j,u z=Sum.inl j → j.val+1<c → x.val<j.val → r.val+y.val≤j.val+x.val+3) :
    ∃ B : Finset V,
      (univ.filter fun l => x.val<l.val ∧ A (g l) w).card+
        ((inc A univ w \ used w g) \ B).card < t ∧
      ∀ v∈B, ∃ j : Fin n,y.val≤j.val ∧ j.val<y.val+(c-1-x.val) ∧ P j=v := by
  let h := Fin.castLE (by omega : c≤n)
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have gi : Function.Injective g := by
    intro a v eq
    exact Fin.ext (congrArg (@Fin.val n) (pi (show P (h a)=P (h v) by rw [same _ a rfl,same _ v rfl,eq])))
  obtain ⟨q,hq,left,right,pay⟩ := jump (s:=0) ori full bd b hr rv low x.val (by omega) (by omega)
    x y rfl (by omega) arc (by omega) (by omega)
    (fun j hj => by rw [show j=R from Fin.ext (by omega)];exact b.br)
  let B := (univ.filter fun l : Fin c => x.val<l.val).image q
  have tail : ∀ v∈B, ∃ j : Fin n,y.val≤j.val ∧ j.val<y.val+(c-1-x.val) ∧ P j=v := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    obtain ⟨j,je,eq⟩ := right l (mem_filter.mp hl).2
    exact ⟨j,by omega,by omega,eq.symm⟩
  refine ⟨B,lt_of_not_ge (fun enough => no ?_),tail⟩
  apply complete hq.inj hq.sep hq.path hq.br src
  · intro z j e
    split
    next nj =>
      by_cases le : j.val≤x.val
      · rw [left j (h j) le rfl]
        apply Rebook.prefixPay (t:=0) ori good full bd b (by omega) (by omega) j
          (x.val+1) (by omega) (by omega) (by omega) (Rebook.lift b rv low (by omega) same opt)
          (by omega) (used w q) (cost w q) (mem_insert_self _ _)
        intro l hl
        let v : Fin c := ⟨l.val,by omega⟩
        exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_univ _,left v l (show l.val≤x.val by omega) rfl⟩)
      exact pay j (by omega) (sites z j e nj (by omega))
    next nj => exact hq.last _ (by omega)
  let Z := univ.filter fun l => x.val<l.val ∧ A (g l) w
  let E := inc A univ w \ used w g
  have free : Disjoint (Z.image g) (E \ B) := by
    apply Finset.disjoint_left.mpr
    intro v hv he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp he).1).2 (mem_insert_of_mem (mem_image_of_mem g (mem_univ _)))
  have sub : Z.image g ∪ (E \ B) ⊆ inc A univ w \ used w q := by
    intro v hv
    rcases mem_union.mp hv with hit|hit
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hit
      obtain ⟨_,gt,ar⟩ := mem_filter.mp hl
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ar⟩,fun h0 => ?_⟩
      rw [←same (h l) l rfl] at h0
      obtain ⟨j,_,e⟩ := mem_image.mp ((mem_insert.mp h0).resolve_left (b.sep _))
      by_cases tiny : j.val≤x.val
      · rw [left j (h j) tiny rfl] at e
        have : j.val=l.val := congrArg (@Fin.val n) (pi e)
        omega
      obtain ⟨k,ke,eq⟩ := right j (by omega)
      rw [eq] at e
      have : k.val=l.val := congrArg (@Fin.val n) (pi e)
      omega
    obtain ⟨he,hb⟩ := mem_sdiff.mp hit
    obtain ⟨a,ne⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨a,fun hm => ?_⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left
      (by intro eq;exact ne (mem_insert.mpr (.inl eq))))
    by_cases tiny : j.val≤x.val
    · rw [left j (h j) tiny rfl,same (h j) j rfl] at ne
      exact ne (mem_insert_of_mem (mem_image_of_mem g (mem_univ _)))
    exact hb (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  rw [tt]
  have est := card_le_card sub
  rw [card_union_of_disjoint free,card_image_of_injective _ gi] at est
  exact enough.trans est

#print axioms longRecover

end BurrP1.Twin.Spine.Packing
