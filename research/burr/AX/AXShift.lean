import AXBook
import AXLower
import AXTop
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/-- Move the window forward by t+1. Positions 1 to t become the
    booked tip leaves. Position 0 is available to the other requests. -/
theorem shift (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (budget : c+d=m+2) (hr : 4≤r.val)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (positive : 1≤t) (few : t<d)
    (size : c+t+1=n) (space : r.val+t+1<c)
    {R : Fin n} (rv : R.val=r.val) {P : Fin n → V}
    (b : Frame A f R P w) (qp : Frame A f r p w) (best : Best A f r p)
    (same : ∀ i : Fin c, P (Fin.castLE (by omega : c≤n) i)=p i)
    (sheet : ∀ j : Fin n, 0<j.val → j.val<c → A (P j) w ∧ f (P j)=R.val-1+j.val) :
    Trio.FitsHere A r u := by
  let o : Fin n := ⟨0,by omega⟩
  have oz : o.val=0 := rfl
  let idx (j : Fin c) : Fin n := ⟨j.val+t+1,by omega⟩
  have step (j : Fin c) : (idx j).val=j.val+t+1 := rfl
  let g := P ∘ idx
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have gi : Function.Injective g := pi.comp (by
    intro i j h;have := congrArg Fin.val h;rw [step,step] at this;omega)
  let B := (insert w (univ.image P)).erase (P o)
  let U := insert w (univ.image g)
  have sub : U ⊆ B := by
    intro v hv
    rcases mem_insert.mp hv with e|e
    · subst v;exact mem_erase.mpr ⟨(b.sep o).symm,mem_insert_self _ _⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact mem_erase.mpr ⟨fun e => by have := pi (show P (idx j)=P o from e);have := step j;omega,
      mem_insert_of_mem (mem_image_of_mem P (mem_univ (idx j)))⟩
  let H := univ.filter fun j : Fin n => 1≤j.val ∧ j.val≤t
  let Z := H.image P
  have total : Z.card=(tips u).card := by
    rw [card_image_of_injective _ pi,tt]
    have img : H.image Fin.val = Icc 1 t := by
      ext z
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_Icc.mpr (mem_filter.mp hj).2
      intro h
      obtain ⟨l,h'⟩ := mem_Icc.mp h
      exact mem_image.mpr ⟨⟨z,by omega⟩,mem_filter.mpr ⟨mem_univ _,l,h'⟩,rfl⟩
    rw [←card_image_of_injective H Fin.val_injective,img,Nat.card_Icc];omega
  have excl : Z⊆B := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have := (mem_filter.mp hj).2.1
    exact mem_erase.mpr ⟨fun e => by have := pi e;omega,
      mem_insert_of_mem (mem_image_of_mem P (mem_univ j))⟩
  have tipok : Z⊆inc A univ w \ U := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨a,z⟩ := (mem_filter.mp hj).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sheet j a (by omega)).1⟩,fun e => ?_⟩
    obtain ⟨k,_,h⟩ := mem_image.mp ((mem_insert.mp e).resolve_left (b.sep j))
    have := pi (show P (idx k)=P j from h)
    have := step k;omega
  let L (i : Fin c) := inc A univ (g i) \ B
  let F (z : Fin d) := Sum.elim L (fun _ => Z) (u z)
  have path (z) (h : z∉tips u) : ∃ i, u z=Sum.inl i := by
    cases a : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr v => exact False.elim (h (mem_filter.mpr ⟨mem_univ _,a⟩))
  have rest (i : Fin c) : d-t-1≤(L i).card := by
    let j := idx i
    have ji : j.val=i.val+t+1 := rfl
    suffices d-t-1 ≤ (inc A univ (P j) \ insert w (univ.image P)).card from
      this.trans (card_le_card (sdiff_subset_sdiff Subset.rfl (erase_subset _ _)))
    have amt : n+(d-t-1)=m+2 := by omega
    by_cases hi : R.val≤j.val
    · exact ArmFree.upper ori full amt b (by omega) _ hi
    obtain ⟨e,h⟩ := sheet j (by omega) (by omega)
    let k : Fin c := ⟨j.val,by omega⟩
    have eq : P j=p k := same k
    have kv : k.val=j.val := rfl
    have lower := lowerFull ori good hr qp best
      (Rich.Full.strong A (Unified.original A full)) budget k (by omega)
      (by rw [←eq];omega) (by rw [←eq];exact ori _ _ e)
    let K := univ.filter fun v : Fin n => c≤v.val
    have width := Ascent.width K c n (fun v hv => ⟨(mem_filter.mp hv).2,v.isLt⟩)
    let X := inc A univ (p k) \ insert w (univ.image p)
    let Y := inc A univ (P j) \ insert w (univ.image P)
    have rem : X ⊆ Y ∪ K.image P := by
      intro x hx
      by_cases new : x∈insert w (univ.image P)
      · have old := (mem_sdiff.mp hx).2
        obtain ⟨v,_,rfl⟩ := mem_image.mp ((mem_insert.mp new).resolve_left (by
          rintro rfl;exact old (mem_insert_self _ _)))
        by_cases far : c≤v.val
        · exact mem_union_right _ (mem_image_of_mem P (mem_filter.mpr ⟨mem_univ _,far⟩))
        have ea : P v=p ⟨v.val,by omega⟩ := same ⟨v.val,by omega⟩
        exact False.elim (old (mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,ea.symm⟩)))
      exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [eq];exact (mem_sdiff.mp hx).1,new⟩)
    have := (card_le_card rem).trans (card_union_le _ _)
    have := card_image_le (s:=K) (f:=P)
    change d≤X.card at lower
    change d-t-1≤Y.card
    omega
  have slots (z) (hz : z∉tips u) : Fintype.card (Fin d) ≤ (F z).card+(tips u).card+1 := by
    obtain ⟨i,hi⟩ := path z hz
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,hi]]
    have := rest i;omega
  have top : ∃ z, z∉tips u ∧ Fintype.card (Fin d) ≤ (F z).card+(tips u).card := by
    obtain ⟨z,i,e,h⟩ := src
    refine ⟨z,by simp [tips,e],?_⟩
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    have bd := surplus ori full (by omega : n+(d-t-1)=m+2) b (by omega) o (idx i) oz
      (by rw [step];omega)
    change d-t-1+1 ≤ (L i).card at bd
    omega
  obtain ⟨l,li,le⟩ := book F (tips u) Z total (fun z hz => by
    have := (mem_filter.mp hz).2; simp [F,this]) (fun z hz => by
    obtain ⟨i,e⟩ := path z hz
    rw [show F z=L i by simp [F,e]]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (excl b)) slots top
  refine ⟨g,w,l,gi,fun i => b.sep _,fun i j h => b.path _ _ (by rw [step,step];omega),
    (sheet (idx r) (by rw [step];omega) (by rw [step];omega)).1,li,fun z => ?_⟩
  have e := le z
  cases v : u z with
  | inl i =>
    simp only [F,v,Sum.elim_inl] at e
    exact sdiff_subset_sdiff Subset.rfl sub e
  | inr v' =>
    simp only [F,v,Sum.elim_inr] at e
    exact tipok e
#print axioms shift
end BurrP1.Twin.Spine.Side
