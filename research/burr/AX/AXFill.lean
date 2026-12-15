import AXSplit
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

variable {s : ℕ} {R : Fin n} {P : Fin n → V}
omit [Fintype V] [DecidableRel A] in
theorem trim (b : Frame A f R P w) (le : c≤n)
    (rv : r.val=R.val) (low : f w<2*R.val-1) :
    Frame A f r (P ∘ Fin.castLE le) w := by
  refine ⟨b.wp,by omega,fun i => ?_,fun _ => b.pos _,fun _ _ h => b.mono _ _ h,
    fun _ => b.sep _,fun _ _ h => b.path _ _ h,?_⟩
  · rw [rv];exact b.cap (Fin.castLE le i)
  simp only [Function.comp_apply,show Fin.castLE le r=R from Fin.ext rv]
  exact b.br
#print axioms trim

/-- A reserve on a prefix pays for any continuation of the same size,
    even across an arbitrarily long chord. -/
theorem front (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (hr : 1≤R.val)
    (low : f w<2*R.val-1) (i : Fin c) (high : R.val≤ i.val)
    (le : c≤n) (B : Finset V) (size : B.card≤c+1+t) (tip : w∈B)
    (left : ∀ j : Fin n, j.val≤ i.val → P j∈B) :
    d≤(inc A univ (P (Fin.castLE le i)) \ B).card+t := by
  let k := i.val+1
  have ke : k=i.val+1 := rfl
  let J : Fin k := ⟨R.val,by omega⟩
  let I : Fin k := ⟨i.val,by omega⟩
  have ji : J.val=R.val := rfl
  have ii : I.val=i.val := rfl
  let emb := Fin.castLE (by omega : k≤n)
  let Q := P ∘ emb
  have frame : Frame A f J Q w := trim b (by omega) ji low
  have est := ArmFree.upper ori full (d:=d+(c-k)) (by omega) frame (by omega) I (by omega)
  let C := insert w (univ.image Q)
  have sub : C⊆B := by
    apply insert_subset tip
    intro v hv;obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact left (emb j) (show j.val≤ i.val from by omega)
  have ct : C.card=k+1 := by
    have ne : w∉univ.image Q := by
      intro h;obtain ⟨j,_,eq⟩ := mem_image.mp h;exact frame.sep j eq
    unfold C;rw [card_insert_of_notMem ne,card_image_of_injective _ (Function.Injective.of_comp
      frame.base.inj : Function.Injective Q),card_univ,Fintype.card_fin]
  let X := inc A univ (Q I)
  have sd : X \ C ⊆ (X \ B) ∪ (B \ C) := by
    intro v hv
    obtain ⟨a,e⟩ := mem_sdiff.mp hv
    by_cases h : v∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,e⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,h⟩)
  have := (card_le_card sd).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card sub
  change d+(c-k)≤(X \ C).card at est
  change d≤(X \ B).card+t
  omega
#print axioms front

theorem fill (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+s)
    (hr : 4≤r.val) (rv : R.val=r.val)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (idx : Fin c → Fin n) (strict : Function.Injective idx)
    (path : ∀ i j : Fin c, i.val+1=j.val → A (P (idx j)) (P (idx i)))
    (br : A (P (idx r)) w)
    (Z : Finset (Fin n)) (zc : Z.card=t) (send : ∀ j∈Z, A (P j) w)
    (ex : ∀ j∈Z,∀ i,idx i≠j)
    (last : ∀ i : Fin c, i.val+1=c → (idx i).val=i.val+s ∧ r.val+s≤ i.val+2*t)
    (rest : ∀ z i, u z=Sum.inl i → i.val+1<c →
      let B := insert w (univ.image (P ∘ idx)) ∪ Z.image P
      B.card≤c+1+t → d≤(inc A univ (P (idx i)) \ B).card+t+1) :
    Trio.FitsHere A r u := by
  let g := P ∘ idx
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have gi : Function.Injective g := pi.comp strict
  let U := insert w (univ.image g)
  let Q := Z.image P
  let B := U ∪ Q
  have total : Q.card=t := by unfold Q;rw [card_image_of_injective _ pi,zc]
  have sub : U⊆B := subset_union_left
  have incl : univ.image g⊆B := (subset_insert _ _).trans sub
  have excl : Q⊆B := subset_union_right
  have bound : B ⊆ insert w (univ.image P) := by
    intro v hv
    rcases mem_union.mp hv with a|a
    · rcases mem_insert.mp a with e|e
      · subst v;exact mem_insert_self _ _
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact mem_insert_of_mem (mem_image_of_mem P (mem_univ (idx i)))
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact mem_insert_of_mem (mem_image_of_mem P (mem_univ j))
  have size : B.card≤c+1+t := by
    have x : U.card≤c+1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (by simp : (univ : Finset (Fin c)).card≤c)) _)
    have := card_union_le U Q;unfold B;omega
  have tipok : Q⊆inc A univ w \ U := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,send j hj⟩,fun h => ?_⟩
    obtain ⟨k,_,h⟩ := mem_image.mp ((mem_insert.mp h).resolve_left (b.sep j))
    exact ex j hj k (pi h)
  let L (i : Fin c) := inc A univ (g i) \ B
  let F (z : Fin d) := Sum.elim L (fun _ => Q) (u z)
  have get (z) (h : z∉tips u) : ∃ i, u z=Sum.inl i := by
    cases a : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr v => exact False.elim (h (mem_filter.mpr ⟨mem_univ _,a⟩))
  have slots (z) (hz : z∉tips u) : Fintype.card (Fin d) ≤ (F z).card+(tips u).card+1 := by
    obtain ⟨i,e⟩ := get z hz
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    by_cases h : i.val+1=c
    · obtain ⟨step,cost⟩ := last i h
      exact bookedSlots ori full bd b len (by omega) _ step gi path rfl B incl bound size 1
        (by omega) (by omega)
    exact rest z i e (by omega) size
  have top : ∃ z, z∉tips u ∧ Fintype.card (Fin d) ≤ (F z).card+(tips u).card := by
    obtain ⟨z,i,e,h⟩ := src
    refine ⟨z,by simp [tips,e],?_⟩
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    obtain ⟨step,cost⟩ := last i h
    exact bookedSlots ori full bd b len (by omega) _ step gi path rfl B incl bound size 0
      (by omega) (by omega)
  obtain ⟨l,li,le⟩ := book F (tips u) Q (total.trans tt.symm) (fun z hz => by
    have := (mem_filter.mp hz).2; simp [F,this]) (fun z hz => by
    obtain ⟨i,e⟩ := get z hz
    rw [show F z=L i by simp [F,e]]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (excl b)) slots top
  refine ⟨g,w,l,gi,fun i => b.sep _,path,br,li,fun z => ?_⟩
  have e := le z
  cases v : u z with
  | inl i =>
    simp only [F,v,Sum.elim_inl] at e
    exact sdiff_subset_sdiff Subset.rfl sub e
  | inr v' =>
    simp only [F,v,Sum.elim_inr] at e
    exact tipok e
#print axioms fill
end BurrP1.Twin.Spine.Side
