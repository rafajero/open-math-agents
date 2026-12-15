import AXBooked
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
variable {s : ℕ} {R : Fin n} {P : Fin n → V}

/-- Use an arbitrary initial block of senders, even with gaps, as the
    leaves at w. This costs one unit in the *doubled* estimate per shift. -/
theorem move (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+s)
    (hr : 4≤r.val) (rv : R.val=r.val) (room : r.val+s<c)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (idx : Fin c → Fin n) (step : ∀ i, (idx i).val=i.val+s)
    (br : A (P (idx r)) w)
    (Z : Finset (Fin n)) (zc : Z.card=t) (early : ∀ j∈Z,j.val<s ∧ A (P j) w)
    (cost : ∀ z i, u z=Sum.inl i → r.val+s≤ i.val+2*t+2) :
    Trio.FitsHere A r u := by
  let g := P ∘ idx
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have gi : Function.Injective g := pi.comp (by
    intro i j h;have := congrArg Fin.val h;rw [step,step] at this;omega)
  have path (i j : Fin c) (h : i.val+1=j.val) : A (g j) (g i) :=
    b.path _ _ (by rw [step,step];omega)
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
    obtain ⟨a,e⟩ := early _ hj
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,fun h => ?_⟩
    obtain ⟨k,_,h⟩ := mem_image.mp ((mem_insert.mp h).resolve_left (b.sep j))
    have := pi (show P (idx k)=P j from h)
    have := step k;omega
  let L (i : Fin c) := inc A univ (g i) \ B
  let F (z : Fin d) := Sum.elim L (fun _ => Q) (u z)
  have get (z) (h : z∉tips u) : ∃ i, u z=Sum.inl i := by
    cases a : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr v => exact False.elim (h (mem_filter.mpr ⟨mem_univ _,a⟩))
  have slots (z) (hz : z∉tips u) : Fintype.card (Fin d) ≤ (F z).card+(tips u).card+1 := by
    obtain ⟨i,e⟩ := get z hz
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    exact bookedSlots ori full bd b len (by omega) _ (step i) gi path rfl B incl bound size 1
      (by omega) (by have := cost z i e;omega)
  have top : ∃ z, z∉tips u ∧ Fintype.card (Fin d) ≤ (F z).card+(tips u).card := by
    obtain ⟨z,i,e,h⟩ := src
    refine ⟨z,by simp [tips,e],?_⟩
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    exact bookedSlots ori full bd b len (by omega) _ (step i) gi path rfl B incl bound size 0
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
#print axioms move
end BurrP1.Twin.Spine.Side
