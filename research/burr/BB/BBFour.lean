import BBWidth
namespace BurrP1.Twin.Spine.Detour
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


variable {h : ℕ}
set_option maxHeartbeats 8500000 in
theorem quadruple (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (he : h=(r.val-1)/2-(d-t)) (hp : 1≤h)
    (one : Single i u) (ri : r.val≤ i.val) (budget : d≤2*t+2)
    (far : i.val+t+h+1<c) (wide : 4*(i.val+h+1)+5*t≤4*c)
    (arm : c-1-i.val+8*d≤16*t+24) : Trio.FitsHere A r u := by
  by_contra no
  obtain ⟨f,w,P,R,g,s,j,good,full,b,rv,bg,opt,same,st,sl,je,send,prior,low⟩ :=
    locate ori chi hr src tt few (L:=t+h) (by omega) (by omega) no
  have bd : c+d=c+d-2+2 := by omega
  obtain ⟨bad,total⟩ := external ori good full bd hr src tt few no bg opt low h he hp
  obtain ⟨⟨Z,zc,zs⟩,right⟩ := reserves g j h ri je prior total
  let n := c+(c-r.val-1)
  let x : Fin n := ⟨i.val+s,by unfold n;omega⟩
  let l : Fin n := ⟨i.val+s+1,by unfold n;omega⟩
  have xe : x.val=i.val+s := rfl
  have xl : x.val+1=l.val := rfl
  have br (k : Fin n) (kv : k.val=r.val+s) : A (P k) w := by
    rw [same k j (kv.trans je.symm)];exact send
  have obs := scarce ori full bd b rfl hr rv low same src tt one ri (by omega) br Z zc zs x xe no
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj

  obtain ⟨Y,zone,many⟩ := openings P pi x l xl (by omega) xe (b.path _ _ xl) 0 obs
  obtain ⟨y,o,z,v,hy,ho,hz,hv,yo,oz,zv⟩ :=
    four (c:=c) (s:=s) Y (c-1-x.val) (2*t+3-d)
      (fun j hj => ⟨(zone j hj).1,(zone j hj).2.1⟩) (by omega) (.inr (by omega)) (by omega)
  have back := recover ori full bd b rfl hr rv low same src tt good opt x (by omega) (by omega) no
  have recov (j : Fin n) (ha : j∈Y) := back j (zone j ha).1.le
    (by have := (zone j ha).2.1;omega) (zone j ha).2.2 (by
      intro a l eq ne hi; have := one a l eq ne;omega)
  obtain ⟨B,eb,bp⟩ := recov y hy
  obtain ⟨C,ec,cp⟩ := recov o ho
  obtain ⟨D,ed,dp⟩ := recov z hz
  obtain ⟨F,ef,fp⟩ := recov v hv
  let E := inc A univ w \ used w g
  have disj (y z : Fin n) (Y Z : Finset V) (gap : y.val+(c-1-x.val)≤z.val)
      (by0 : ∀ v∈Y,∃ a : Fin n,y.val≤a.val ∧ a.val<y.val+(c-1-x.val) ∧ P a=v)
      (bz0 : ∀ v∈Z,∃ a : Fin n,z.val≤a.val ∧ a.val<z.val+(c-1-x.val) ∧ P a=v) :
      Disjoint (E ∩ Y) (E ∩ Z) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨j,_,lt,ej⟩ := by0 v (mem_inter.mp hv).2
    obtain ⟨k,gt,_,ek⟩ := bz0 v (mem_inter.mp hw).2
    have := congrArg Fin.val (pi (ej.trans ek.symm))
    omega

  have sum : (E ∩ B ∪ E ∩ C) ∪ (E ∩ D ∪ E ∩ F) ⊆ E :=
    union_subset (union_subset inter_subset_left inter_subset_left)
      (union_subset inter_subset_left inter_subset_left)
  have count := card_le_card sum
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨disj y z B D (by omega) bp dp,disj y v B F (by omega) bp fp⟩,
     Finset.disjoint_union_right.mpr ⟨disj o z C D oz cp dp,disj o v C F (by omega) cp fp⟩⟩),
    card_union_of_disjoint (disj y o B C yo bp cp),
    card_union_of_disjoint (disj z v D F zv dp fp)] at count
  have eqB := card_sdiff_add_card_inter E B
  have eqC := card_sdiff_add_card_inter E C
  have eqD := card_sdiff_add_card_inter E D
  have eqF := card_sdiff_add_card_inter E F
  rw [xe] at eb ec ed ef
  unfold E at count eqB eqC eqD eqF
  unfold used at eb ec ed ef count eqB eqC eqD eqF
  omega

#print axioms quadruple

end BurrP1.Twin.Spine.Detour
