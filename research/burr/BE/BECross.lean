import BEGuard
namespace BurrP1.Twin.Spine.ArcBand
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
theorem crossed (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (he : h=(r.val-1)/2-(d-t)) (hp : 1≤h)
    (one : Sites r i u) (ri : r.val≤ i.val) (budget : d≤2*t+2)
    (far : i.val+t+h+1<c) (wide : 3*(i.val+(r.val/2-(d-t)))+4*t≤3*c) : Trio.FitsHere A r u := by
  by_contra no
  have up : DualRank.Upper r u := by
    intro z j e
    by_cases last : j.val+1<c
    · rcases one z j e last with eq|⟨hi,_⟩ <;> omega
    omega
  obtain ⟨f,w,P,R,g,s,j,full,b,rv,bg,bad,total,same,st,sl,je,send,prior,low⟩ :=
    DualRank.locate (n:=c+(c-r.val-1)) ori chi (by omega) (by omega) up hr src tt few
      (L:=t+h) (by omega) (by omega) no
  have bd : c+d=c+d-2+2 := by omega
  obtain ⟨⟨Z,zc,zs⟩,right⟩ := reserves g j (r.val/2-(d-t)-1) ri je prior (by omega)
  let n := c+(c-r.val-1)
  let x : Fin n := ⟨i.val+s,by unfold n;omega⟩
  let l : Fin n := ⟨i.val+s+1,by unfold n;omega⟩
  have xe : x.val=i.val+s := rfl
  have xl : x.val+1=l.val := rfl
  have br (k : Fin n) (kv : k.val=r.val+s) : A (P k) w := by
    rw [same k j (kv.trans je.symm)];exact send
  have obs := ArcBand.scarce ori full bd b rfl hr rv low same src tt one ri (by omega) br Z zc zs x xe no
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  obtain ⟨y,o,z,ys,sep,sep2,zs,ao,ay,az⟩ := separate P pi x l xl (by omega) xe (b.path _ _ xl) budget obs
  have recov := DualRank.recover ori full bd b le_rfl hr rv low same src tt up x (by omega) (by omega) no
  obtain ⟨B,eb,bp⟩ := recov y ys (by omega) ay (by
    intro v l a ne hi; rcases one v l a ne with eq|⟨_,room⟩ <;> omega)
  obtain ⟨C,ec,cp⟩ := recov z (by omega) (by omega) az (by
    intro v l a ne hi; rcases one v l a ne with eq|⟨_,room⟩ <;> omega)
  obtain ⟨D,ed,dp⟩ := recov o (by omega) (by omega) ao (by
    intro v l a ne hi; rcases one v l a ne with eq|⟨_,room⟩ <;> omega)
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
  have sum : (E ∩ B ∪ E ∩ D ∪ E ∩ C) ⊆ E :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have count := card_le_card sum
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨disj y z B C (by omega) bp cp,disj o z D C sep2 dp cp⟩),
    card_union_of_disjoint (disj y o B D sep bp dp)] at count
  have eqB := card_sdiff_add_card_inter E B
  have eqC := card_sdiff_add_card_inter E C
  have eqD := card_sdiff_add_card_inter E D
  rw [xe] at eb ec ed
  unfold E at count eqB eqC eqD
  unfold used at eb ec ed count eqB eqC eqD
  omega

#print axioms crossed

end BurrP1.Twin.Spine.ArcBand
