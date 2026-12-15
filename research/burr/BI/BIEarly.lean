import BIChoice
import BIReserve
namespace BurrP1.Twin.Spine.Reserve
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
set_option maxHeartbeats 8500000
theorem crowded (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : c+(c-r.val-1)≤n)
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (up : DualRank.Upper r u)
    (one : Single r u) (no : ¬Trio.FitsHere A r u)
    (j : Fin c) (send : A (g j) w)
    (prior : (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t)
    (bad : (inc A univ w \ insert w (univ.image g)).card < t)
    (total : c+d ≤ (univ.filter fun i => A (g i) w).card+r.val/2+
       (inc A univ w \ insert w (univ.image g)).card)

    (z : ℕ) (pos : 1≤z) (lo : z≤t) (budget : d≤2*(t-z)+2)
    (h : ℕ) (he : h+z+1+(d-t)=r.val/2)
    (width : 3*(r.val+h+2)+4*t≤3*c+3)
    (late : z ≤ (univ.filter fun l : Fin n => j.val+(c-1-r.val)≤l.val ∧ A (P l) w).card) : False := by
  have few := Side.tipCount src
  obtain ⟨v,_,k,ke,kj,emit,pr,extra⟩ := earlier (r:=r) z pos lo j send prior
  obtain ⟨⟨Z,zc,zs⟩,right⟩ := reserves (t:=t-z) (r:=r) (i:=r) g k h le_rfl ke pr (by omega)
  let x : Fin n := ⟨r.val+v,by omega⟩
  let l : Fin n := ⟨r.val+v+1,by omega⟩
  have xe : x.val=r.val+v := rfl
  have xl : x.val+1=l.val := rfl
  have br (a : Fin n) (av : a.val=r.val+v) : A (P a) w := by
    rw [same a k (av.trans ke.symm)]
    exact emit
  have obs := reserveScarce ori full bd b len hr rv low same src tt one (by omega) br z Z zc zs x xe
    j (by rw [xe,←ke];exact extra) late lo no
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  obtain ⟨y,o,z,ys,sep,sep2,zs,ao,ay,az⟩ := separate P pi x l xl (by omega) xe (b.path _ _ xl) budget obs
  have recov := DualRank.recover ori full bd b len hr rv low same src tt up x (by omega) (by omega) no
  obtain ⟨B,eb,bp⟩ := recov y ys (by omega) ay (by
    intro v l a ne hi; have := one v l a ne;omega)
  obtain ⟨C,ec,cp⟩ := recov z (by omega) (by omega) az (by
    intro v l a ne hi; have := one v l a ne;omega)
  obtain ⟨D,ed,dp⟩ := recov o (by omega) (by omega) ao (by
    intro v l a ne hi; have := one v l a ne;omega)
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

#print axioms crowded
end BurrP1.Twin.Spine.Reserve
