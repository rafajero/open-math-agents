import BIEarly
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
theorem avoid (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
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
    (K : ℕ) (gain : r.val+(h+z)+z+(t+K)≤c)
    (je : j.val=r.val+s) (sm : j.val+1<c)
    (x : Fin n) (xe : x.val=j.val)
    (y : Fin n) (cy : c+s≤y.val+K) (yc : y.val<c+s) (start : c≤y.val) :
    ¬ A (P y) (P x) := by
  intro arc
  have few := Side.tipCount src
  have right := (reserves (r:=r) (i:=r) g j (h+z) le_rfl je prior (by omega)).2
  obtain ⟨B,eb,bp⟩ := DualRank.recover ori full bd b len hr rv low same src tt up x
    (by omega) (by omega) no y start (by omega) arc (by
      intro v l a ne hi;have := one v l a ne;omega)
  let E := inc A univ w \ used w g
  have pay : K+z-1 ≤ (E ∩ B).card := by
    have eq := card_sdiff_add_card_inter E B
    rw [xe,je] at eb
    unfold E at eq ⊢
    unfold used at eb eq ⊢
    omega
  apply crowded ori full bd b len hr rv low same src tt up one no j send prior bad total z pos lo budget h he width
  let H := univ.filter fun l : Fin n => y.val≤l.val ∧ l.val<j.val+(c-1-r.val)
  let F := univ.filter fun l : Fin n => j.val+(c-1-r.val)≤l.val ∧ A (P l) w
  have sub : E ∩ B ⊆ (H ∪ F).image P := by
    intro v hv
    obtain ⟨u,vb⟩ := mem_inter.mp hv
    obtain ⟨i,hi,_,e⟩ := bp v vb
    refine mem_image.mpr ⟨i,?_,e⟩
    by_cases a : i.val<j.val+(c-1-r.val)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,by
      rw [e];exact (mem_filter.mp (mem_sdiff.mp u).1).2⟩)
  have := Ascent.width H y.val (j.val+(c-1-r.val)) (fun _ h => (mem_filter.mp h).2)
  have := (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))
  change z≤F.card
  omega
#print axioms avoid
end BurrP1.Twin.Spine.Reserve
