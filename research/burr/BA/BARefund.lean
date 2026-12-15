import BABands
namespace BurrP1.Twin.Spine.Cross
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


variable {g : Fin c → V} {h : ℕ}
set_option maxHeartbeats 8700000 in
theorem refund (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (good : Wide.Good A f) (opt : Prefix.Optimal A f r g w)
    (no : ¬Trio.FitsHere A r u)
    (j : Fin c) (je : j.val=r.val+s)
    (prior : (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t)
    (bad : (inc A univ w \ insert w (univ.image g)).card < t)
    (total : c+t ≤ (univ.filter fun i => A (g i) w).card+h+1+
       (inc A univ w \ insert w (univ.image g)).card)
    (pair0 : Pair r i u s t h) (hi : r.val≤ i.val+s) :
    Retry.Paid A P r i s t := by
  by_contra miss
  obtain ⟨x,y,z,xe,ys,sep,cap,ay,az,sites⟩ := forcePair P (by omega) pair0 miss
  obtain ⟨small,wide,_⟩ := pair0
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  let M : Fin c := ⟨max r.val i.val,by omega⟩
  have mv : M.val=max r.val i.val := rfl
  have ub := (reserves g j h (i:=M) (by omega) je prior total).2
  have right : c ≤ M.val+h+2+(univ.filter fun l => i.val+s<l.val ∧ A (g l) w).card+
      (inc A univ w \ insert w (univ.image g)).card := by
    refine ub.trans (Nat.add_le_add_right (Nat.add_le_add_left (card_le_card ?_) _) _)
    intro v hv
    obtain ⟨a,l,e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,by omega,e⟩
  have recov := recover ori full bd b len hr rv low same src tt good opt x (by omega) (by omega) no
  obtain ⟨B,eb,bp⟩ := recov y ys (by omega) ay (by
    intro v l a ne ll; have := sites v l a ne ll;omega)
  obtain ⟨C,ec,cp⟩ := recov z (by omega) cap az sites
  let E := inc A univ w \ used w g
  have sub : E ⊆ (E \ B) ∪ (E \ C) := by
    intro v hv
    by_cases yv : v∈B
    · apply mem_union_right
      refine mem_sdiff.mpr ⟨hv,fun zv => ?_⟩
      obtain ⟨j,_,lt,ej⟩ := bp v yv
      obtain ⟨k,gt,_,ek⟩ := cp v zv
      have := congrArg Fin.val (pi (ej.trans ek.symm))
      omega
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,yv⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [←xe] at right
  unfold E at this
  unfold used at eb ec this
  omega


#print axioms refund

end BurrP1.Twin.Spine.Cross
