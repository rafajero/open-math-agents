import AWUpper
namespace BurrP1.Twin.Spine.ArmFree
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
omit [Fintype V] [DecidableRel A] in
theorem avoid (good : Wide.Good A f) (rr : 4≤r.val) (b : Frame A f r p w)
    (best : Best A f r p) (o l : Fin c) (O : o.val=0) (R : l.val+1=r.val) (ho : 1<f (p o)) : ¬ A (p l) w := by
  intro e
  obtain ⟨y,ey,py,hy,ny⟩ := lower good _ w ho
  let u (j : Fin c) : Fin c := ⟨j.val-1,by omega⟩
  let z (j : Fin c) := if j.val=0 then y else p (u j)
  have pos (j : Fin c) (a : 0<j.val) : (u j).val+1=j.val := by dsimp [u];omega
  have up (j : Fin c) : f y<f (p (u j)) := by
    by_cases g : o=u j
    · rwa [← g]
    exact hy.trans (b.mono _ _ (by omega))
  have eq : z r=p l := by unfold z;rw [if_neg (by omega),show u r=l by have := pos r (by omega);omega]
  have fr : Frame A f r z w := by
    refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [eq];exact e⟩
    · intro i;unfold z;split
      · have := b.cap o;omega
      have := b.cap (u i);have := pos i (by omega);omega
    · intro i;unfold z;split
      · exact py
      exact b.pos _
    · intro i j ij;unfold z;rw [if_neg (show j.val≠0 by omega)];split
      · exact up j
      exact b.mono _ _ (by dsimp [u];omega)
    · intro i;unfold z;split
      · exact ny
      exact b.sep _
    intro i j ij;unfold z;rw [if_neg (show j.val≠0 by omega)];split
    · rw [show u j=o by have := pos j (by omega);omega];exact ey
    exact b.path _ _ (by dsimp [u];omega)
  have := best _ _ fr
  rw [eq] at this;exact (b.mono l r (by omega)).not_ge this
#print axioms avoid

omit [DecidableRel A] in
theorem select (good : Wide.Good A f) (hr : 4≤r.val) (reach : ∃ v, c+r.val-2≤f v) :
    ∃ p w, Frame A f r p w ∧ Best A f r p ∧ Prefix.Optimal A f r p w := by
  let o : Fin c := ⟨0,by have := r.isLt;omega⟩
  let j : Fin c := ⟨1,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have E : l.val+1=r.val := by dsimp [l];omega
  obtain ⟨P,w,bp,bst,_⟩ := Notch.select good hr reach o j h l rfl rfl rfl E
  obtain ⟨p,b,fx,sm⟩ := Prefix.improve w P bp r.val le_rfl
  refine ⟨p,w,b,?_,sm⟩
  intro t y fr
  rw [fx r le_rfl]
  exact bst _ _ fr
#print axioms select

theorem frame (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) :
    ∃ f p w, Frame A f r p w ∧ Best A f r p ∧ Prefix.Optimal A f r p w ∧
      Wide.Good A f ∧ Unified.Full A (c+d-2) f := by
  let m := c+d-2
  have budget : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Unified.fullFork A ori (c:=c+r.val-2) (by omega) (by omega) ch
  obtain ⟨p,w,b,best,lex⟩ := ArmFree.select good hr reach
  exact ⟨f,p,w,b,best,lex,good,full⟩
#print axioms frame

theorem slots (ori : ∀ x y,A x y → ¬ A y x)
    (good : Wide.Good A f) (full : Unified.Full A m f) (budget : c+d=m+2)
    (hr : 4≤r.val) (b : Frame A f r p w) (best : Best A f r p)
    (lex : Prefix.Optimal A f r p w) (i : Fin c) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card + (if i.val<r.val then 1 else 0) := by
  split
  next lo =>
    by_cases hi : r.val≤f (p i)
    · exact Tier.highSlots ori good hr b best (Rich.Full.strong A (Unified.original A full))
        budget i lo hi
    exact Unified.lowSlots ori good full budget b lex i (by omega)
  exact upper ori full budget b (by omega) i (by omega)
#print axioms slots

theorem tipSlots (ori : ∀ x y,A x y → ¬ A y x)
    (good : Wide.Good A f) (full : Unified.Full A m f) (budget : c+d=m+2)
    (hr : 4≤r.val) (b : Frame A f r p w) (best : Best A f r p) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+(r.val-1)/2 := by
  have safe := Rich.reserve A (Rich.Full.strong A (Unified.original A full))
  let o : Fin c := ⟨0,by have := r.isLt;omega⟩
  let j : Fin c := ⟨1,by omega⟩
  let v : Fin c := ⟨r.val-2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have E : l.val+1=r.val := by dsimp [l];omega
  have J : v.val+1=l.val := by dsimp [v,l];omega
  exact Notch.tip ori good safe hr budget b best o j v l rfl rfl J E
    (ArmFree.avoid good hr b best o l rfl E)
#print axioms tipSlots
end BurrP1.Twin.Spine.ArmFree
