import DriftJoin
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s : ℕ}

-- l incoming leaves at the fork, t incoming leaves at the extra tip.
def Enough (r a l t : ℕ) :=
  let B := l+t+fee r-1
  let L := t+r-(l+1)
  let J := B+L
  let F := fee r+J-t
  l+t+fee r ≤ a ∧ L ≤ a ∧ l+F ≤ a ∧ J+(l+F-1) ≤ a+2*(l+t)

set_option maxHeartbeats 3400000 in
theorem solve (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (arm : 0<a)
    (wide : Enough r.val a l t) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) :
    ContainsSubdigraph D (Relay.target r l t) := by
  let B := l+t+fee r.val-1
  let L := t+r.val-(l+1)
  let J := B+L
  let F := fee r.val+J-t
  change l+t+fee r.val ≤ a ∧ L ≤ a ∧ l+F ≤ a ∧ J+(l+F-1) ≤ a+2*(l+t) at wide
  obtain ⟨fit,up,fit',end'⟩ := wide
  have ba : B<a := by unfold B;omega
  let R : Fin n := ⟨r.val,by omega⟩
  have rr : R.val=r.val := rfl
  obtain ⟨g,w,gi,sep,path,br,bounds,wp,wh,mono,_⟩ :=
    Jump.forkTrace A ok.path R (by omega) reach
  have cap (i : Fin n) : 0 < f (g i) ∧ f (g i) ≤ i.val+r.val :=
    ⟨(bounds i).1,(bounds i).2.1⟩
  have inj : Function.Injective g := Function.Injective.of_comp gi
  have raw := stock A ori R (j:=0) (R:=r.val) (a:=a) (d:=l+t) rr pos (by omega)
    (by omega) g w f ok gi path cap mono br
  obtain ⟨h,hi,hr,span,gaps,pe,slots⟩ := sectionOf A r R len arm (j:=0) rr fit
    (by unfold B at ba;omega) g inj path (by simpa using raw)
  let p := g ∘ h
  have pr : p r=g R := by simp [p,hr]
  have branch : A (p r) w := pr.symm ▸ br
  by_cases done : t ≤ (inc A univ w \ univ.image p).card
  · refine ready D A ori sub r p w (inj.comp hi) (fun _ => sep _) pe branch done ?_
    rw [pr]
    exact slots.trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right))
  obtain ⟨i,lo,high,hit,count⟩ := lastHit A r p w branch L (by omega)
  let U := inc A univ w ∩ (univ.filter fun z : Fin c => z.val+r.val < i.val).image p
  have big : t ≤ U.card := by
    have mass := tipStock A f ok w wp (j:=r.val) wh (c:=c) (d:=l+t) budget
    change (inc A univ w).card+L ≤ c+(inc A univ w \ univ.image p).card+U.card at count
    unfold L at count
    omega
  let K := h i
  let j := K.val-r.val
  have bound : j ≤ J := by
    have x : K.val ≤ i.val+B := by simpa only [zero_add] using (span i).2
    unfold j J;omega
  have idx : K.val=r.val+j := by
    have x : i.val ≤ K.val := by simpa only [zero_add] using (span i).1
    unfold j;omega
  have credit : fee r.val+j ≤ F+t := by unfold F;omega
  have cost : j ≤ a+(l+t) := by omega
  have second := stock A ori K idx pos (a:=a) (d:=l+t) (by omega) cost g w f ok gi path cap mono hit
  refine changeFork D A ori sub r K len arm idx fit' (by omega) g inj path
    (by omega) w sep hit U big inter_subset_left ?_
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
  have sm := (mem_filter.mp hz).2
  refine ⟨h z,?_,rfl⟩
  have key : i.val+(h z).val ≤ z.val+K.val := gaps z i (by omega)
  omega
#print axioms solve
end BurrP1.Twin.Spine.Drift
