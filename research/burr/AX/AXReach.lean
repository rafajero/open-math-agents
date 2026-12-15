import AXShift
import AXRigid
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

omit [Fintype V] [DecidableRel A] in
theorem prolong {P : Fin n → V} {R : Fin n} (b : Frame A f R P w)
    (rv : R.val=r.val) (le : c≤n)
    (small : Frame A f r p w)
    (agree : ∀ j : Fin c, r.val≤j.val → p j=P (Fin.castLE le j)) :
    ∃ g, Frame A f R g w ∧ ∀ i : Fin c, g (Fin.castLE le i)=p i := by
  let g (i : Fin n) := if h : i.val<c then p ⟨i.val,h⟩ else P i
  have left (j : Fin c) : g (Fin.castLE le j)=p j := by simp [g]
  have right (i : Fin n) (high : R.val≤ i.val) : g i=P i := by
    unfold g;split
    next h => exact agree ⟨i.val,h⟩ (by dsimp;omega)
    rfl
  refine ⟨g,⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [right R le_rfl];exact b.br⟩,left⟩
  · intro i
    rw [rv];unfold g;split
    next h => exact small.cap ⟨i.val,h⟩
    rw [←rv];exact b.cap _
  · intro i;unfold g;split
    · exact small.pos _
    exact b.pos _
  · intro i j lt
    by_cases h : j.val<c
    · rw [show g i=p ⟨i.val,by omega⟩ from left ⟨i.val,by omega⟩,show g j=p ⟨j.val,h⟩ from left ⟨j.val,h⟩]
      exact small.mono _ _ lt
    rw [right j (by omega)]
    by_cases hi : R.val≤ i.val
    · rw [right i hi];exact b.mono i j lt
    have eq : p r=P R := by rw [agree r le_rfl];congr 1;apply Fin.ext;simpa using rv.symm
    rw [show g i=p ⟨i.val,by omega⟩ from left ⟨i.val,by omega⟩]
    have v := small.mono ⟨i.val,by omega⟩ r (by dsimp;omega)
    rw [eq] at v
    exact v.trans (b.mono R j (by omega))
  · intro i;unfold g;split
    · exact small.sep _
    exact b.sep _
  intro i j ij
  by_cases h : j.val<c
  · rw [show g i=p ⟨i.val,by omega⟩ from left ⟨i.val,by omega⟩,show g j=p ⟨j.val,h⟩ from left ⟨j.val,h⟩]
    exact small.path _ _ ij
  rw [right i (by omega),right j (by omega)];exact b.path i j ij
#print axioms prolong

/-- Every optimal frame of the prescribed length is forced to the
    same pivot rank if a copy is missing. -/
theorem force (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (budget : c+d=m+2)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (few : (tips u).card<d) (band : r.val≤2*(d-(tips u).card)+3)
    (no : ¬ Trio.FitsHere A r u) (b : Frame A f r p w) (best : Best A f r p)
    (lex : Prefix.Optimal A f r p w) :
    ∀ j : Fin c, 0<j.val → A (p j) w ∧ f (p j)=r.val-1+j.val := by
  obtain ⟨x,i,h,l⟩ := src
  have bad : (inc A univ w \ insert w (univ.image p)).card < (tips u).card := by
    by_contra! enough
    exact no (ArmFree.assemble b ⟨x,i,h,by omega⟩
      (ArmFree.slots ori good full budget hr b best lex) enough)
  exact (rigid ori good full budget hr b best (by omega) band (by omega)).2.2
#print axioms force

theorem long (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (positive : 1≤t) (few : t<d)
    (space : r.val+t+1<c) (band : r.val≤2*(d-t)+3) :
    Trio.FitsHere A r u := by
  by_contra no
  let m := c+d-2
  let n := c+t+1
  let R : Fin n := ⟨r.val,by dsimp [n];omega⟩
  have rv : R.val=r.val := rfl
  have size : c+t+1=n := rfl
  have le : c≤n := by omega
  have bd : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Unified.fullFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  have reach' : ∃ v, c+r.val-2≤f v := by obtain ⟨v,h⟩ := reach;exact ⟨v,by omega⟩
  obtain ⟨p,w,b,bst,lex⟩ := ArmFree.select (r:=r) good hr reach'
  have min := (force ori good full bd hr src (by omega) (by omega) no b bst lex r (by omega)).2
  obtain ⟨P,v,B,low⟩ := makeFrame good R (by omega) reach
  let h := Fin.castLE le
  have hr' : h r=R := by apply Fin.ext;exact rv.symm
  let Q := P ∘ h
  have frame : Frame A f r Q v := by
    refine ⟨B.wp,by omega,fun i => ?_,fun i => B.pos _,fun i j u => B.mono _ _ u,
      fun i => B.sep _,fun i j u => B.path _ _ u,?_⟩
    · rw [←rv];exact B.cap (h i)
    change A (P (h r)) v
    rw [hr'];exact B.br
  obtain ⟨q,bq,fix,opt⟩ := Prefix.improve v Q frame r.val le_rfl
  have eq : q r=P R := (fix r le_rfl).trans (congrArg P hr')
  have best : Best A f r q := by
    intro z y fr
    have := bst z y fr
    rw [eq];have := B.cap R;omega
  have rigid' := force ori good full bd hr src (by omega) (by omega) no bq best opt
  obtain ⟨g,bg,same⟩ := prolong B rv le bq fix
  apply no
  apply shift ori good full bd hr src tt positive few size space rv bg bq best same
  intro j hj lt
  have := rigid' ⟨j.val,lt⟩ hj
  rw [←same ⟨j.val,lt⟩] at this
  exact this
#print axioms long
end BurrP1.Twin.Spine.Side
