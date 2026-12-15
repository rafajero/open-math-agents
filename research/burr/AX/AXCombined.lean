import AXTail
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

theorem bridgeFit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (len : L=t+((r.val-1)/2-(d-t))) (space : r.val+L<c)
    (pos : 1≤t) (scope : Bridge r u) : Trio.FitsHere A r u := by
  by_contra no
  let m := c+d-2
  let n := c+(c-r.val-1)
  let R : Fin n := ⟨r.val,by dsimp [n];omega⟩
  have rv : R.val=r.val := rfl
  have size : c+(c-r.val-1)=n := rfl
  have le : c≤n := by omega
  have bd : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Unified.fullFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  obtain ⟨P,v,B,low,bal⟩ := balanced good R (by omega) reach
  let h := Fin.castLE le
  have hr' : h r=R := by apply Fin.ext;exact rv.symm
  let Q := P ∘ h
  have frame : Frame A f r Q v := by
    refine ⟨B.wp,by omega,fun i => ?_,fun i => B.pos _,fun i j u => B.mono _ _ u,
      fun i => B.sep _,fun i j u => B.path _ _ u,?_⟩
    · rw [←rv];exact B.cap (h i)
    change A (P (h r)) v
    rw [hr'];exact B.br
  obtain ⟨p,b,fix,opt⟩ := Prefix.improve v Q frame r.val le_rfl
  have bal' : f v<r.val ∨ ∀ j : Fin c, j.val<r.val → f (p j)≤f v := by
    rcases bal with e|e
    · left;omega
    right
    let y : Fin c := ⟨r.val-1,by omega⟩
    have sy : y.val+1=r.val := by dsimp [y];omega
    have cap := opt y (by omega) Q frame (fun i hi => (fix i (by omega)).symm)
    have hv : (h y).val=y.val := rfl
    have hyp : f (Q y)≤f v := e (h y) (by omega)
    intro i hi
    by_cases eq : i=y
    · rw [eq];omega
    exact (b.mono i y (by omega)).le.trans (cap.trans hyp)
  have hits := dense ori good full bd hr src tt few no b opt bal'
  obtain ⟨g,bg,same⟩ := prolong B rv le b fix
  exact no (tail ori full bd bg size hr rv low src tt pos le p same (by omega) hits scope)
#print axioms bridgeFit

def Cluster (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  let t := (tips u).card
  let p := d-t
  ∀ z i, u z=Sum.inl i → i.val+1<c → r.val≤ i.val ∧
    ∀ y j, u y=Sum.inl j → j.val+1<c → j.val≤ i.val+t ∧ j.val+t≤ i.val+p+2

theorem cluster (size : r.val+a+1=c) (hr : 4≤r.val)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (h : Cluster r u)
    (outside : 2*(d-(tips u).card)+3<r.val) :
    Bridge r u ∨ Secure.Sorted r a u := by
  by_cases ok : ∀ z i, u z=Sum.inl i → i.val+1<c →
      i.val+2*(tips u).card+((r.val-1)/2-(d-(tips u).card))<c
  · left
    intro z i e l
    obtain ⟨le,hh⟩ := h z i e l
    exact .inr ⟨le,ok z i e l,fun y j u v => ⟨(h y j u v).1,.inl (hh y j u v).1⟩⟩
  right
  push Not at ok
  obtain ⟨y,j,hy,ly,late⟩ := ok
  obtain ⟨x,i,hx,l⟩ := src
  have zero : Secure.loss r a (u x)=0 := by
    simp only [hx,Secure.loss,Sum.elim_inl]
    split_ifs <;> omega
  intro z
  let S := univ.filter fun j => Secure.loss r a (u j)<Secure.loss r a (u z)
  change Secure.loss r a (u z) ≤ S.card
  by_cases zloss : Secure.loss r a (u z)=0
  · omega
  have mem : x∈S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  by_cases lsmall : Secure.loss r a (u z)≤1
  · exact lsmall.trans (card_pos.mpr ⟨x,mem⟩)
  have cap : Secure.loss r a (u z) ≤ (tips u).card+1 := by
    cases v : u z with
    | inl k =>
      simp only [Secure.loss,Sum.elim_inl]
      by_cases last : k.val+1=c
      · split_ifs <;> omega
      obtain ⟨rle,clustered⟩ := h z k v (by omega)
      have lim : j.val+(tips u).card≤k.val+(d-(tips u).card)+2 := (clustered y j hy ly).2
      split_ifs <;> omega
    | inr v => simp [Secure.loss]
  have sub : insert x (tips u) ⊆ S := by
    apply insert_subset mem
    intro y hy
    have tip := (mem_filter.mp hy).2
    have e : Secure.loss r a (u y)=1 := by simp [tip,Secure.loss]
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have zt : x∉tips u := by simp [tips,hx]
  have b := card_le_card sub
  rw [card_insert_of_notMem zt] at b
  omega
#print axioms cluster

def Coverage (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  Region r u ∨ ((∃ z i, u z=Sum.inl i ∧ i.val+1=c) ∧
    (Bridge r u ∨ Cluster r u ∨ Secure.Sorted r (c-r.val-1) u))

theorem combined (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (scope : Coverage r u) : Trio.FitsHere A r u := by
  by_cases easy : r.val=3 ∨ c≤r.val+2
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases zero : (tips u).card=0
  · exact ArmFree.fit ori chi hr (.inl zero)
  by_cases rg : Region r u
  · exact universalRange ori chi hr rg
  obtain ⟨src,cond⟩ := scope.resolve_left rg
  have ng : ¬ Range r u := fun h => rg (.inl h)
  unfold Range at ng
  let a := c-r.val-1
  have size : r.val+a+1=c := by unfold a;omega
  have either : Bridge r u ∨ Secure.Sorted r a u := by
    rcases cond with h|h|h
    · exact .inl h
    · exact cluster size (by omega) src h (by omega)
    exact .inr h
  rcases either with h|h
  · exact bridgeFit ori chi (by omega) src rfl (tipCount src) rfl (by omega) (by omega) h
  exact Secure.fitLists ori chi size (by omega) (by omega) (Secure.sorted.mpr h)
#print axioms combined

end BurrP1.Twin.Spine.Side
