import BMLocate
/- BE, adaptação de BCPath ao estoque de BDLocate.
   A reserva fica inteiramente antes do começo do caminho deslocado. -/
namespace BurrP1.Twin.Spine.BridgeRank
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d t L : ℕ}
variable {A : V → V → Prop} [DecidableRel A]
variable {r : Fin c} {u : Fin d → Wide.Base c}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross

theorem rankedPath (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (up : DualRank.Upper r u)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (a : ℕ) (stocked : t+a<d) (len : L=t+(r.val/2-(d-t)-1)) (space : r.val+L<c)
    (no : ¬Trio.FitsHere A r u) :
    ∃ (f : V → ℕ) (w : V) (P : Fin (c+(c-r.val-1)+2*(t+a)+3) → V) (R : Fin (c+(c-r.val-1)+2*(t+a)+3))
      (g p : Fin c → V) (s : ℕ) (Q : Finset V),
     PairStage.Good A f ∧ PairStage.Full A (c+d-2) f ∧ Frame A f R P w ∧ R.val=r.val ∧ Frame A f r g w ∧
     (inc A univ w \ insert w (univ.image g)).card < t ∧
     c+d ≤ (univ.filter fun i => A (g i) w).card+r.val/2+
       (inc A univ w \ insert w (univ.image g)).card ∧
     (∀ (i : Fin (c+(c-r.val-1)+2*(t+a)+3)) (j : Fin c), i.val=j.val → P i=g j) ∧
     Loose A f s r p w ∧ Stock A f r p w t Q ∧ t≤s ∧ s≤L ∧
     (∀ (i : Fin c) (j : Fin (c+(c-r.val-1)+2*(t+a)+3)), j.val=i.val+s → p i=P j) ∧
     (∀ i, ∀ x∈Q, f x<f (p i)) ∧
     ∃ j : Fin c,j.val=r.val+s ∧
      (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t := by
  have old : ¬ Side.Range r u := fun h => no (Side.fit ori chi (by omega) h)
  unfold Side.Range at old
  let n := c+(c-r.val-1)+2*(t+a)+3
  obtain ⟨f,w,P,R,g,s,j,good,full,b,rv,bg,bad,total,same,st,_,je,send,prior,low⟩ :=
    DualRank.ranked (n:=n) ori chi (by unfold n;omega) (by unfold n;omega)
      up hr src tt few rfl (by omega) no
  obtain ⟨⟨Z,zc,zs⟩,right⟩ := Cross.reserves g j (r.val/2-(d-t)-1) (r:=r) (i:=r)
    le_rfl je prior (by omega)
  -- Depois do emissor j restam no máximo c−j−1 posições e menos de t externos.
  have sl : s≤L := by
    have tail := Ascent.width (univ.filter fun l : Fin c => r.val+s<l.val ∧ A (g l) w)
      (j.val+1) c (fun l hl => ⟨by have := (mem_filter.mp hl).2.1;omega,l.isLt⟩)
    omega
  let idx (i : Fin c) : Fin n := ⟨i.val+s,by unfold n;omega⟩
  have step (i : Fin c) : (idx i).val=i.val+s := rfl
  have fr : Loose A f s r (P ∘ idx) w := by
    refine ⟨b.wp,low,?_,fun _ => b.pos _,fun i j e => b.mono _ _ (by rw [step,step];omega),
      fun _ => b.sep _,fun i j e => b.path _ _ (by rw [step,step];omega),?_⟩
    · intro i
      have := b.cap (idx i)
      rw [step,rv] at this
      simp only [Function.comp_apply]
      omega
    rw [Function.comp_apply,same _ j je.symm]
    exact send
  let o : Fin c := ⟨0,by omega⟩
  have ov : o.val=0 := rfl
  obtain ⟨Q,stock,early⟩ := Rebook.reserve (t:=t) fr bg.base.inj o (by omega) Z (by omega) (by
    intro i hi
    obtain ⟨l,e⟩ := zs i hi
    refine ⟨e,bg.pos _,?_⟩
    let k : Fin n := ⟨i.val,by unfold n;omega⟩
    rw [←same k i rfl]
    exact b.mono k (idx o) (by rw [step];change i.val<_;omega))
  refine ⟨f,w,P,R,g,P ∘ idx,s,Q,good,full,b,rv,bg,bad,total,same,fr,stock,st,sl,?_,?_,j,je,prior⟩
  · intro i k eq
    exact congrArg P (Fin.ext eq.symm : idx i=k)
  intro i x hx
  rcases (show o.val≤ i.val by omega).eq_or_lt with e|e
  · rw [←Fin.ext e];exact early x hx
  exact (early x hx).trans (fr.mono _ _ e)
#print axioms rankedPath

end BurrP1.Twin.Spine.BridgeRank
