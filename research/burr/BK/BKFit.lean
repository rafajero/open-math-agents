import BKRange
import BKPivot
namespace BurrP1.Twin.Spine.Prior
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

set_option maxHeartbeats 5200000 in
theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Band r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  unfold Side.Range at old
  have big : 4≤r.val := by omega
  obtain ⟨B,t,G,p,q,z,M,eqd,tt,gg,bt,zp,zg,hi,budget,mp,mt,mg,rv0,sz,one,src,mc,pos,used,chk⟩ := rg
  have up : DualRank.Upper r u := by
    intro v i e
    by_cases h : i.val+1<c
    · rw [one v i e h]
    omega
  let h' := r.val/2-(d-t)-1
  let a := p-q
  have positive : 1≤a := by unfold a;omega
  have cost : t+a<d := by unfold a;omega
  have ca : ArcBand.copies u r=a := by unfold a;omega
  have space : r.val+(t+h')<c := by unfold h';omega
  by_contra no
  obtain ⟨f,w,P,R,g,path,s,Q,rich,b,rv,_,bad,total,same,fr,st,ts,sl,high,prior,j,je,pr⟩ :=
    BridgeRank.pairedPath ori chi up big src tt (by omega) a cost (L:=t+h') rfl space no
  have full := PairStage.original A rich
  have bd : c+d=c+d-2+2 := by omega
  let n := c+(c-r.val-1)+2*(t+a)+3
  let x : Fin n := ⟨r.val+s,by unfold n;omega⟩
  have xe : x.val=r.val+s := rfl
  have sm : x.val+1<c := by clear * - xe sl sz rv0 bt gg eqd;unfold h' at sl;omega
  have send : A (g j) w := by rw [←same x j (by omega),←high r x xe];exact fr.br
  let h := B-p-z-1
  let K := G+1-z
  have he : h+z+1+(d-t)=r.val/2 := by clear * - eqd rv0 bt;unfold h;omega
  have ban := Reserve.avoid ori full bd b (by omega) big rv fr.wh same src tt up one no j send pr bad total
    z zp (by omega) (by omega) h he (by clear * - he hi sz eqd rv0;omega) K
    (by clear * - he zg sz eqd rv0;unfold K;omega) je (by omega) x (by omega)
  let W := t+q+2+(s+1)/2
  have entry := Packing.pivotEntries ori rich bd big tt fr st high prior no one src
    (a:=q) (by omega) pos (by omega) x xe sm (by omega)
  have early := Packing.capPrev ori rich bd b a rfl rv big tt fr st high prior no one ca positive cost x xe sm (by omega)
  have N : B+t+G-p-1-s=c-1-x.val := by clear * - xe sz sm;omega
  have act := chk s ts (by clear * - sl bt rv0 eqd;unfold h' at sl;omega)
  dsimp only at act
  rw [N] at act
  rcases act with jump|win
  · have gt : a<W := by unfold W a;omega
    have pay := Packing.strongGap P x sm early ban entry gt
    rw [Nat.add_comm (t+q+2+(s+1)/2) (c-1-x.val)] at pay
    exact (not_lt_of_ge pay) jump
  have nn : G≤c-1-x.val := by clear * - xe sl bt rv0 eqd sz;unfold h' at sl;omega
  have window : Packing.Window r r u s t h' ((c-1-x.val)+W-a) := by
    unfold Packing.Window
    dsimp only
    refine ⟨Nat.le_add_right _ _,sm,.inr ⟨s,le_rfl,Nat.le_succ _,?_,?_⟩⟩
    · have val : c-(r.val+h'+1+t)=G := by clear * - eqd rv0 sz bt;unfold h';omega
      rw [max_self,val,Nat.sub_self,Nat.sub_zero]
      have gt : a<W := by unfold W a;omega
      exact ⟨by omega,.inr ⟨M,mp,mt,by clear * - nn mg xe;omega,win⟩⟩
    intro v k ev nk after
    have := one v k ev nk
    omega
  exact BridgeRank.restore ori full bd b (by omega) big rv fr.wh same src tt up no j je pr bad total window x xe
    (fun L hl => Packing.strongStarts P x hl early entry)
#print axioms occupied
end BurrP1.Twin.Spine.Prior
