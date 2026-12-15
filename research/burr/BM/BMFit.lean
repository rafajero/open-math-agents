import BMRestore
import BMFan4
import BMFan3
open BurrP1.Twin.Spine.Rigid
namespace BurrP1.Twin.Spine.Sparse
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


def Allowed (L t G : ℕ) :=
  L=2 ∨ L=3 ∧ t≤7*G ∨ L=4 ∧ t≤5*G ∨ L=6 ∧ t≤4*G

def Band (L : ℕ) (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ b t G p q : ℕ, d=t+p ∧ (tips u).card=t ∧ 1≤G ∧ p+1≤b ∧
    Allowed L t G ∧ p-q≤t+q ∧
    r.val/2=b ∧ c+p=r.val+b+t+G ∧ Single r u ∧
    (∃ y j,u y=Sum.inl j ∧ j.val+1=c) ∧ ArcBand.copies u r+q=p ∧ 1≤q ∧ q<p

set_option maxHeartbeats 5200000 in
theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (ban : NoFan A L) (rg : Band L r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  unfold Side.Range at old
  have big : 4≤r.val := by omega
  obtain ⟨B,t,G,p,q,eqd,tt,gg,bt,mode,budget,rv0,sz,one,src,mc,pos,used⟩ := rg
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
  have entry := Packing.pivotEntries ori rich bd big tt fr st high prior no one src
    (a:=q) (by omega) pos (by omega) x xe sm (by omega)
  have early := Packing.capPrev ori rich bd b a rfl rv big tt fr st high prior no one ca positive cost x xe sm (by omega)

  obtain ⟨Y,arcs,card⟩ := Packing.strongStarts P x (s:=s) le_rfl early entry
  have minY : c-1-x.val+(s+1)/2+2≤Y.card := by clear * - card budget;unfold a at card;omega
  have eql : c+(d-t)=r.val+B+t+G := by omega
  have hc : d-t+1≤B := by omega
  rcases mode with rfl|⟨rfl,mt⟩|⟨rfl,mt⟩|⟨rfl,mt⟩
  · have := holes P (Function.Injective.of_comp b.base.inj) b.path (P x) (by omega : c+s≤n) ban Y arcs
    omega
  · exact restoreHoles3 ori full bd b (by omega) big rv fr.wh same src tt up one no j je pr bad total x xe sm rv0 eql hc mt ban Y arcs minY
  · exact restoreHoles4 ori full bd b (by omega) big rv fr.wh same src tt up one no j je pr bad total x xe sm rv0 eql hc mt ban Y arcs minY
  · exact restoreHoles ori full bd b (by omega) big rv fr.wh same src tt up one no j je pr bad total x xe sm rv0 eql hc mt ban Y arcs minY
#print axioms occupied
end BurrP1.Twin.Spine.Sparse
