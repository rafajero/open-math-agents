import BMPath
import BMArm
import BMExit
namespace BurrP1.Twin.Spine.Rigid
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


set_option maxHeartbeats 10000000 in
theorem maximumCut {G : ℕ} (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (rg : EdgeCase r u t G) (no : ¬Trio.FitsHere A r u) :
    ∃ (f : V → ℕ) (X : V), PairStage.Good A f ∧ PairStage.Full A (c+d-2) f ∧
      f X=r.val-1+r.val+(12*t+12*G+36) ∧ (inc A univ X).card=10*t+11*G+31 ∧
      (∀ y, A y X → f X<f y) ∧
      (∀ j, j<f X → 2*(c+d-2)+2≤2*(inc A (pool f j) X).card+j → j+1=f X) := by
  obtain ⟨eqd,tt,gg,lo,hi,rv0,sz,one,src,mc⟩ := rg
  have big : 4≤r.val := by omega
  let B := r.val/2
  let a := 1
  let p := 2
  let z := 1
  let q := 1
  have pos : 1≤q := by decide
  have bt : p+z+1≤B := by unfold p z B;omega
  have zp : 1≤z := le_rfl
  have zg : z≤G := by unfold z;omega
  change d=t+p at eqd
  change c+p=r.val+B+t+G at sz
  change t≤3*(G+z) at hi
  have budget : p+2*z≤t := by unfold p z;omega
  have used : q<p := by decide
  have mc' : ArcBand.copies u r+q=p := by unfold p q;omega
  have rvB : r.val/2=B := rfl
  have up : DualRank.Upper r u := by
    intro v i e
    by_cases h : i.val+1<c
    · rw [one v i e h]
    omega
  let h' := r.val/2-(d-t)-1
  have ha : a=p-q := rfl
  have positive : 1≤a := by unfold a;omega
  have cost : t+a<d := by unfold a;omega
  have ca : ArcBand.copies u r=a := by unfold a;omega
  have space : r.val+(t+h')<c := by unfold h';omega

  obtain ⟨f,w,P,R,g,path,s,Q,good,rich,b,rv,_,bad,total,same,fr,st,ts,sl,high,prior,j,je,pr⟩ :=
    BridgeRank.rankedPath ori chi up big src tt (by omega) a cost (L:=t+h') rfl space no
  have full := PairStage.original A rich
  have bd : c+d=c+d-2+2 := by omega
  let n := c+(c-r.val-1)+2*(t+a)+3
  let x : Fin n := ⟨r.val+s,by unfold n;omega⟩
  have xe : x.val=r.val+s := rfl
  have sm : x.val+1<c := by clear * - xe sl sz rvB bt gg eqd;unfold h' at sl;omega
  have send : A (g j) w := by rw [←same x j (by omega),←high r x xe];exact fr.br
  let h := B-p-z-1
  let K := G+1-z
  have he : h+z+1+(d-t)=r.val/2 := by clear * - eqd rvB bt;unfold h;omega
  have ban := Reserve.avoid ori full bd b (by omega) big rv fr.wh same src tt up one no j send pr bad total
    z zp (by omega) (by omega) h he (by clear * - he hi sz eqd rvB;omega) K
    (by clear * - he zg sz eqd rvB;unfold K;omega) je (by omega) x (by omega)
  have entry := Packing.pivotEntries ori rich bd big tt fr st high prior no one src
    (a:=q) (by omega) pos (by omega) x xe sm (by omega)
  have early := Packing.capPrev ori rich bd b a rfl rv big tt fr st high prior no one ca positive cost x xe sm (by omega)

  let T := univ.filter fun j : Fin n => x.val+1≤j.val ∧ j.val<c+s ∧ A (P j) (P x)
  let F := univ.filter fun z : Fin n => c+2*(t+a)+3<z.val ∧ z.val+K<c+s
  have more : a<T.card-(c-1-x.val) := by change _ ≤ T.card at entry;clear * - entry;omega
  have extra : c-1-x.val+(T.card-(c-1-x.val))≤T.card := by clear * - more;omega
  have gap := Packing.missedGap P x sm early ban extra more
  have nn : G≤c-1-x.val := by clear * - sz sl xe eqd rvB;unfold h' at sl;omega
  have pay := deficit (G:=G) (H:=0) (M:=4) ori full bd b (by omega) big rv fr.wh same src tt up one no j je pr bad
    total x xe sm rfl (by clear * - sz eqd rvB;omega) (by clear * - rv0 eqd;omega) (by decide) (by clear * - hi gg;omega) (by clear * - lo nn;omega) more early extra
  change _≤T.card at entry
  let D := F.filter fun z => ¬ A (P z) (P x)
  change D.card+(T.card-(c-1-x.val))+(c-1-x.val)+2*(t+a)+3+K≤s+(a-1) at gap
  have eqN : c-1-x.val+s=r.val/2+t+G-3 := by clear * - xe sm sz rvB;omega
  have kg : K=G := by unfold K z;omega
  rw [kg] at gap
  have tight := equal_budget rv0 eqN entry gap pay (by clear * - hi gg;omega)



  have few : (inc A univ w).card+r.val/2≤c+d := by
    by_contra! moreW
    have bound := tally ori g w
    have pay' := deficit (G:=G) (H:=1) (M:=4) ori full bd b (by omega) big rv fr.wh same src tt up one no j je pr bad
      (by clear * - bound moreW;omega) x xe sm rfl (by clear * - sz eqd rvB;omega) (by clear * - rv0 eqd;omega) (by decide) (by clear * - hi gg;omega) (by clear * - lo tight sm xe sz rv0 rvB gg;omega) more early extra
    clear * - pay' tight sz sm xe rv0 gg rvB
    omega
  obtain ⟨height,above,⟨v,arc,pv,low⟩,out⟩ := Packing.pivotExit ori rich bd big tt fr st high prior no one src
    (a:=1) (by clear * - mc eqd;omega) le_rfl (by clear * - eqd;omega) x xe sm (by clear * - sl sz eqd rvB xe;omega) (by clear * - eqd;omega) (by clear * - tight;omega) ts (by clear * - lo gg;omega) (by clear * - rv0;omega) few
    (by change T.card≤_;clear * - eqN tight rv0;omega)
  have small : r.val+s<c := by clear * - xe sm;omega
  have room : r.val+1<c := by clear * - xe sm;omega
  have inside := Packing.noExternal ori rich bd fr small room big tt one mc eqd no arc pv low
    (fun i => by have z := above i;clear * - z;omega)
  obtain ⟨z0,exit,zlo,zhi⟩ := out inside
  have after := Packing.upperOnly ori rich bd fr small room big tt one mc eqd no arc pv low above good exit zlo zhi
  have graph : inc A univ (path r)=T.image P := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,ri,iy⟩ := after y (mem_filter.mp hy).2
      let l : Fin n := ⟨i.val+s,by clear * - i small;unfold n;omega⟩
      have ll : l.val=i.val+s := rfl
      refine mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,by clear * - ll ri xe;omega,by clear * - ll i;omega,?_⟩,
        (high i l ll).symm.trans iy⟩
      rw [←high i l ll,←high r x xe,iy];exact (mem_filter.mp hy).2
    intro hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    rw [high r x xe]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.2.2⟩
  have ct : (inc A univ (path r)).card=10*t+11*G+31 := by
    rw [graph,card_image_of_injective _ (Function.Injective.of_comp b.base.inj : Function.Injective P)]
    exact tight.2.1
  refine ⟨f,path r,good,rich,by rw [height,tight.1],ct,?_,?_⟩
  · intro y e
    obtain ⟨i,ir,rfl⟩ := after y e
    exact fr.mono r i ir
  intro l lt bill
  have sub : inc A (pool f l) (path r) ⊆ inc A univ (path r) := filter_subset_filter _ (subset_univ _)
  have size := card_le_card sub
  clear * - lt bill size ct height tight eqd sz rvB rv0 gg
  omega
#print axioms maximumCut
end BurrP1.Twin.Spine.Rigid
