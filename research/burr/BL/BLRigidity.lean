import BLArith
import BLPivot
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


def EdgeCase (r : Fin c) (u : Fin d → Wide.Base c) (t G : ℕ) : Prop :=
  d=t+2 ∧ (tips u).card=t ∧ 6≤G ∧ 3*G<t ∧ t≤3*G+3 ∧
  r.val/2=14*t+16*G+49 ∧ c+2=r.val+r.val/2+t+G ∧ Single r u ∧
  (∃ y j,u y=Sum.inl j ∧ j.val+1=c) ∧ ArcBand.copies u r=1

def Fork (A : V → V → Prop) [DecidableRel A] (c d L : ℕ) : Prop :=
  ∃ X w v : V, A X w ∧ A X v ∧ v≠w ∧ ¬ A v w ∧
    (∀ p : Fin c → V, d ≤ (inc A univ v \ insert v (univ.image p)).card+1) ∧
    ∃ l : Fin L → V, Function.Injective l ∧ (∀ i, A (l i) X) ∧
      (∀ i j : Fin L, i.val+1=j.val → A (l j) (l i))

set_option maxHeartbeats 10000000 in
theorem forced {G : ℕ} (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (rg : EdgeCase r u t G) (no : ¬Trio.FitsHere A r u) :
    Fork A c d (10*t+11*G+30) := by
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

  obtain ⟨f,w,P,R,g,path,s,Q,rich,b,rv,_,bad,total,same,fr,st,ts,sl,high,prior,j,je,pr⟩ :=
    BridgeRank.pairedPath ori chi up big src tt (by omega) a cost (L:=t+h') rfl space no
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
  obtain ⟨v,arc,pv,low⟩ := Packing.pivotLow ori rich bd big tt fr st high prior no one src
    (a:=1) (by clear * - mc eqd;omega) le_rfl (by clear * - eqd;omega) x xe sm (by clear * - sl sz eqd rvB xe;omega) (by clear * - eqd;omega) (by clear * - tight;omega) ts (by clear * - lo;omega) (by clear * - rv0;omega) few
    (by change T.card≤_;clear * - eqN tight rv0;omega)
  have above := Packing.sendersHigh rich bd fr (by clear * - rv0;omega) few
  refine ⟨P x,w,v,by rw [←high r x xe];exact fr.br,arc,?_,?_,Packing.lowList ori rich bd pv low,?_⟩
  · rintro rfl;exact (not_lt_of_ge low) above.1
  · exact fun e => (not_lt_of_ge low) (above.2 v e pv)
  let J (i : Fin (10*t+11*G+30)) : Fin n := ⟨c+2*(t+1)+4+i.val,by clear * - sz rv0 rvB i;unfold n;omega⟩
  have jj (i) : (J i).val=c+2*(t+1)+4+i.val := rfl
  refine ⟨P ∘ J, (Function.Injective.of_comp b.base.inj : Function.Injective P).comp (show Function.Injective J by
    intro i k e
    have := congrArg Fin.val e
    rw [jj,jj] at this
    exact Fin.ext (by clear * - this;omega)),?_,?_⟩
  · intro i
    have := jj i
    by_contra! neg
    have mem : J i ∈ D := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by clear * - this;omega,by clear * - this tight kg;omega⟩,neg⟩
    have := card_pos.mpr ⟨_,mem⟩
    clear * - this tight;omega
  intro i j e
  apply b.path
  rw [jj,jj];clear * - e;omega
#print axioms forced
end BurrP1.Twin.Spine.Rigid
