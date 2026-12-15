import BHPrice
import BJRange
namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 9000000

theorem outHarvest {b c t G p q z : ℕ} (gg : 6≤G) (bt : p+z+1≤b) (lo : 3*(G+z)≤t+2) (hi : t≤3*(G+z))
    (zp : 1≤z) (four : t≤4*G) (budget : p+2*z≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p)
    (large : b+5*z=14*t+16*G+3*p+6*q+33 ∨ 14*t+16*G+3*p+6*q+36≤b+5*z) : ¬ Harvest.Range r u := by
  obtain ⟨l,prices,lz,bound⟩ := splitPrice r u tt one (by omega) src (q:=q) (by omega) pos (by omega)
  have sm0 : r.val+1<c := by clear * - sz bt gg;omega
  have zz : z+1≤G := by clear * - lo four zp gg;omega
  have loG : 3*G+1≤t := by clear * - lo zp;omega
  intro rg
  unfold Harvest.Range at rg
  rw [tt] at rg
  dsimp only at rg
  obtain ⟨_,_,rg⟩ := rg
  let D := b+5*z-(14*t+16*G+3*p+6*q+33)
  have de : b+5*z=14*t+16*G+3*p+6*q+33+D := by clear * - large;unfold D;omega
  have alt : D=0 ∨ 3≤D := by clear * - large;unfold D;omega
  clear large
  clear_value D
  let X := (2*D+2)/3
  have xl : 2*D≤3*X := by clear * - alt;unfold X;omega
  have xu : 5*X≤4*D := by
    clear * - alt;unfold X
    by_cases d3 : D=3
    · subst D;decide
    by_cases d4 : D=4
    · subst D;decide
    omega
  clear_value X
  let s := 12*t+12*G+4*q+2*p+25+X-4*z
  have se : s+4*z=12*t+12*G+4*q+2*p+25+X := by clear * - budget;unfold s;omega
  clear_value s
  have a1 : 2*b+8*t+4*G+9≤3*s+2*z := by clear * - de se xl;omega
  have a2 : 5*s+4*G+2*p+4*q+7≤4*b+4*t := by clear * - de se xu;omega
  have sm : 2*(t+q)+2<s := by clear * - se budget;omega
  let h := r.val/2-(t+p-t)-1
  let N := c-1-(r.val+s)
  let W := t+q+2+s/2
  let E := p-q-1
  have hiS : s+2*p+2≤t+b := by clear * - de se xu budget;omega
  clear se de xl xu alt
  have sl : s≤t+h := by clear * - hiS rv;unfold h;omega
  have ng : G≤N := by clear * - hiS sz;unfold N;omega
  have more : E+1≤N := by clear * - hiS sz;unfold N E;omega
  have n0 : r.val+s+1<c := by clear * - ng gg; unfold N at ng;omega
  have nx : N+s+p+1=b+t+G := by clear * - sz n0; unfold N;omega
  have eqp : E+q+1=p := by clear * - used;unfold E;omega
  clear_value E
  have top : W+N+2*t+2+(G+1-z)+2*(p-q)≤s+E := by clear * - eqp nx a1 gg zz;unfold W;omega
  have lim : W+N-1-E+4*G≤3*N+t := by clear * - eqp nx a2 more lo hi gg;unfold W;omega
  clear a1 a2 nx
  have eqn : N=c-1-(r.val+s) := rfl
  clear_value N
  have g : c-(max r.val r.val+h+1+t)=G := by rw [max_self];unfold h;clear * - sz rv bt;omega
  have cnt (k : ℕ) (le : k≤q) : count r r s t k≤W := by
    unfold count W
    rw [if_pos (.inl rfl)]
    clear * - le
    omega
  clear_value W
  have block : ∀ v≤W+N-1-E, ¬ Window r r u s t h v := by
    rintro v cap win
    unfold Window at win
    dsimp only at win
    rw [g] at win
    rcases win with ⟨_,_,w|⟨L,_,_,ok,_⟩⟩
    · clear * - top cap w gg; omega
    rw [←eqn] at ok
    exact tightG loG ng (by omega) ok
  clear lim
  have stop : ∀ k≤q, ∀ δ, ¬ Step r r u s t h k δ := by
    intro k kq δ yes
    have := cnt k kq
    unfold Step at yes
    rcases yes with e|⟨_,e⟩|⟨_,_,e⟩|win
    · clear * - kq sm e;omega
    · clear * - kq sm e;omega
    · clear * - top more this e;omega
    exact block _ (by omega) win
  rcases rg.2 s (by omega) sl with ⟨v,pr,ac⟩|⟨i,k,δ,v,_,_,_,ce,ord,ac⟩|extra
  · obtain ⟨z,ez,le⟩ := bound v pr
    exact stop _ le 0 (ac z r ez (by omega))
  · obtain ⟨z,ez,le⟩ := bound v ord.1
    rcases ord.2 z r ez (by omega) with ⟨eq,paid⟩|⟨_,step⟩
    · subst i
      have ck := cnt k (paid.trans le)
      have ec : E≤t+p-t-k-1 := by clear * - paid eqp le;omega
      rcases ac with ⟨short,win⟩|⟨_,big⟩
      · exact block _ (by clear * - ck ec eqn short;omega) win
      clear * - ck ec top eqn ce big
      omega
    exact stop _ le δ step
  obtain ⟨h,K,k,Z,v,_,_,_,_,_,he,width,gain,_,_,ord,_,_,fee⟩ := extra
  obtain ⟨j,ez,le⟩ := bound v ord.1
  rcases ord.2 j r ez (by omega) with ⟨_,paid⟩|⟨lt,_⟩
  · have ck := cnt k (paid.trans le)
    have ec : E≤t+p-t-k-1 := by clear * - paid eqp le;omega
    have : K≤G+1-z := by clear * - he gain sz rv width lo;omega
    clear * - this ck ec top eqn fee mc used
    omega
  exact (lt_irrefl _) lt
#print axioms outHarvest
end BurrP1.Twin.Spine.Packing
