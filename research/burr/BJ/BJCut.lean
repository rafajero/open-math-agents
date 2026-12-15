import BHPrice
import BJRange
namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 4000000

theorem harvest {b c t G p q z : ℕ} (gg : 6≤G) (bt : p+z+1≤b) (lo : 3*(G+z)≤t+2) (hi : t≤3*(G+z))
    (zp : 1≤z) (four : t≤4*G) (budget : p+2*z≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p)
    (small : b+5*z≤14*t+16*G+3*p+6*q+32 ∨ b+5*z=14*t+16*G+3*p+6*q+34 ∨ b+5*z=14*t+16*G+3*p+6*q+35) :
    DualRank.Upper r u ∧ Harvest.Range r u := by
  have cc : p+2≤t := by clear * - budget zp;omega
  have zz : z+1≤G := by clear * - gg lo four;omega
  have tb : 3*G+1≤t := by clear * - lo zp;omega
  have gap : p-q-1+q+1=p := by clear * - used;omega
  have shortcut : 0<p-q := by clear * - used;omega
  obtain ⟨l,prices,lz,bound⟩ := splitPrice r u tt one (by clear small;omega) src (q:=q) (by clear small;omega) pos (by clear small;omega)
  constructor
  · intro v k e
    by_cases h : k.val+1<c
    · rw [one v k e h]
    clear small;omega
  unfold Harvest.Range
  rw [tt]
  dsimp only
  refine ⟨by clear small;omega,by clear small;omega,by clear small;omega,?_⟩
  intro s ts sl
  by_cases cheap : s≤2*t+2
  · left
    refine ⟨l,prices,?_⟩
    intro v k ev nk
    have kr := one v k ev nk
    subst k
    rw [lz v ev]
    exact .inl (by clear small;omega)
  have order (δ : ℕ) : Order r r u s t (r.val/2-(t+p-t)-1) q δ l := by
    refine ⟨prices,?_⟩
    intro v k ev nk
    have kr := one v k ev nk
    subst k
    exact .inl ⟨rfl,by rw [lz v ev]⟩
  let N := c-1-(r.val+s)
  have len : N+r.val+s+1=c := by clear * - sl sz bt rv;unfold N;omega
  have wide : count r r s t q=t+q+2+s/2 := by
    unfold count
    rw [if_pos (.inl rfl)]
    clear * - cheap;omega
  by_cases large : s+(p-q-1)<N+(t+q+2+s/2)+2*t+2
  · refine .inr (.inl ⟨r,q,N+2*t+2,l,le_rfl,pos,by clear small;omega,by clear small;omega,order _,.inr ?_⟩)
    clear * - large wide len cheap
    omega
  by_cases tail : s+(p-q-1)<N+(t+q+2+s/2)+2*t+2+(G+1-z)+2*(p-q)
  · right;right
    unfold Harvest.Extra
    dsimp only
    have hs : 2*t+2+(G+1-z)<s := by
      clear * - large sl sz len rv bt gap budget zp
      omega
    clear large
    have hz : b-p-z-1+z+1+p=b := by clear * - bt;omega
    have tn : t+p-t=p := by clear * - cc;omega
    have ne : r.val+s+1<c := by clear * - sl sz bt rv gg;omega
    refine ⟨b-p-z-1,G+1-z,q,z,l,pos,one,zp,by clear * - budget;omega,
      by clear * - budget;omega,by clear * - tn rv hz;omega,by clear * - hz hi sz;omega,
      by clear * - hz zz sz;omega,ne,hs,order _,by clear * - tn mc;omega,
      by rw [wide];clear * - mc cc;omega,?_⟩
    clear * - tail wide len mc used
    omega
  clear large
  have lower : 2*b+8*t+4*G+9≤3*s+2*z := by
    clear * - len sz gg gap tail zz
    omega
  clear tail
  have nn : G≤N := by clear * - sl len sz rv bt;omega
  have ne : r.val+s+1<c := by clear * - len nn gg;omega
  have eqG : c-(r.val+(r.val/2-(t+p-t)-1)+1+t)=G := by clear * - bt rv sz;omega
  right;left
  refine ⟨r,q,N-1,l,le_rfl,pos,ne,by clear * - len;omega,order _,.inl ⟨by clear * - len ne;omega,?_⟩⟩
  unfold Window
  dsimp only
  refine ⟨Nat.le_add_right _ _,ne,.inr ⟨s,le_rfl,Nat.le_succ _,?_,?_⟩⟩
  · rw [max_self,eqG]
    rw [wide,show t+p-t=p by omega,Nat.sub_self,Nat.sub_zero]
    refine ⟨by clear * - cc;omega,.inr ⟨4,by decide,four,by clear * - nn tb len;omega,?_⟩⟩
    have upper : 4*b+4*t<5*s+4*G+2*p+4*q+7 := by
      clear * - lower small
      rcases small with a|a|a
      · omega
      · have : 12*t+12*G+4*q+2*p+26≤s+4*z := by omega
        omega
      · have : 12*t+12*G+4*q+2*p+27≤s+4*z := by omega
        omega
    clear * - upper nn len sz gap tb gg four
    omega
  intro v k ev nk after
  have := one v k ev nk
  subst k
  exact False.elim (Nat.not_lt_of_le (Nat.le_add_right _ _) after)
#print axioms harvest

end BurrP1.Twin.Spine.Packing
