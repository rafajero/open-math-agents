import BHPrice
import BHFit
namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 9000000

theorem many {b c t G p q : ℕ} (gg : 6≤G) (bt : p+3≤b) (lo : 3*G+1≤t) (hi : t≤3*G+6)
    (budget : p+2≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p)
    (small : b+7*p≤14*t+16*G+16*q+22 ∨ b+7*p=14*t+16*G+16*q+24 ∨ b+7*p=14*t+16*G+16*q+25) :
    DualRank.Upper r u ∧ Many.Range r u := by
  have gap : p-q-1+q+1=p := by clear * - used;omega
  obtain ⟨l,prices,lz,bound⟩ := splitPrice r u tt one (by clear small;omega) src (q:=q) (by clear small;omega) pos (by clear small;omega)
  constructor
  · intro v k e
    by_cases h : k.val+1<c
    · rw [one v k e h]
    clear small;omega
  unfold Many.Range
  rw [tt]
  dsimp only
  refine ⟨by clear small;omega,?_⟩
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
  have len : N+r.val+s+1=c := by unfold N;omega
  have wide : count r r s t q=t+q+2+s/2 := by
    unfold count
    rw [if_pos (.inl rfl)]
    clear small;omega
  by_cases large : s+(p-q-1)<N+(t+q+2+s/2)+2*t+2
  · refine .inr (.inl ⟨r,q,N+2*t+2,l,le_rfl,pos,by clear small;omega,by clear small;omega,order _,.inr ?_⟩)
    clear * - large wide len cheap
    omega
  by_cases tail : s+(p-q-1)<N+(t+q+2+s/2)+2*t+2+(G-1)
  · right;right
    unfold Many.Extra
    dsimp only
    have hs : 2*t+2+(G-1)<s := by
      clear * - large sl sz len rv bt gap budget
      omega
    clear large
    refine ⟨b-p-3,G-1,q,l,pos,one,by clear small;omega,by clear small;omega,by clear small;omega,by clear small;omega,by clear small;omega,by clear small;omega,by clear small;omega,order _,?_⟩
    clear * - tail wide len
    omega
  clear large
  right;left
  refine ⟨r,q,N-1,l,le_rfl,pos,by clear small;omega,by clear small;omega,order _,.inl ⟨by clear small;omega,?_⟩⟩
  unfold Window
  dsimp only
  refine ⟨by clear small;omega,by clear small;omega,.inr ⟨s,le_rfl,by clear small;omega,?_,?_⟩⟩
  · rw [max_self,show c-(r.val+(r.val/2-(t+p-t)-1)+1+t)=G by clear small;omega]
    refine ⟨by clear small;omega,.inr ⟨4,by clear small;omega,by clear small;omega,by clear small;omega,?_⟩⟩
    have lower : 2*b+8*t+4*G+4*q+5≤3*s+4*p := by
      clear * - len sz gg gap tail
      omega
    have upper : 4*b+4*t<5*s+4*G+2*p+4*q+7 := by
      clear * - lower small
      rcases small with a|a|a
      · omega
      · have : 12*t+12*G+12*q+18≤s+6*p := by omega
        omega
      · have : 12*t+12*G+12*q+19≤s+6*p := by omega
        omega
    have nn : G≤N := by clear * - sl len sz rv bt;omega
    rw [wide,show t+p-t=p by omega,Nat.sub_self,Nat.sub_zero]
    clear * - upper nn len sz gap lo hi gg
    omega
  intro v k ev nk after
  have := one v k ev nk
  clear small;omega
#print axioms many

end BurrP1.Twin.Spine.Packing
