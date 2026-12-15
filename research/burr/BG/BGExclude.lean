import BGSix

namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 4000000


theorem tightG {N G W t : ℕ} (lo : 3*G+1≤t) (ng : G≤N) (lim : W+4*G≤3*N+t) :
    ¬ Enough N G t W := by
  rintro ⟨_,lt|⟨m,_,large,_,wide⟩⟩
  · omega
  have m4 : 4≤m := by
    by_contra! no
    have := Nat.mul_le_mul_right G (show m≤3 by omega)
    omega
  have e : (m-1)*N = 3*N + (m-4)*N := by
    rw [←Nat.add_mul,show 3+(m-4)=m-1 by omega]
  have a : m*G = 4*G+(m-4)*G := by
    rw [←Nat.add_mul,show 4+(m-4)=m by omega]
  have := Nat.mul_le_mul_left (m-4) ng
  omega
#print axioms tightG

/-- The exclusion is limited to Range, one sufficient condition. -/
theorem lateExcluded {b c t G : ℕ} (gg : 6≤G) (lo : 3*G+1≤t) (_hi : t≤3*G+6)
    (large : b=14*t+16*G+25 ∨ 14*t+16*G+28≤b) (r : Fin c)
    (rv : r.val=2*b+1) (sz : c+2=r.val+b+t+G)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) : ¬ Late.Range r u := by
  intro rg
  unfold Late.Range at rg
  rw [tt] at rg
  dsimp only at rg
  let s := (2*b+8*t+4*G+3)/3
  let h := r.val/2-(t+2-t)-1
  let N := c-1-(r.val+s)
  let W := t+3+s/2
  have sm : 2*t+4<s := by unfold s; omega
  have sl : s≤t+h := by unfold h s; omega
  have ng : G≤N := by unfold N s; omega
  have top : W+N+2*t+2+(G-1)≤s := by unfold W N s; omega
  have lim : W+N-1+4*G≤3*N+t := by unfold W N s; omega
  have g : c-(max r.val r.val+h+1+t)=G := by rw [max_self];unfold h;omega
  have bound : ∀ l : Fin (t+2) → ℕ, Prices u l → l z=1 := by
    intro l prices
    have ⟨le,pos⟩ := prices z r ez
    have pp := pos (by omega)
    have mem : z ∈ univ \ tips u := by simp [tips,ez]
    have sub : ((univ \ tips u).filter fun j => l j < l z) ⊂ (univ \ tips u) := by
      refine ⟨filter_subset _ _,fun inc => ?_⟩
      have := inc mem
      simp at this
    have less := card_lt_card sub
    have total := card_sdiff_add_card_eq_card (subset_univ (tips u))
    rw [card_univ,Fintype.card_fin,tt] at total
    omega
  have cnt : count r r s t 1=W := by
    unfold count W
    rw [if_pos (.inl rfl)]
    omega
  have block : ∀ v≤W+N-1, ¬ Window r r u s t h v := by
    rintro v cap win
    unfold Window at win
    dsimp only at win
    rw [g] at win
    rcases win with ⟨_,_,w|⟨L,_,_,ok,_⟩⟩
    · omega
    exact tightG lo ng (by omega) ok
  have stop : ∀ δ, ¬ Step r r u s t h 1 δ := by
    intro δ yes
    unfold Step at yes
    rw [cnt] at yes
    rcases yes with e|⟨_,e⟩|⟨_,_,e⟩|win
    · omega
    · omega
    · omega
    exact block _ (by omega) win
  have hp := rg.2 s (by omega) sl
  rcases hp with ⟨l,pr,ac⟩|⟨i,k,δ,l,_,pos,_,ce,ord,ac⟩|extra
  · have step := ac z r ez (by omega)
    rw [bound l pr] at step
    exact stop 0 step
  · rcases ord.2 z r ez (by omega) with ⟨eq,le⟩|⟨_,step⟩
    · have := bound l ord.1
      subst i
      rw [show k=1 by omega,cnt] at ac
      rcases ac with ⟨short,win⟩|⟨_,big⟩
      · exact block _ (by unfold N;omega) win
      unfold N at top
      omega
    rw [bound l ord.1] at step
    exact stop δ step
  obtain ⟨h,K,_,_,_,_,he,_,gain,_,_,_,fee⟩ := extra
  rw [cnt] at fee
  unfold N at top
  omega
#print axioms lateExcluded


end BurrP1.Twin.Spine.Packing
