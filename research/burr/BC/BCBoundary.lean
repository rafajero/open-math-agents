import BCPivot

namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 4000000

/-- A numerical obstruction for every choice of the number of windows. -/
theorem narrow {N W : ℕ} (ng : 5≤N) (lim : W+4≤3*N) :
    ¬ Enough N 5 16 W := by
  rintro ⟨_,lt|⟨m,_,large,_,wide⟩⟩
  · omega
  have e : (m-1)*N = 3*N + (m-4)*N := by
    rw [←Nat.add_mul,show 3+(m-4)=m-1 by omega]
  have low := Nat.mul_le_mul_left (m-4) ng
  omega
#print axioms narrow

/-- This obstruction is to Scope for the given presentation only. -/
theorem excluded {b c : ℕ} (large : b=298 ∨ 301≤b) (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl r) : ¬ Scope r u := by
  rintro (old|⟨_,rg⟩)
  · exact Detour.beyond (by omega) r r rv sz rfl u tt z ez old
  unfold Range at rg
  rw [tt] at rg
  dsimp only at rg
  let s := (2*b+141)/3
  let h := (r.val-1)/2-(18-16)
  let N := c-1-(r.val+s)
  let W := 19+s/2
  have sm : 36<s := by unfold s; omega
  have sl : s≤16+h := by unfold h s; omega
  have ng : 5≤N := by unfold N s; omega
  have top : W+N+32≤s := by unfold W N s; omega
  have lim : W+N-1+4≤3*N := by unfold W N s; omega
  have g : c-(max r.val r.val+h+1+16)=5 := by rw [max_self];unfold h;omega
  have bound : ∀ l : Fin 18 → ℕ, Prices u l → l z=1 := by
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
  have cnt : count r r s 16 1=W := by
    unfold count W
    rw [if_pos (.inl rfl)]
    omega
  have block : ∀ v≤W+N-1, ¬ Window r r u s 16 h v := by
    rintro v cap win
    unfold Window at win
    dsimp only at win
    rw [g] at win
    rcases win with ⟨_,_,w|⟨L,_,_,ok,_⟩⟩
    · omega
    exact narrow ng (by omega) ok
  have stop : ∀ δ, ¬ Step r r u s 16 h 1 δ := by
    intro δ yes
    unfold Step at yes
    rw [cnt] at yes
    rcases yes with e|⟨_,e⟩|⟨_,_,e⟩|win
    · omega
    · omega
    · omega
    exact block _ (by omega) win
  rcases rg.2 s (by omega) sl with ⟨l,pr,ac⟩|⟨i,k,δ,l,_,pos,_,ce,ord,ac⟩
  · have step := ac z r ez (by omega)
    rw [bound l pr] at step
    exact stop 0 step
  rcases ord.2 z r ez (by omega) with ⟨eq,le⟩|⟨_,step⟩
  · have := bound l ord.1
    subst i
    rw [show k=1 by omega,cnt] at ac
    rcases ac with ⟨short,win⟩|⟨_,big⟩
    · exact block _ (by unfold N;omega) win
    unfold N at top
    omega
  rw [bound l ord.1] at step
  exact stop δ step
#print axioms excluded

/-- Exact arithmetic range of this sufficient condition on the pivot family. -/
theorem pivotIff {b c : ℕ} (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    Scope r u ↔ b≤297 ∨ b=299 ∨ b=300 := by
  constructor
  · intro valid
    by_contra bad
    exact excluded (by omega) r rv sz u tt z ez valid
  intro small
  exact through small r r rv sz rfl u tt z ez src
#print axioms pivotIff

end BurrP1.Twin.Spine.Packing
