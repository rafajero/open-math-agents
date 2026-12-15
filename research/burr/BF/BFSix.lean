import BFGroup

namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 6000000

/-- Six tip counts with two path requests, uniformly in the parameter t. -/
theorem plusSix {b c t : ℕ} (bt : 3≤b) (lo : 19≤t) (hi : t≤24)
    (small : b≤14*t+95 ∨ b=14*t+97 ∨ b=14*t+98) (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+t+4)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    DualRank.Upper r u ∧ WideRank.Range r u := by
  obtain ⟨y,j,ey,last⟩ := src
  have ne : y≠z := by
    intro eq
    rw [eq,ez] at ey
    have := Sum.inl.inj ey
    omega
  let S := univ \ tips u
  have size : S.card=2 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (tips u))
    rw [card_univ,Fintype.card_fin,tt] at h
    unfold S
    omega
  have cover : ({y,z} : Finset (Fin (t+2)))=S := by
    apply eq_of_subset_of_card_le
    · refine insert_subset (by simp [S,tips,ey]) ?_
      simp [S,tips,ez]
    rw [card_pair ne,size]
  have only (v k) (ev : u v=Sum.inl k) (nk : k.val+1<c) : v=z ∧ k=r := by
    have hv : v∈S := by simp [S,tips,ev]
    rw [←cover,mem_insert,mem_singleton] at hv
    rcases hv with h|h
    · rw [h,ey] at ev
      have := Sum.inl.inj ev
      omega
    rw [h,ez] at ev
    exact ⟨h,(Sum.inl.inj ev).symm⟩
  let l (v : Fin (t+2)) : ℕ := if v=z then 1 else 0
  have lz : l z=1 := by simp [l]
  have prices : Prices u l := by
    intro v k ev
    refine ⟨?_,fun nk => by rw [(only v k ev nk).1,lz]⟩
    by_cases eq : v=z
    · rw [eq,lz]
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨by simp [tips,ey],by simp [l,ne]⟩⟩
    simp [l,eq]
  constructor
  · intro v k e
    by_cases h : k.val+1<c
    · rw [(only v k e h).2]
    omega
  unfold WideRank.Range
  rw [tt]
  dsimp only
  refine ⟨by omega,?_⟩
  intro s ts sl
  by_cases cheap : s≤2*t+2
  · left
    refine ⟨l,prices,?_⟩
    intro v k ev nk
    obtain ⟨eq,kr⟩ := only v k ev nk
    rw [eq,kr,lz]
    exact .inl (by omega)
  right
  have order (δ : ℕ) : Order r r u s t (r.val/2-(t+2-t)-1) 1 δ l := by
    refine ⟨prices,?_⟩
    intro v k ev nk
    obtain ⟨eq,kr⟩ := only v k ev nk
    exact .inl ⟨kr,by rw [eq,lz]⟩
  let N := c-1-(r.val+s)
  have len : N+r.val+s+1=c := by unfold N;omega
  have wide : count r r s t 1=t+3+s/2 := by
    unfold count
    rw [if_pos (.inl rfl)]
    omega
  by_cases large : s<N+(t+3+s/2)+2*t+2
  · refine ⟨r,1,N+2*t+2,l,le_rfl,le_rfl,by omega,by omega,order _,.inr ?_⟩
    omega
  refine ⟨r,1,N-1,l,le_rfl,le_rfl,by omega,by omega,order _,.inl ⟨by omega,?_⟩⟩
  unfold Window
  dsimp only
  refine ⟨by omega,by omega,.inr ⟨s,le_rfl,by omega,?_,?_⟩⟩
  · rw [max_self,show c-(r.val+(r.val/2-(t+2-t)-1)+1+t)=6 by omega]
    refine ⟨by omega,.inr ⟨4,by omega,by omega,by omega,?_⟩⟩
    omega
  intro v k ev nk after
  have := (only v k ev nk).2
  omega
#print axioms plusSix

end BurrP1.Twin.Spine.Packing
