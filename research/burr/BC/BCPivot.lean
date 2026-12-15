import BCGroup

namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 6000000

/-- The pivot family is covered through b = 297 and at 299 and 300.
Use the extension past c when it exhausts the possible starts.
Otherwise, four intervals may share up to four positions in total. -/
theorem through {b c : ℕ} (small : b≤297 ∨ b=299 ∨ b=300) (r i : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20) (iv : i.val=r.val)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl i) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    Packing.Scope r u := by
  by_cases old : b≤117
  · exact .inl (Detour.through old r i rv sz iv u tt z ez src)
  refine .inr ⟨src,?_⟩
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
  have cover : ({y,z} : Finset (Fin 18))=S := by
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
    exact ⟨h,(Sum.inl.inj ev).symm.trans (Fin.ext iv)⟩
  let l (v : Fin 18) : ℕ := if v=z then 1 else 0
  have lz : l z=1 := by simp [l]
  have prices : Prices u l := by
    intro v k ev
    refine ⟨?_,fun nk => by rw [(only v k ev nk).1,lz]⟩
    by_cases eq : v=z
    · rw [eq,lz]
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨by simp [tips,ey],by simp [l,ne]⟩⟩
    simp [l,eq]
  unfold Range
  rw [tt]
  dsimp only
  refine ⟨by omega,?_⟩
  intro s ts sl
  by_cases cheap : s≤34
  · left
    refine ⟨l,prices,?_⟩
    intro v k ev nk
    obtain ⟨eq,kr⟩ := only v k ev nk
    rw [eq,kr,lz]
    exact .inl (by omega)
  right
  have order (δ : ℕ) : Order r r u s 16 ((r.val-1)/2-(18-16)) 1 δ l := by
    refine ⟨prices,?_⟩
    intro v k ev nk
    obtain ⟨eq,kr⟩ := only v k ev nk
    exact .inl ⟨kr,by rw [eq,lz]⟩
  let N := c-1-(r.val+s)
  have len : N+r.val+s+1=c := by unfold N;omega
  have wide : count r r s 16 1=19+s/2 := by
    unfold count
    rw [if_pos (.inl rfl)]
    omega
  by_cases large : s<N+(19+s/2)+32
  · refine ⟨r,1,N+32,l,le_rfl,le_rfl,by omega,by omega,order _,.inr ?_⟩
    omega
  refine ⟨r,1,N-1,l,le_rfl,le_rfl,by omega,by omega,order _,.inl ⟨by omega,?_⟩⟩
  unfold Window
  dsimp only
  refine ⟨by omega,by omega,.inr ⟨s,le_rfl,by omega,?_,?_⟩⟩
  · rw [max_self,show c-(r.val+((r.val-1)/2-(18-16))+1+16)=5 by omega]
    refine ⟨by omega,.inr ⟨4,by omega,by omega,by omega,?_⟩⟩
    omega
  intro v k ev nk after
  have := (only v k ev nk).2
  omega
#print axioms through

end BurrP1.Twin.Spine.Packing
