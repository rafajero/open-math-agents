import BBGroup

namespace BurrP1.Twin.Spine.Detour
open Finset Wide Tier Cross
open scoped Classical
set_option maxHeartbeats 3000000

/-- The two path requests are determined by one at the pivot and
one at the source. The new sufficient condition reaches b = 117. -/
theorem through {b c : ℕ} (small : b≤117) (r i : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20) (iv : i.val=r.val)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl i) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    Detour.Scope r u := by
  have one : Single i u := by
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
    intro v l ev nl
    have hv : v∈S := by simp [S,tips,ev]
    rw [←cover,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · rw [ey] at ev
      have := Sum.inl.inj ev
      omega
    rw [ez] at ev
    exact (Sum.inl.inj ev).symm
  apply bounded one (by omega)
  exact ⟨by omega,fun no => (no src).elim⟩
#print axioms through

/-- Failure of the combined criterion on the specified presentation
does not imply failure of the embedding. -/
theorem beyond {b c : ℕ} (large : 118≤b) (r i : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20) (iv : i.val=r.val)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl i) : ¬ Detour.Scope r u := by
  rintro (old|⟨j,one,rg⟩)
  · exact Cross.remaining (by omega) r i rv sz iv u tt z ez old
  rw [←one z i ez (by omega),tt] at rg
  rcases rg with a|a|⟨_,arm⟩
  · omega
  · omega
  have := arm.1
  omega
#print axioms beyond

end BurrP1.Twin.Spine.Detour
