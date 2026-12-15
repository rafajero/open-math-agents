import BDFull

namespace BurrP1.Twin.Spine.DualRank
open Finset Wide Tier Cross
open scoped Classical
set_option maxHeartbeats 3000000

/-- The pivot and source each carry one request. Both path arms are arbitrary. -/
theorem pivot {c : ℕ} (r : Fin c) (hr : 3≤r.val) (len : r.val+1<c)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    DualRank.Covered r u := by
  have one : Single r u := by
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
  exact DualRank.allLengths hr one (by omega)
#print axioms pivot

theorem noCeiling {b c : ℕ} (r : Fin c) (rv : r.val=2*b+1) (hr : 3≤r.val)
    (sz : c=r.val+b+20)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    DualRank.Covered r u := by
  exact pivot r hr (by omega) u tt z ez src
#print axioms noCeiling
end BurrP1.Twin.Spine.DualRank
