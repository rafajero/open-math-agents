import BAGroup

namespace BurrP1.Twin.Spine.Cross
open Finset Wide Tier Rebook Retry
open scoped Classical
set_option maxHeartbeats 4100000

/-- A family outside the combined sufficient tests for this presentation. -/
theorem outside {b c : ℕ} (hb : 23≤b) (r i : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20) (iv : i.val=r.val)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl i) : ¬ Cross.Covered r u := by
  have non : i.val+1<c := by omega
  intro union
  have prev : Retry.Covered r u := by
    rcases union with yes|⟨j,one,price⟩
    · exact yes
    rw [←one z i ez non,tt] at price
    omega
  have old : ¬Side.Coverage r u := by
    rintro ((h|h)|⟨_,h|h|h⟩)
    · unfold Side.Range at h;rw [tt] at h;omega
    · have hx := h z i ez
      rw [tt] at hx;omega
    · unfold Side.Bridge at h
      rw [tt] at h;dsimp only at h
      have hx := h z i ez non;omega
    · unfold Side.Cluster at h;rw [tt] at h;dsimp only at h
      have hx := (h z i ez non).2 z i ez non;omega
    let L := fun v => Secure.loss r (c-r.val-1) (u v)
    have count : (univ.filter fun j => L j<L z).card<18 := by
      have lt : univ.filter (fun j => L j<L z) ⊂ univ := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,fun he => ?_⟩
        have hz : z∈univ.filter (fun j => L j<L z) := by rw [he];exact mem_univ _
        exact (lt_irrefl _ (mem_filter.mp hz).2)
      simpa using card_lt_card lt
    have hx : L z≤(univ.filter fun j => L j<L z).card := h z
    have v : L z=18 := by
      simp only [L,ez,Secure.loss,Sum.elim_inl]
      split_ifs <;> omega
    omega
  have fail : ¬ Test r u 16 ((r.val-1)/2-(18-16)) := by
    rintro ⟨C,ok⟩
    obtain ⟨_,L,h⟩ := ok (b+14) (by omega) (by omega)
    obtain ⟨price,_,paid⟩ := h z i ez
    let S := univ \ tips u
    have card : S.card=2 := by
      have h := card_sdiff_add_card_eq_card (subset_univ (tips u))
      rw [card_univ,Fintype.card_fin,tt] at h;unfold S;omega
    have lt : S.filter (fun j => L j<L z) ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,fun he => ?_⟩
      have hz : z∈S.filter (fun j => L j<L z) := by rw [he];simp [S,tips,ez]
      exact lt_irrefl _ (mem_filter.mp hz).2
    have v := price.trans_lt (card_lt_card lt)
    rw [card] at v
    rcases paid (.inl (by omega)) with a|⟨a,_⟩
    · unfold Rebook.cost at a;omega
    unfold endOf at a;omega
  rcases prev with ((h|⟨_,h⟩)|h|h|h|h)
  · exact old h
  · rw [tt] at h;exact fail h
  · unfold Range at h;rw [tt] at h;dsimp only at h;omega
  · have hx := h z i ez (by omega)
    rw [tt] at hx;omega
  · let L := fun v => Rebate.loss r (c-r.val-1) (u v)
    have count : (univ.filter fun j => L j<L z).card<18 := by
      have lt : univ.filter (fun j => L j<L z) ⊂ univ := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,fun he => ?_⟩
        have hz : z∈univ.filter (fun j => L j<L z) := by rw [he];exact mem_univ _
        exact (lt_irrefl _ (mem_filter.mp hz).2)
      simpa using card_lt_card lt
    have hx : L z≤(univ.filter fun j => L j<L z).card := h z
    have v : L z=18 := by
      simp only [L,ez,Rebate.loss,Sum.elim_inl]
      split_ifs <;> omega
    omega
  unfold Lane Window at h;rw [tt] at h;dsimp only at h;omega
#print axioms outside

theorem remaining {b c : ℕ} (hb : 23≤b) (r i : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+20) (iv : i.val=r.val)
    (u : Fin 18 → Wide.Base c) (tt : (tips u).card=16)
    (z : Fin 18) (ez : u z=Sum.inl i) : ¬ Cross.Scope r u := by
  rintro (cov|⟨_,fans0⟩)
  · exact outside hb r i rv sz iv u tt z ez cov
  unfold Fans at fans0
  rw [tt] at fans0
  have pay := fans0 (b+14) (by omega) (by omega) z i ez (.inl (by omega))
  rcases pay with a|⟨_,a,_⟩ <;> omega
#print axioms remaining

end BurrP1.Twin.Spine.Cross
