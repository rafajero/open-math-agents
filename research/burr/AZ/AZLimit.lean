import AZFull

namespace BurrP1.Twin.Spine.Retry
open Finset Wide Tier Rebook
open scoped Classical
set_option maxHeartbeats 4100000

/-- A family outside the combined sufficient tests for this presentation. -/
theorem outside {b c : ℕ} (hb : 13≤b) (r i : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+10) (iv : i.val=r.val)
    (u : Fin 8 → Wide.Base c) (tt : (tips u).card=6)
    (z : Fin 8) (ez : u z=Sum.inl i) : ¬ Covered r u := by
  have non : i.val+1<c := by omega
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
    have count : (univ.filter fun j => L j<L z).card<8 := by
      have lt : univ.filter (fun j => L j<L z) ⊂ univ := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,fun he => ?_⟩
        have hz : z∈univ.filter (fun j => L j<L z) := by rw [he];exact mem_univ _
        exact (lt_irrefl _ (mem_filter.mp hz).2)
      simpa using card_lt_card lt
    have hx : L z≤(univ.filter fun j => L j<L z).card := h z
    have v : L z=8 := by
      simp only [L,ez,Secure.loss,Sum.elim_inl]
      split_ifs <;> omega
    omega
  have fail : ¬ Test r u 6 ((r.val-1)/2-(8-6)) := by
    rintro ⟨C,ok⟩
    obtain ⟨_,L,h⟩ := ok (b+4) (by omega) (by omega)
    obtain ⟨price,_,paid⟩ := h z i ez
    let S := univ \ tips u
    have card : S.card=2 := by
      have h := card_sdiff_add_card_eq_card (subset_univ (tips u))
      rw [card_univ,Fintype.card_fin,tt] at h;unfold S;omega
    have lt : S.filter (fun j => L j<L z) ⊂ S := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,fun he => ?_⟩
      have hz : z∈S.filter (fun j => L j<L z) := by rw [he];simp [S,tips,ez]
      exact lt_irrefl _ (mem_filter.mp hz).2
    have v := price.trans_lt (card_lt_card lt)
    rw [card] at v
    rcases paid (.inl (by omega)) with a|⟨a,_⟩
    · unfold cost at a;omega
    unfold endOf at a;omega
  rintro ((h|⟨_,h⟩)|h|h|h|h)
  · exact old h
  · rw [tt] at h;exact fail h
  · unfold Range at h;rw [tt] at h;dsimp only at h;omega
  · have hx := h z i ez (by omega)
    rw [tt] at hx;omega
  · let L := fun v => Rebate.loss r (c-r.val-1) (u v)
    have count : (univ.filter fun j => L j<L z).card<8 := by
      have lt : univ.filter (fun j => L j<L z) ⊂ univ := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,fun he => ?_⟩
        have hz : z∈univ.filter (fun j => L j<L z) := by rw [he];exact mem_univ _
        exact (lt_irrefl _ (mem_filter.mp hz).2)
      simpa using card_lt_card lt
    have hx : L z≤(univ.filter fun j => L j<L z).card := h z
    have v : L z=8 := by
      simp only [L,ez,Rebate.loss,Sum.elim_inl]
      split_ifs <;> omega
    omega
  unfold Lane Window at h;rw [tt] at h;dsimp only at h;omega
#print axioms outside

end BurrP1.Twin.Spine.Retry
