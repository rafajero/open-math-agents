import BGJoin
namespace BurrP1.Twin.Spine.Packing
open Finset Wide Tier
open scoped Classical

/-- Com pedidos internos só no pivô, o maior preço mínimo nesse posto
é o número de pedidos na origem. -/
theorem splitPrice {c d t q : ℕ} (r : Fin c) (u : Fin d → Wide.Base c)
    (tt : (tips u).card=t) (one : Cross.Single r u) (sm : r.val+1<c)
    (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (mc : ArcBand.copies u r + q = d-t) (pos : 1≤q) (used : q<d-t) :
    ∃ l : Fin d → ℕ, Prices u l ∧ (∀ z,u z=Sum.inl r → l z=q) ∧
      ∀ v : Fin d → ℕ, Prices u v → ∃ z, u z=Sum.inl r ∧ v z≤q := by
  let P := univ.filter fun z => u z=Sum.inl r
  let N := univ \ tips u
  change P.card+q=d-t at mc
  have sub : P⊆N := by
    intro z hz
    simp [N,tips,(mem_filter.mp hz).2]
  have size : (N \ P).card=q := by
    have a := card_sdiff_add_card_eq_card (subset_univ (tips u))
    rw [card_univ,Fintype.card_fin,tt] at a
    have b := card_sdiff_add_card_eq_card sub
    change N.card+t=d at a
    omega
  have source : (N \ P).Nonempty := by
    obtain ⟨z,i,e,last⟩ := src
    have ne : i≠r := by intro h;subst i;omega
    exact ⟨z,by simp [N,P,tips,e,ne]⟩
  let l := fun z => if z∈P then q else 0
  have price (z) (e : u z=Sum.inl r) : l z=q :=
    if_pos (show z∈P from mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨l,?_,price,?_⟩
  · intro z i e
    by_cases h : z∈P
    · rw [show l z=q from if_pos h]
      refine ⟨?_,fun _ => by rw [←size];exact source.card_pos⟩
      apply size.ge.trans
      apply card_le_card
      intro y hy
      obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨hy,by rw [show l y=0 from if_neg ny];exact pos⟩
    rw [show l z=0 from if_neg h]
    refine ⟨Nat.zero_le _,?_⟩
    intro internal
    exact (h (mem_filter.mpr ⟨mem_univ _,by rw [e,one z i e internal]⟩)).elim
  intro v hv
  obtain ⟨z,hz,least⟩ := P.exists_min_image v (card_pos.mp (by omega))
  have ez := (mem_filter.mp hz).2
  refine ⟨z,ez,(hv z r ez).1.trans (le_trans (card_le_card ?_) size.le)⟩
  intro y hy
  obtain ⟨ny,lt⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨ny,fun h => lt.not_ge (least y h)⟩

#print axioms splitPrice
end BurrP1.Twin.Spine.Packing
