import AUChoice
namespace BurrP1.Twin.Spine.Secure
open DownCut (Line down)
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] {c d a m : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : DownCut.Stage A r.val a m r.val f)
  (size : r.val+a+1=c) (tr : Line A f r a p w) (budget : c+d=m+1)

set_option maxHeartbeats 3600000 in
include ori ok size tr budget in
theorem tip (big : 4≤r.val) (safe : Safe A f r p w) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+1 := by
  obtain ⟨t,ts,lt,cnt,more⟩ := ok.strong w (by have := tr.wp;omega)
  let B := insert w (univ.image p)
  let J := inc A (pool f t) w ∩ B
  let D := univ.filter fun j => p j∈J
  let E := D.filter fun j => f w < f (p j)
  have what (j) (h : j∈D) : t<f (p j) ∧ A (p j) w := by
    obtain ⟨m,e⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp h).2).1
    exact ⟨(mem_filter.mp m).2.resolve_left (tr.positive j).ne',e⟩
  have sub : J ⊆ D.image p := by
    intro v hv
    obtain ⟨u,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · subst v;have g := (mem_filter.mp u).2;exact False.elim (ori _ _ g g)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have bound : J.card ≤ D.card := (card_le_card sub).trans card_image_le
  have dc : D.card≤c := by simpa using card_le_univ D
  have large (j) (h : j∈E) : r.val≤j.val :=
    le_of_not_gt fun l => ((mem_filter.mp h).2).not_ge (tr.low _ l)
  have ec : E.card≤c-r.val := width E r.val c (fun j h => ⟨large j h,j.isLt⟩)
  have debit : D.card ≤ E.card + Terminal.debit A f t w := by
    have discount : (D \ E).card ≤ Terminal.debit A f t w := by
      rw [← card_image_of_injective _ tr.inj]
      apply card_le_card
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨h,l⟩ := mem_sdiff.mp hj
      obtain ⟨rank,arc⟩ := what j h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rank⟩,arc⟩,
        le_of_not_gt fun k => l (mem_filter.mpr ⟨h,k⟩)⟩
    have := card_sdiff_add_card_eq_card (show E⊆D from filter_subset _ _)
    omega
  have part : (inc A (pool f t) w \ B).card+J.card=(inc A (pool f t) w).card :=
    card_sdiff_add_card_inter _ _
  have ext := card_le_card (show inc A (pool f t) w \ B ⊆ inc A univ w \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change d ≤ (inc A univ w \ B).card+1
  by_cases eq : t=r.val
  · obtain ⟨double,desc⟩ := more eq
    have high : r.val<f w := by omega
    rcases safe high with cap | none
    · omega
    have empty : E.card=0 := by
      by_contra! ne
      obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<E.card)
      obtain ⟨jd,s⟩ := mem_filter.mp hj
      exact s.not_ge (none _ (large _ hj) (what j jd).2)
    omega
  simp only [TightStage.cost,if_neg eq] at cnt
  omega
#print axioms tip
end BurrP1.Twin.Spine.Secure
