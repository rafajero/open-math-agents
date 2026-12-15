import BDRank
/- BD, coloração com duas cores no primeiro posto. Adaptação de AVPaint. -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}

namespace PairStage
open Wide Ascent
open Rich (Low rankColors)
open Unified (both)

set_option maxHeartbeats 3800000 in
include ori in
theorem reach (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ s f, Stage A m s f ∧ ∃ v, c ≤ f v := by
  by_contra! bd
  obtain ⟨f,ok⟩ := stages A ori bd c
  have cap := bd c f ok
  obtain ⟨w,pw⟩ := ok.first (by omega)
  let p (x : V) : Fin (2*(m+1)+1) := ⟨if f x=1 then (w x).val+1 else f x+1,by
    have := cap x;have := (w x).isLt;split <;> omega⟩
  have pc : Proper A (Mark f) p := by
    intro x a y b e eq
    have u := (mem_filter.mp a).2
    have v := (mem_filter.mp b).2
    have := congrArg Fin.val eq
    have wx := (w x).isLt
    have wy := (w y).isLt
    dsimp only [p] at this
    split_ifs at this
    · exact pw x (mem_filter.mpr ⟨mem_univ _,by omega⟩) y
        (mem_filter.mpr ⟨mem_univ _,by omega⟩) e (Fin.ext (by omega))
    · omega
    · omega
    rcases ((fromRel_adj _ _ _).mp e).2 with z|z
    · exact ok.low _ _ z (by omega) (cap x).le (by omega)
    exact ok.low _ _ z (by omega) (cap y).le (by omega)
  let B := univ \ Mark f
  let extra := fun x => (Mark f).filter (fun y => A x y)
  let top := fun x => if (extra x).card ≤ 1 then 0 else (extra x).sup f
  let spill := fun x => inc A (Mark f ∩ pool f (top x)) x
  let exc := fun x => (Mark f).filter fun y => A x y ∨ (A y x ∧ f y ≤ top x)
  refine (biPaint (fromRel A) (m:=m+1) (B:=B) (F:=Mark f)
    (Finset.disjoint_left.mpr (fun _ u => (mem_sdiff.mp u).2))
      (inc A B) spill exc p ?_ ?_ ?_ pc).elim ?_
  · intro x a
    have z : f x=0 := Nat.eq_zero_of_not_pos fun h =>
      (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have dis : Disjoint (inc A B x) (spill x) :=
      Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp (mem_filter.mp h).1).2
          (mem_inter.mp (mem_filter.mp t).1).1
    by_cases sm : (extra x).card ≤ 1
    · -- Com até uma saída, cobramos todas as entradas separadamente.
      have sub : inc A B x ∪ spill x ⊆ inc A univ x := union_subset
        (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
      have h := (card_le_card sub).trans (ok.small x z (by omega))
      rw [card_union_of_disjoint dis] at h
      have e : exc x ⊆ extra x := by
        intro v hv
        obtain ⟨l,j⟩ := mem_filter.mp hv
        have := (mem_filter.mp l).2
        have a : top x=0 := if_pos sm
        exact mem_filter.mpr ⟨l,j.resolve_right (fun h => by omega)⟩
      have := card_image_le (s:=exc x) (f:=p)
      have := card_le_card e
      omega
    obtain ⟨v,hv,w',hw,n⟩ := one_lt_card.mp (by omega : 1 < (extra x).card)
    obtain ⟨y,hy,top'⟩ := (extra x).exists_max_image f ⟨v,hv⟩
    have eq : top x = f y := by
      unfold top;rw [if_neg sm]; exact le_antisymm (Finset.sup_le top') (le_sup hy)
    have pos := (mem_filter.mp (mem_filter.mp hy).1).2
    have need : PairStage.Need A f x (f y) := by
      have a := (mem_filter.mp (mem_filter.mp hv).1).2
      have b := (mem_filter.mp (mem_filter.mp hw).1).2
      have := top' v hv
      have := top' w' hw
      refine ⟨⟨y,(mem_filter.mp hy).2,rfl⟩,?_⟩
      intro _
      exact ⟨v,w',(mem_filter.mp hv).2,(mem_filter.mp hw).2,a,by omega,b,by omega,n⟩
    have bill := ok.fee x (f y) z need pos (cap y)
    -- As cores excepcionais pertencem a [1, f y+1].
    have fee : ((exc x).image p).card ≤ f y+1 := by
      have sub : ((exc x).image p).image Fin.val ⊆ Icc 1 (f y+1) := by
        intro k hk
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        obtain ⟨l,j⟩ := mem_filter.mp hu
        have lim : f u ≤ f y := j.elim (fun t => top' u (mem_filter.mpr ⟨l,t⟩)) (fun h => by omega)
        have := (w u).isLt
        apply mem_Icc.mpr
        dsimp only [p];split <;> omega
      have r := card_le_card sub
      rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at r
      omega
    have adj : exc x ⊆ out A (Low f (f y)) x ∪ inc A (Low f (f y)) x := by
      intro u hu
      obtain ⟨l,j⟩ := mem_filter.mp hu
      have a := (mem_filter.mp l).2
      rcases j with h|⟨h,t⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,
          top' u (mem_filter.mpr ⟨l,h⟩)⟩,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,by omega⟩,h⟩)
    have count := (card_image_le (f:=p)).trans ((card_le_card adj).trans (card_union_le _ _))
    have tight : ((exc x).image p).card ≤
        ((out A (Low f (f y)) x).image f).card + 2 + (inc A (Low f (f y)) x).card := by
      have cost := rankColors p f (out A (Low f (f y)) x) (by
        intro v hv
        have := (w v).isLt
        dsimp only [p]
        split <;> omega)
      have e := card_le_card (image_mono (f:=p) adj)
      rw [image_union] at e
      exact e.trans ((card_union_le _ _).trans (Nat.add_le_add cost card_image_le))
    have sub : inc A B x ∪ spill x ⊆ inc A (pool f (f y)) x := by
      apply union_subset
      · apply filter_subset_filter
        intro v hv
        have l : ¬ 0 < f v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
        exact mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩
      apply filter_subset_filter
      intro v hv
      rw [← eq]
      exact (mem_inter.mp hv).2
    have h := card_le_card sub
    rw [card_union_of_disjoint dis] at h
    by_contra! big
    have pay : (inc A (High f (f y)) x).card ≤ (spill x).card := by
      apply card_le_card
      intro v hv
      obtain ⟨mem,e⟩ := mem_filter.mp hv
      have := (mem_filter.mp mem).2
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
        mem_filter.mpr ⟨mem_univ _,.inr (by omega)⟩⟩,e⟩
    have united : ((exc x).image p).card ≤ ((both A f (f y) x).image f).card+2 := by
      exact (card_le_card (image_mono (f:=p) adj)).trans (rankColors p f (both A f (f y) x) (by
        intro v hv
        have := (w v).isLt
        dsimp only [p];split <;> omega))
    exact bill ⟨⟨⟨⟨by omega,fun _ => by omega⟩,fun _ => by omega⟩,fun _ => by omega⟩,by omega⟩
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inl (mem_filter.mpr ⟨a,t⟩))
    exact .inl (mem_filter.mpr ⟨b,t⟩)
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inr (mem_filter.mpr ⟨b,.inl t⟩))
    by_cases h : f y ≤ top x
    · exact .inr (.inr (mem_filter.mpr ⟨b,.inr ⟨t,h⟩⟩))
    exact .inr (.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,.inr (by omega)⟩⟩,t⟩))
  intro g k
  obtain ⟨_,pg⟩ := k
  have all (z : V) : z ∈ B ∪ Mark f := by by_cases a : z ∈ Mark f <;> simp [B,a]
  have col : (fromRel A).Colorable (2*(m+1)+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have lt : 2*(m+1)+2 ≤ 2*(m+1)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

/-- O certificado reforçado preserva o limiar cromático de Unified. -/
def Full (m : ℕ) (f : V → ℕ) :=
  ∀ x, 0<f x → ∃ q, q<f x ∧ Bill A m f x q (Terminal.debit A f q x)

theorem original {f : V → ℕ} (h : Full A m f) : Unified.Full A m f := by
  intro x hx
  obtain ⟨q,lt,b⟩ := h x hx
  exact ⟨q,lt,b.1⟩

include ori in
theorem fullFork (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, PairStage.Good A f ∧ (∃ v, c ≤ f v) ∧ Full A m f := by
  obtain ⟨_,f,ok,h⟩ := reach A ori hc room chi
  refine ⟨f,ok.path,h,?_⟩
  intro x hx
  obtain ⟨q,_,a,b⟩ := ok.safe x hx
  exact ⟨q,a,b⟩
#print axioms original
#print axioms reach
#print axioms fullFork
end PairStage
end BurrP1.Twin.Spine
