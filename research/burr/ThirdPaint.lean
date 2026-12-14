import ThirdRank
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}


namespace Third

omit [Fintype V] [DecidableRel A] in
theorem single (f : V → ℕ) (x : V) (no : ¬ Two A f x)
    (U : Finset V) (arcs : ∀ u ∈ U, A x u ∧ f u=1) : U.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y a z b
  by_contra ne
  exact no ⟨y,z,(arcs _ a).1,(arcs _ b).1,(arcs _ a).2,(arcs _ b).2,ne⟩

set_option maxHeartbeats 1600000 in
include ori in
theorem longFork (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ s f, Stage A m s f ∧ ∃ v, c ≤ f v := by
  by_contra! bd
  obtain ⟨f,ok⟩ := stages A ori bd c
  have cap := bd c f ok
  let H := univ.filter fun x => f x=1
  have thin (x) (h : x ∈ H) : (inc (Thirteen.flip A) H x).card < 2 := by
    have := single A f x (ok.first (by omega) x (mem_filter.mp h).2) (inc (Thirteen.flip A) H x)
      (fun _ u => ⟨(mem_filter.mp u).2,(mem_filter.mp (mem_filter.mp u).1).2⟩)
    omega
  obtain ⟨w,wp⟩ := cheap (Thirteen.flip A) H thin
  have pw := reverseProper A wp
  let p (x : V) : Fin (2*(m+1)+1) := ⟨if f x=1 then (w x).val else f x+1,by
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
        (mem_filter.mpr ⟨mem_univ _,by omega⟩) e (Fin.ext this)
    · omega
    · omega
    rcases ((fromRel_adj _ _ _).mp e).2 with z|z
    · exact ok.low _ _ z (by omega) (cap x).le (by omega)
    exact ok.low _ _ z (by omega) (cap y).le (by omega)
  let B := univ \ Mark f
  let extra := fun x => (Mark f).filter (fun y => A x y)
  refine (biPaint (fromRel A) (m:=m+1) (B:=B) (F:=Mark f)
    (Finset.disjoint_left.mpr (fun _ u => (mem_sdiff.mp u).2))
      (inc A B) (inc A (Mark f)) extra p ?_ ?_ ?_ pc).elim ?_
  · intro x a
    have z : f x=0 := Nat.eq_zero_of_not_pos fun h =>
      (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have fee : ((extra x).image p).card ≤ m-(inc A B x).card+2 := by
      by_cases sm : (extra x).card ≤ 1
      · exact card_image_le.trans (by omega)
      obtain ⟨v,hv,w',hw,n⟩ := one_lt_card.mp (by omega : 1 < (extra x).card)
      obtain ⟨y,hy,top⟩ := (extra x).exists_max_image f ⟨v,hv⟩
      have pos := (mem_filter.mp (mem_filter.mp hy).1).2
      have need : Need A f x (f y) := by
        have a := (mem_filter.mp (mem_filter.mp hv).1).2
        have b := (mem_filter.mp (mem_filter.mp hw).1).2
        have := top v hv
        have := top w' hw
        refine ⟨⟨y,(mem_filter.mp hy).2,rfl⟩,?_,?_⟩
        · intro h
          exact ⟨v,w',(mem_filter.mp hv).2,(mem_filter.mp hw).2,by omega,by omega,n⟩
        intro h
        exact ⟨v,w',(mem_filter.mp hv).2,(mem_filter.mp hw).2,a,by omega,b,by omega,n⟩
      have bill : (inc A B x).card + f y ≤ m := ok.fee x (f y) z need pos (cap y)
      apply smallImage
      intro u hu
      have := top u hu
      have := (w u).isLt
      dsimp only [p];split <;> omega
    have dis : Disjoint (inc A B x) (inc A (Mark f) x) :=
      Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mp t).1
    have sub : inc A B x ∪ inc A (Mark f) x ⊆ inc A univ x := union_subset
      (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
    have h := (card_le_card sub).trans (ok.small x z (by omega))
    rw [card_union_of_disjoint dis] at h
    omega
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inl (mem_filter.mpr ⟨a,t⟩))
    exact .inl (mem_filter.mpr ⟨b,t⟩)
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inr (mem_filter.mpr ⟨b,t⟩))
    exact .inr (.inl (mem_filter.mpr ⟨b,t⟩))
  intro g k
  obtain ⟨_,pg⟩ := k
  have all (z : V) : z ∈ B ∪ Mark f := by by_cases a : z ∈ Mark f <;> simp [B,a]
  have col : (fromRel A).Colorable (2*(m+1)+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have lt : 2*(m+1)+2 ≤ 2*(m+1)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

#print axioms single
#print axioms longFork
end Third
end BurrP1.Twin.Spine
