import SpineRemaining
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {d : ℕ}

def Ready (d : ℕ) :=
  ∃ p : Fin 4 → V, Function.Injective p ∧
    (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
    ∀ i : Fin 4, 0 < i.val → d ≤ (inc A univ (p i) \ univ.image p).card

set_option maxHeartbeats 1800000 in
include ori in
theorem ready (chi : ((2*(d+2)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Ready A d := by
  let H := univ.filter fun x => d+2 ≤ (inc A univ x).card
  let B := univ \ H
  let R := Thirteen.flip A
  by_contra no
  have bad : ¬ SpinePath R H (fun _ => 0) 0 4 := by
    rintro ⟨p,pi,h,e⟩
    apply no
    refine ⟨p,pi,e,fun i a => ?_⟩
    have := (mem_filter.mp (h i).1).2
    have := missTwo A ori p pi e univ i a
    omega
  obtain ⟨f,opt⟩ := best R H (fun _ => 0) 0 (by decide : 0 < 4) bad
  have bd (x) := bounded R _ _ _ (by decide : 0 < 4) bad opt.1 x
  have pos (x) (h : x ∈ H) : 0 < f x := Nat.pos_of_ne_zero
    (fun z => (Nat.not_lt_zero _ (start R _ _ _ opt h z)))
  let col := fun x => (⟨f x-1,by have := bd x;omega⟩ : Fin (2*(d+2)+1))
  let N := fun x => H.filter ((fromRel A).Adj x)
  have budget (x) (hx : x ∈ B) : 2*(inc A B x).card + (∅ : Finset V).card + ((N x).image col).card ≤ 2*(d+2) := by
    have small : (inc A univ x).card < d+2 := lt_of_not_ge fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have sub : inc A B x ⊆ inc A univ x := filter_subset_filter _ (subset_univ _)
    have pay : ((N x).image col).card ≤ 3 := by
      apply smallImage
      intro y _
      change f y - 1 < 3
      have := bd y
      omega
    rw [card_empty]
    by_cases cheap : (inc A B x).card ≤ d
    · omega
    have eq := eq_of_subset_of_card_le sub (by omega)
    have pay2 : ((N x).image col).card ≤ 2 := by
      apply smallImage
      intro y hy
      obtain ⟨yh,e⟩ := mem_filter.mp hy
      have xy : A x y := by
        rcases ((fromRel_adj _ _ _).mp e).2 with a|a
        · exact a
        have u : y ∈ inc A univ x := mem_filter.mpr ⟨mem_univ _,a⟩
        rw [← eq] at u
        exact False.elim ((mem_sdiff.mp (mem_filter.mp u).1).2 yh)
      change f y - 1 < 2
      by_contra! high
      have := bd y
      obtain ⟨q,qy,r,s⟩ := traceRank R _ _ _ opt.1 2 y (by omega)
      let p (i : Fin 4) := if i.val=3 then x else q i.val
      have low (i : Fin 4) (h : i.val < 3) : p i ∈ H ∧ f (p i)=i.val+1 := by
        simp only [p,if_neg (show i.val ≠ 3 by omega)]
        have a := r i.val (by omega)
        exact ⟨(opt.1 _ (by rw [a];omega)).1,a⟩
      have top (i : Fin 4) (h : i.val=3) : p i=x := if_pos h
      have nx := (mem_sdiff.mp hx).2
      have inj : Function.Injective p := by
        intro i j e
        by_cases a : i.val=3
        · rw [top i a] at e
          by_cases b : j.val=3
          · exact Fin.ext (by omega)
          exact False.elim (nx (e.symm ▸ (low j (by omega)).1))
        by_cases b : j.val=3
        · rw [top j b] at e
          exact False.elim (nx (e ▸ (low i (by omega)).1))
        have z := (low i (by omega)).2
        rw [e,(low j (by omega)).2] at z
        exact Fin.ext (by omega)
      have edge (i j : Fin 4) (h : i.val+1=j.val) : A (p j) (p i) := by
        by_cases a : j.val=3
        · rw [top j a,show p i=y by simp [p,show i.val=2 by omega,qy]]
          exact xy
        simp only [p,if_neg a,if_neg (show i.val ≠ 3 by omega),← h]
        exact s _ (by omega)
      apply no
      refine ⟨p,inj,edge,fun i h => ?_⟩
      by_cases a : i.val=3
      · rw [top i a]
        have good : inc A B x ⊆ inc A univ x \ univ.image p := by
          intro w hw
          refine mem_sdiff.mpr ⟨sub hw,?_⟩
          rintro v
          obtain ⟨j,_,rfl⟩ := mem_image.mp v
          obtain ⟨b,arc⟩ := mem_filter.mp hw
          by_cases t : j.val=3
          · rw [top j t] at arc
            exact ori _ _ arc arc
          exact (mem_sdiff.mp b).2 (low _ (by omega)).1
        exact le_trans (by omega) (card_le_card good)
      have := (mem_filter.mp (low i (by omega)).1).2
      have := missTwo A ori p inj edge univ i h
      omega
    have := card_le_card sub
    omega
  have pc : Proper A H col := by
    apply reverseProper
    intro x hx y hy e eq
    have a := pos x hx
    have b := pos y hy
    have := congrArg Fin.val eq
    change f x-1=f y-1 at this
    exact apart R opt a b e (by omega)
  obtain ⟨g,_,pg⟩ := biPaint (fromRel A) (m:=d+2) (B:=B) (F:=H)
    (Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
    (inc A B) (fun _ => ∅) N col budget
    (by
      intro x a y b e
      rcases ((fromRel_adj _ _ _).mp e).2 with t|t
      · exact .inr (.inl (mem_filter.mpr ⟨a,t⟩))
      exact .inl (mem_filter.mpr ⟨b,t⟩))
    (fun _ _ _ b e => .inr (.inr (mem_filter.mpr ⟨b,e⟩))) pc
  have all (z : V) : z ∈ B ∪ H := by by_cases t : z ∈ H <;> simp [B,t]
  have color : (fromRel A).Colorable (2*(d+2)+1) :=
    ⟨Coloring.mk g (fun {x y} a => pg _ (all x) _ (all y) a)⟩
  have lt : 2*(d+2)+2 ≤ 2*(d+2)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr color)
  omega
#print axioms ready
end BurrP1.Twin.Spine
