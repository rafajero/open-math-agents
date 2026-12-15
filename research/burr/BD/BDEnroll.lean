import PairStage
/- BD, inscrição no estágio bipartido. Adaptação de AVEnroll. -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}

namespace PairStage
open Wide Ascent

set_option maxHeartbeats 3700000
theorem enroll (ori : ∀ x y,A x y → ¬ A y x) {f : V → ℕ} (peak : Peak A m s f) {x : V} (z : f x=0)
    (arc : 0 < s → PairStage.Need A f x s) :
    ¬ Bill A m f x s (inc A (High f s) x).card := by
  intro big
  let O := out A (Mark f) x
  let top := if 0<s then O.sup f else 0
  have mx (pos : 0<s) (u) (e : A x u) (q : 0<f u) : f u ≤ top := by
    rw [show top=O.sup f from if_pos pos]
    exact le_sup (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,q⟩,e⟩ : u∈O)
  have hi : s ≤ top := by
    by_cases pos : 0<s
    · obtain ⟨y,e,h⟩ := (arc pos).1
      exact h.ge.trans (mx pos y e (by omega))
    omega
  have ready (nz : 0<top) : PairStage.Need A f x top := by
    have pos : 0<s := by by_contra a;rw [show top=0 from if_neg a] at nz;omega
    by_cases eq : s=top
    · rw [←eq];exact arc pos
    have ne : O.Nonempty := by
      by_contra h
      simp [top,pos,not_nonempty_iff_eq_empty.mp h] at nz
    obtain ⟨y,hy,h⟩ := O.exists_max_image f ne
    have e := (mem_filter.mp hy).2
    have fy : f y=top := by
      rw [show top=O.sup f from if_pos pos]
      exact le_antisymm (le_sup hy) (Finset.sup_le h)
    obtain ⟨u,a,b⟩ := (arc pos).1
    exact ⟨⟨y,e,fy⟩,fun _ => ⟨u,y,a,e,by omega,by omega,by omega,by omega,
      by rintro rfl;omega⟩⟩
  let g := fun v => if v=x then top+1 else f v
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    · subst v;omega
    exact .inl rfl
  have ok : Stage A m s g := by
    apply Stage.grow A peak.1 up
    · intro v a
      by_cases e : v=x
      · subst v
        rw [show g x=top+1 from if_pos rfl] at a ⊢
        simp only [Nat.add_sub_cancel]
        apply PairStage.carry A (ready (by omega))
        · intro y _ r
          rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega),r]
        intro _ y _ _ _
        rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega)]
        omega
      have q : g v=f v := if_neg e
      rw [q] at a ⊢
      apply PairStage.carry A (peak.1.path v a)
      · intro y _ r
        rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega),r]
      intro _ y _ _ _
      rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega)]
      omega

    · intro v u _ pu less
      simp only [g,if_neg (show u≠x by rintro rfl;omega),if_neg (show v≠x by rintro rfl;omega)]
      exact less
    · intro pos v u e zero pv pu
      have same : v=x := by by_contra ne;rw [show g v=f v from if_neg ne] at pv;omega
      subst v
      have := mx pos u e pu
      simp only [g,if_pos rfl,if_neg (show u≠x by rintro rfl;omega)]
      omega
    intro v zero pv
    have same : v=x := by by_contra ne;rw [show g v=f v from if_neg ne] at pv;omega
    subst v
    refine ⟨⟨big.1.1,fun pos => ?_⟩,big.2⟩
    have bd : Terminal.debit A g s x ≤ (inc A (High f s) x).card := by
      apply card_le_card
      intro v hv
      obtain ⟨a,_⟩ := mem_filter.mp hv
      obtain ⟨h,e⟩ := mem_filter.mp a
      have high := (mem_filter.mp h).2
      rw [show g v=f v from if_neg (by rintro rfl;exact ori _ _ e e)] at high
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,high⟩,e⟩
    exact le_trans (Nat.add_le_add_left bd _) (big.1.2 pos)
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)
#print axioms enroll
end PairStage
end BurrP1.Twin.Spine
