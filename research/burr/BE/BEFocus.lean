import BECross
namespace BurrP1.Twin.Spine.ArcBand
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


def Focus (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  ∃ i : Fin c, Sites r i u ∧ (i.val<r.val ∨
    2*(c-1-i.val)≤r.val+2*t+4 ∨ 3*(i.val+(r.val/2-(d-t)))+4*t≤3*c)

theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (rg : Focus r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  by_cases easy : Rebate.Near r u
  · exact Rebate.near ori chi hr easy
  obtain ⟨i,one,scope⟩ := rg
  have few := Side.tipCount src
  unfold Side.Range at old
  unfold Rebate.Near at easy
  push Not at easy
  obtain ⟨z,j,e,big,long⟩ := easy
  have base := one z j e (by omega)
  have ri : r.val≤ i.val := by omega
  have span : r.val+2*(tips u).card+4 < 2*(c-1-i.val) := by omega
  by_cases many : 2*(tips u).card+2<d
  · apply Side.combined ori chi hr (.inr ⟨src,.inl ?_⟩)
    unfold Side.Bridge
    dsimp only
    intro v l a h
    rcases one v l a h with eq|⟨_,late⟩
    case inr => exact .inl (by omega)
    rw [eq]
    refine .inr ⟨ri,by omega,?_⟩
    intro y j f t;have := one y j f t;omega
  exact ArcBand.crossed ori chi (by omega) src rfl few rfl (by omega) one ri (by omega)
    (by omega) (by omega)
#print axioms occupied

/-- Uniform in both arm lengths and the position and multiplicity of
    the first site, with any number of protected later sites. -/
theorem uniform (_hr : 3≤r.val) (one : Sites r i u)
    (budget : (tips u).card≤3*(d-(tips u).card)+12)
    (short : ¬ Side.Range r u) : Focus r u := by
  unfold Side.Range at short
  refine ⟨i,one,?_⟩
  omega
#print axioms uniform

end BurrP1.Twin.Spine.ArcBand
