import DriftFew
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Four independent sufficient conditions. The first uses the earlier
-- jump estimate. The other three do not require l to be large.
def Range (r a l t : ℕ) : Prop :=
  (r+1 ≤ 2*l ∧ Jump.Room (Jump.loss r r) a (l+t)) ∨
  (0<a ∧ Enough r a l t) ∨
  (0<a ∧ Few r a l t) ∨
  (3*r-3 ≤ a ∧ l+(2*r-2) ≤ a ∧ 3*r ≤ a+l+3 ∧ r ≤ t)

theorem uniform (hr : 2 ≤ R) (arm : 3*R ≤ a+3) : Range R a l t := by
  by_cases popular : R+1 ≤ 2*l
  · left
    refine ⟨popular,?_⟩
    unfold Jump.Room Jump.loss
    split_ifs <;> omega
  right
  right
  by_cases large : R ≤ t
  · right;omega
  left
  unfold Few fee
  dsimp
  omega
#print axioms uniform

set_option maxHeartbeats 1800000 in
theorem atStage (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (fits : Range r.val a l t)
    (long : n=r.val+1+2*a+2*(l+t)) (budget : c+(l+t)=m+2)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, n+r.val-1 ≤ f v) :
    ContainsSubdigraph D (Relay.target r l t) := by
  rcases fits with ⟨pop,fit⟩|⟨arm,cond⟩|⟨arm,cond⟩|⟨span,fit,extra,large⟩
  · have high : ∃ v, (c+a+2*(l+t))+r.val-1 ≤ f v := by
      rwa [show c+a+2*(l+t)=n by omega]
    obtain ⟨p,w,B,pi,sep,path,edge,mem,_,big,_,sz⟩ :=
      Jump.base A ori r r pos le_rfl len fit budget.le f ok high
    have incl : univ.image p ⊆ B := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem _
    exact ready D A ori sub r p w pi sep path edge
      (le_trans (show t ≤ (inc A univ w \ B).card by omega)
        (card_le_card (sdiff_subset_sdiff Subset.rfl incl)))
      (big.trans (card_le_card (sdiff_subset_sdiff Subset.rfl incl)))
  · exact solve D A ori sub r pos len arm cond long budget f ok reach
  · exact few D A ori sub r pos len arm cond long budget f ok reach
  exact many D A ori sub r pos len span fit extra large long budget f ok reach
#print axioms atStage

end BurrP1.Twin.Spine.Drift
