import BRFree
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000
/-- The obstruction forces the exact level to receive lower-degree inputs.
Every nonempty subset of the level has a vertex of small internal indegree. -/
def Residual (c b : ℕ) (U : Finset V) : Prop :=
  let D := b+c-1
  let X := level A D U
  Gap A D U ∧ 2*D ≤ U.card+1 ∧ U.card ≤ 2*X.card ∧ D ≤ X.card ∧
    (∀ S ⊆ X, S.Nonempty → ∃ x ∈ S, (inc A S x).card < max (c+1) (b+2)) ∧
    ∃ x ∈ X,min (b-2) (c-3) ≤ (inc A (U \ X) x).card

include ori in
theorem residual (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 2≤c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (fail : ¬ Placed A a w) (U : Finset V) (gap : Gap A (b+c-1) U) :
    Residual A c b U := by
  let D := b+c-1
  let X := level A D U
  obtain ⟨size,large⟩ := pressureBound A ori U gap
  have small : ∀ S ⊆ X, S.Nonempty → ∃ x ∈ S, (inc A S x).card < max (c+1) (b+2) := by
    intro S sub ne
    by_contra! den
    apply fail
    refine freePair A S ne hc den (fun x hx => (mem_filter.mp (sub hx)).2) ?_ a w ai onto ori
    intro x hx
    obtain ⟨xu,eq⟩ := mem_filter.mp (sub hx)
    have := (gap.2 x xu).2.2
    unfold D at eq
    omega
  refine ⟨gap,size,half A _ gap,large,small,?_⟩
  have ne : X.Nonempty := card_pos.mp ((show 0<b+c-1 by omega).trans_le large)
  obtain ⟨x,hx,low⟩ := small X Subset.rfl ne
  refine ⟨x,hx,?_⟩
  have sub : inc A U x ⊆ inc A X x ∪ inc A (U \ X) x := by
    intro y hy
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    by_cases yx : y∈X
    · exact mem_union_left _ (mem_filter.mpr ⟨yx,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,yx⟩,e⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  obtain ⟨u,v,_⟩ := gap.2 x (mem_filter.mp hx).1
  change min (b-2) (c-3) ≤ (inc A (U \ X) x).card
  rcases le_total (c+1) (b+2) with h|h
  · rw [max_eq_right h] at low; apply (min_le_right _ _).trans;omega
  rw [max_eq_left h] at low; apply (min_le_left _ _).trans;omega

include ori in
theorem seven (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7+s)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w ∨ ∃ U, Residual A c b U := by
  by_cases ok : Placed A a w
  · exact .inl ok
  rcases splitRoute A ori a w hc ai onto pos le_rfl chi with done|⟨U,gap,_⟩
  · exact .inl done
  have big : 2≤c := by simpa using Fintype.card_le_of_injective a ai
  exact .inr ⟨U,residual A ori a w big ai onto ok U gap⟩

def lower (D : ℕ) :=
  univ.filter fun x => (out A univ x).card < D ∧ 2*D+5 ≤
    (inc A univ x).card + (out A univ x).card

def Test (c b : ℕ) : Prop :=
  let D := b+c-1
  scarce A D ∨ (∀ x, (out A univ x).card = D → D+5 ≤ (inc A univ x).card →
    (inc A (lower A D) x).card < min (b-2) (c-3))

include ori in
theorem clears (h : Test A c b) (U : Finset V) : ¬Residual A c b U := by
  rintro ⟨gap,_,_,_,_,x,hx,defect⟩
  rcases h with h|h
  · exact gapFree A ori h U gap
  obtain ⟨xu,eq⟩ := mem_filter.mp hx
  have big := (gap.2 x xu).2.2
  apply (h x eq (by omega)).not_ge
  refine defect.trans (card_le_card ?_)
  intro y hy
  obtain ⟨mem,e⟩ := mem_filter.mp hy
  obtain ⟨ym,no⟩ := mem_sdiff.mp mem
  obtain ⟨up,_,total⟩ := gap.2 _ ym
  have diff : (out A univ y).card ≠ b+c-1 := fun f => no (mem_filter.mpr ⟨ym,f⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,total⟩,e⟩

#print axioms residual
#print axioms seven
#print axioms clears
end BurrP1.Twin.Spine.Multi.Seven
