import Terminal
open Finset
namespace SumnerLowDegree.Pendant
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- Either one candidate pays for both rooted forests, or a whole
set of candidates has enough predecessors (respectively successors)
for the components off a directed arborescence. -/
theorem choice (T : Tour R) (F W : Finset V) (sub : W ⊆ F)
    (i o u v pi po : ℕ) 
    (space : pi+po ≤ W.card+1)
    (left : o=0 ∨ o+u ≤ F.card) (right : i=0 ∨ i+v ≤ F.card) :
    (∃ x ∈ W, i ≤ (inc R F x).card ∧ o ≤ (out R F x).card) ∨
    (∃ S ⊆ W, S.card=po ∧ ∀ x ∈ S, u ≤ (inc R F x).card) ∨
    (∃ S ⊆ W, S.card=pi ∧ ∀ x ∈ S, v ≤ (out R F x).card) := by
  let X := W.filter fun x => (out R F x).card < o
  let Y := W.filter fun x => (inc R F x).card < i
  by_cases a : po ≤ X.card
  · obtain ⟨S,h,c⟩ := exists_subset_card_eq a
    refine Or.inr (Or.inl ⟨S,h.trans (filter_subset _ _),c,?_⟩)
    intro x hx
    obtain ⟨m,k⟩ := mem_filter.mp (h hx)
    have := Degrees.split R T (sub m)
    omega
  by_cases b : pi ≤ Y.card
  · obtain ⟨S,h,c⟩ := exists_subset_card_eq b
    refine Or.inr (Or.inr ⟨S,h.trans (filter_subset _ _),c,?_⟩)
    intro x hx
    obtain ⟨m,k⟩ := mem_filter.mp (h hx)
    have := Degrees.split R T (sub m)
    omega
  left
  by_contra! bad
  have cov : W ⊆ X ∪ Y := by
    intro x hx
    by_cases r : i ≤ (inc R F x).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,bad x hx r⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,lt_of_not_ge r⟩)
  have := (card_le_card cov).trans (card_union_le _ _)
  omega

/-- Pure cardinal version. A unit arborescence has one tip. -/
theorem turn_budget (a b m plus minus kp km turns : ℕ)
    (cut : plus+minus+turns=b+1) (w : a+1=b)
    (hp : 1 ≤ plus) (hm : 1 ≤ minus)
    (tips : kp+km ≤ turns+1)
    (small : 2*b ≤ m+6) (order : 3 ≤ b) :
    (plus+kp-1)+(minus+km-1) ≤ a+1 ∧ 2*(2*b-4) ≤ m+2*b-2 := by omega

/-- At most b-j vertices (including the anchor) are used when
a component of size j remains. The anchor is never its own neighbor. -/
theorem attachment_room (F U : Finset V) (x : V) (b j e : ℕ)
    (used : U.card+j ≤ b) (anchor : x ∈ U)
    (supply : b+e ≤ (inc R F x).card+1) (loop : ¬ R x x) :
    j+e ≤ (inc R F x \ U).card := by
  have h : inc R F x ∩ U ⊆ U.erase x := by
    intro y hy
    obtain ⟨m,n⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun eq => loop (eq ▸ (mem_filter.mp m).2),n⟩
  have k := card_le_card h
  rw [card_erase_of_mem anchor] at k
  have pos := card_pos.mpr (show U.Nonempty from ⟨x,anchor⟩)
  have d := card_sdiff_add_card_inter (inc R F x) U
  omega

/-- The two exterior budgets never exceed 2b-4 for b≥3 when
there are at most b-1 vertices on each side. -/
theorem uniform (b j : ℕ) (hb : 3 ≤ b) (hj : j < b) :
    j+(j-2) ≤ 2*b-4 ∧ b-1+(j-2) ≤ 2*b-4 := by omega

#print axioms choice
#print axioms turn_budget
#print axioms attachment_room
#print axioms uniform
end SumnerLowDegree.Pendant
