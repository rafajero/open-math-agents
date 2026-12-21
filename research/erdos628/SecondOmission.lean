import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- Rafael Jerônimo de Lima e Silva with Codex. An auxiliary incidence bound for Erdős 628. -/
namespace SecondOmission

theorem boundTen (a b c d ab ac ad bc bd cd abc abd acd bcd abcd : Nat)
    (hab : 3 ≤ a + b + ab)
    (hac : 3 ≤ a + c + ac)
    (had : 3 ≤ a + d + ad)
    (hbc : 3 ≤ b + c + bc)
    (hbd : 3 ≤ b + d + bd)
    (hcd : 3 ≤ c + d + cd)
    (wab : a = 0 ∨ 1 ≤ ac + ad + acd)
    (wac : a = 0 ∨ 1 ≤ ab + ad + abd)
    (wad : a = 0 ∨ 1 ≤ ab + ac + abc)
    (wba : b = 0 ∨ 1 ≤ bc + bd + bcd)
    (wbc : b = 0 ∨ 1 ≤ ab + bd + abd)
    (wbd : b = 0 ∨ 1 ≤ ab + bc + abc)
    (wca : c = 0 ∨ 1 ≤ bc + cd + bcd)
    (wcb : c = 0 ∨ 1 ≤ ac + cd + acd)
    (wcd : c = 0 ∨ 1 ≤ ac + bc + abc)
    (wda : d = 0 ∨ 1 ≤ bd + cd + bcd)
    (wdb : d = 0 ∨ 1 ≤ ad + cd + acd)
    (wdc : d = 0 ∨ 1 ≤ ad + bd + abd)
    : 10 ≤ a + b + c + d + ab + ac + ad + bc + bd + cd + abc + abd + acd + bcd + abcd := by
  grind (splits := 30)


open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
abbrev Tag := Bool × Bool × Bool × Bool

theorem tripleWeight {U : Finset V} (f : V → Tag) (A : Finset V)
    (a b c : Tag) (h : ∀ v ∈ A, v ∈ U ∧ (f v = a ∨ f v = b ∨ f v = c)) :
    A.card ≤ (U.filter fun v => f v = a).card + (U.filter fun v => f v = b).card +
      (U.filter fun v => f v = c).card := by
  let T := fun t => U.filter fun v => f v = t
  have sub : A ⊆ T a ∪ T b ∪ T c := by
    intro v m
    obtain ⟨u,r⟩ := h v m
    simp only [mem_union,T,mem_filter,u,true_and]
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

set_option maxHeartbeats 2400000 in
theorem tenCover (U Q : Finset V) (q : Q.card = 4)
    (miss : ∀ v ∈ U, ∃ x ∈ Q, ¬ G.Adj v x)
    (cov : ∀ P ⊆ Q, P.card = 2 → 3 ≤ (U.filter fun v => ∀ x ∈ P, G.Adj v x).card)
    (extra : ∀ i ∈ Q, ∀ v ∈ U, (∀ a ∈ Q, a ≠ i → G.Adj v a) →
      ∀ j ∈ Q, j ≠ i → ∃ w ∈ U, ¬ G.Adj w i ∧ G.Adj w j ∧ ∃ z ∈ Q, z ≠ i ∧ ¬ G.Adj w z) :
    10 ≤ U.card := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp q
  let f := fun v => (decide (G.Adj v a),decide (G.Adj v b),decide (G.Adj v c),decide (G.Adj v d))
  let r := fun t => (U.filter fun v => f v = t).card
  have total : U.card = ∑ t : Tag, r t :=
    card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
  simp only [Tag,Fintype.sum_prod_type,Fintype.sum_bool] at total
  have hab : 3 ≤ r (false,true,true,true) + r (true,false,true,true) + r (false,false,true,true) := by
    refine (cov {c,d} (by simp [insert_subset_iff]) (by simp [cd])).trans (tripleWeight f _ _ _ _ ?_)
    intro v m
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,?_⟩
    have l := miss v u
    simp at e l
    simp [f]
    clear * - e l
    grind only
  have hac : 3 ≤ r (false,true,true,true) + r (true,true,false,true) + r (false,true,false,true) := by
    refine (cov {b,d} (by simp [insert_subset_iff]) (by simp [bd])).trans (tripleWeight f _ _ _ _ ?_)
    intro v m
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,?_⟩
    have l := miss v u
    simp at e l
    simp [f]
    clear * - e l
    grind only
  have had : 3 ≤ r (false,true,true,true) + r (true,true,true,false) + r (false,true,true,false) := by
    refine (cov {b,c} (by simp [insert_subset_iff]) (by simp [bc])).trans (tripleWeight f _ _ _ _ ?_)
    intro v m
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,?_⟩
    have l := miss v u
    simp at e l
    simp [f]
    clear * - e l
    grind only
  have hbc : 3 ≤ r (true,false,true,true) + r (true,true,false,true) + r (true,false,false,true) := by
    refine (cov {a,d} (by simp [insert_subset_iff]) (by simp [ad])).trans (tripleWeight f _ _ _ _ ?_)
    intro v m
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,?_⟩
    have l := miss v u
    simp at e l
    simp [f]
    clear * - e l
    grind only
  have hbd : 3 ≤ r (true,false,true,true) + r (true,true,true,false) + r (true,false,true,false) := by
    refine (cov {a,c} (by simp [insert_subset_iff]) (by simp [ac])).trans (tripleWeight f _ _ _ _ ?_)
    intro v m
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,?_⟩
    have l := miss v u
    simp at e l
    simp [f]
    clear * - e l
    grind only
  have hcd : 3 ≤ r (true,true,false,true) + r (true,true,true,false) + r (true,true,false,false) := by
    refine (cov {a,b} (by simp [insert_subset_iff]) (by simp [ab])).trans (tripleWeight f _ _ _ _ ?_)
    intro v m
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,?_⟩
    have l := miss v u
    simp at e l
    simp [f]
    clear * - e l
    grind only
  have wab : r (false,true,true,true) = 0 ∨ 1 ≤ r (false,true,false,true) + r (false,true,true,false) + r (false,true,false,false) := by
    by_cases h : r (false,true,true,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra a (by simp) v u (by simp; grind only) b (by simp) (by grind only)
    have e : f w = (false,true,false,true) ∨ f w = (false,true,true,false) ∨ f w = (false,true,false,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wac : r (false,true,true,true) = 0 ∨ 1 ≤ r (false,false,true,true) + r (false,true,true,false) + r (false,false,true,false) := by
    by_cases h : r (false,true,true,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra a (by simp) v u (by simp; grind only) c (by simp) (by grind only)
    have e : f w = (false,false,true,true) ∨ f w = (false,true,true,false) ∨ f w = (false,false,true,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wad : r (false,true,true,true) = 0 ∨ 1 ≤ r (false,false,true,true) + r (false,true,false,true) + r (false,false,false,true) := by
    by_cases h : r (false,true,true,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra a (by simp) v u (by simp; grind only) d (by simp) (by grind only)
    have e : f w = (false,false,true,true) ∨ f w = (false,true,false,true) ∨ f w = (false,false,false,true) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wba : r (true,false,true,true) = 0 ∨ 1 ≤ r (true,false,false,true) + r (true,false,true,false) + r (true,false,false,false) := by
    by_cases h : r (true,false,true,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra b (by simp) v u (by simp; grind only) a (by simp) (by grind only)
    have e : f w = (true,false,false,true) ∨ f w = (true,false,true,false) ∨ f w = (true,false,false,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wbc : r (true,false,true,true) = 0 ∨ 1 ≤ r (false,false,true,true) + r (true,false,true,false) + r (false,false,true,false) := by
    by_cases h : r (true,false,true,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra b (by simp) v u (by simp; grind only) c (by simp) (by grind only)
    have e : f w = (false,false,true,true) ∨ f w = (true,false,true,false) ∨ f w = (false,false,true,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wbd : r (true,false,true,true) = 0 ∨ 1 ≤ r (false,false,true,true) + r (true,false,false,true) + r (false,false,false,true) := by
    by_cases h : r (true,false,true,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra b (by simp) v u (by simp; grind only) d (by simp) (by grind only)
    have e : f w = (false,false,true,true) ∨ f w = (true,false,false,true) ∨ f w = (false,false,false,true) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wca : r (true,true,false,true) = 0 ∨ 1 ≤ r (true,false,false,true) + r (true,true,false,false) + r (true,false,false,false) := by
    by_cases h : r (true,true,false,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra c (by simp) v u (by simp; grind only) a (by simp) (by grind only)
    have e : f w = (true,false,false,true) ∨ f w = (true,true,false,false) ∨ f w = (true,false,false,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wcb : r (true,true,false,true) = 0 ∨ 1 ≤ r (false,true,false,true) + r (true,true,false,false) + r (false,true,false,false) := by
    by_cases h : r (true,true,false,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra c (by simp) v u (by simp; grind only) b (by simp) (by grind only)
    have e : f w = (false,true,false,true) ∨ f w = (true,true,false,false) ∨ f w = (false,true,false,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wcd : r (true,true,false,true) = 0 ∨ 1 ≤ r (false,true,false,true) + r (true,false,false,true) + r (false,false,false,true) := by
    by_cases h : r (true,true,false,true) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra c (by simp) v u (by simp; grind only) d (by simp) (by grind only)
    have e : f w = (false,true,false,true) ∨ f w = (true,false,false,true) ∨ f w = (false,false,false,true) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wda : r (true,true,true,false) = 0 ∨ 1 ≤ r (true,false,true,false) + r (true,true,false,false) + r (true,false,false,false) := by
    by_cases h : r (true,true,true,false) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra d (by simp) v u (by simp; grind only) a (by simp) (by grind only)
    have e : f w = (true,false,true,false) ∨ f w = (true,true,false,false) ∨ f w = (true,false,false,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wdb : r (true,true,true,false) = 0 ∨ 1 ≤ r (false,true,true,false) + r (true,true,false,false) + r (false,true,false,false) := by
    by_cases h : r (true,true,true,false) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra d (by simp) v u (by simp; grind only) b (by simp) (by grind only)
    have e : f w = (false,true,true,false) ∨ f w = (true,true,false,false) ∨ f w = (false,true,false,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have wdc : r (true,true,true,false) = 0 ∨ 1 ≤ r (false,true,true,false) + r (true,false,true,false) + r (false,false,true,false) := by
    by_cases h : r (true,true,true,false) = 0
    · exact Or.inl h
    right
    obtain ⟨v,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨u,g⟩ := mem_filter.mp m
    simp [f] at g
    obtain ⟨w,l,o,p,z,q,jj,zz⟩ := extra d (by simp) v u (by simp; grind only) c (by simp) (by grind only)
    have e : f w = (false,true,true,false) ∨ f w = (true,false,true,false) ∨ f w = (false,false,true,false) := by
      simp at q
      simp [f]
      clear * - q jj zz o p
      grind only
    exact le_trans (by simp : 1 ≤ (#({w} : Finset V))) (tripleWeight f _ _ _ _
      (by simpa using And.intro l e))
  have n := boundTen (r (false,true,true,true)) (r (true,false,true,true)) (r (true,true,false,true)) (r (true,true,true,false)) (r (false,false,true,true)) (r (false,true,false,true)) (r (false,true,true,false)) (r (true,false,false,true)) (r (true,false,true,false)) (r (true,true,false,false)) (r (false,false,false,true)) (r (false,false,true,false)) (r (false,true,false,false)) (r (true,false,false,false)) (r (false,false,false,false)) hab hac had hbc hbd hcd wab wac wad wba wbc wbd wca wcb wcd wda wdb wdc
  omega
end SecondOmission
