import Sumner_Cut107
import Sumner_Count106
import Sumner_Heart105

namespace SumnerLocal.Round110
open Finset SumnerLocal.Round103 SumnerLocal.Round107
open SumnerLocal.Round106 (incoming sinks incidence)

theorem pure_count {V : Type*} [Fintype V] [DecidableEq V] (r : V → Finset V)
    (K : Finset V) (budget : (∑ x, (r x).card) + 1 = Fintype.card V) :
    (∑ s ∈ K, incoming r s) + 1 ≤ (sinks r).card +
      (univ.filter (fun x => (r x).Nonempty ∧ r x ⊆ K)).card := by
  classical
  have point (x : V) : ((r x) ∩ K).card + (if r x ≠ ∅ then 1 else 0) ≤
      (r x).card + (if (r x).Nonempty ∧ r x ⊆ K then 1 else 0) := by
    by_cases he : r x = ∅
    · simp [he]
    by_cases sub : r x ⊆ K
    · simp [inter_eq_left.mpr sub, he, sub, nonempty_iff_ne_empty.mpr he]
    · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_left (r x) K,fun e => sub (inter_eq_left.mp e)⟩)
      simp [he,sub]; omega
  have total := sum_le_sum (s:=univ) (fun x _ => point x)
  simp only [sum_add_distrib,sum_boole,incidence] at total
  have eq : univ.filter (fun x => r x ≠ ∅) = (sinks r)ᶜ := by ext x; simp [sinks]
  rw [eq,card_compl] at total
  change (∑ s ∈ K, incoming r s) + (Fintype.card V - (sinks r).card) ≤
    (∑ x, (r x).card) + (univ.filter (fun x => (r x).Nonempty ∧ r x ⊆ K)).card at total
  have := card_le_univ (sinks r)
  omega

/-- One unit-indegree sink occupies an exceptional host site. All crossing
edges enter other sites, so the forest induction can use the zero-cost pool. -/
theorem protected_eight {W U : Type*} [Fintype W] [DecidableEq W] [DecidableEq U]
    (D : W → W → Prop) (G : U → U → Prop) (B : Finset W) (P Q : Finset U)
    (w : W) (e : U) (n t : Nat) (order : Fintype.card W = n) (large : 10 ≤ n)
    (size : B.card = 8) (sites : Q.card + 7 + t = 2*n-2) (few : t ≤ 9)
    (sep : Disjoint (insert e P) Q) (cross : ∀ q ∈ Q, ∀ p ∈ P, G q p)
    (closed : ∀ x ∈ B, ∀ y, D x y → y ∈ B)
    (protectedLeaf : ∀ x, x ∉ B → ¬ D x w)
    (a : B → ↥(insert e P)) (inj : Function.Injective a)
    (inside : ∀ x y, D x.val y.val → G (a x).val (a y).val)
    (other : ∀ y : B, y.val ≠ w → (a y).val ∈ P)
    (ih : ∀ S : Finset W, 2 ≤ S.card → S.card < n →
      2*S.card-2 ≤ Q.card → Fits D G S Q) :
    ∃ f : W → U, Function.Injective f ∧ ∀ x y, D x y → G (f x) (f y) := by
  have hc : Bᶜ.card = n-8 := by rw [card_compl,order,size]
  obtain ⟨b,ib,out⟩ := ih Bᶜ (by omega) (by omega) (by omega)
  apply glue_actual D G B (insert e P) Q sep closed a b inj ib inside out
  intro x y h
  apply cross _ (b x).2 _ (other y ?_)
  intro eq
  exact protectedLeaf _ (mem_compl.mp x.2) (eq ▸ h)

/-- An edge inside the block prevents a single exterior tree vertex
from sending arcs to both endpoints. This leaves at least one free shift. -/
theorem seven_boundary {W : Type*} [DecidableEq W] (D : W → W → Prop)
    [DecidableRel D] (B : Finset W) (size : B.card = 7) (z u v : W)
    (hu : u ∈ B) (hv : v ∈ B) (edge : D u v)
    (triangle : D z u → D z v → ¬ D u v) :
    (B.filter (D z)).card ≤ 6 := by
  have lt : (B.filter (D z)).card < B.card := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _, fun eq => ?_⟩
    have take (x) (hx : x ∈ B) : D z x := (mem_filter.mp (eq.symm ▸ hx : x ∈ B.filter (D z))).2
    exact triangle (take u hu) (take v hv) edge
  omega

theorem leaf_heart {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (u : Fin 4 → V) (A : Finset V) (c : Fin 4)
    (inj : Function.Injective u)
    (ordered : ∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧
      (D (u j) (u i) ∨ D (u i) (u j))) (sep : ∀ i, u i ∉ A)
    (leaves : ∀ x ∈ A, (∀ z, D z x ↔ z=u c) ∧ (∀ z, ¬ D x z))
    (unitDeg : ∀ y, (∀ i, y ≠ u i) → y ∉ A → (univ.filter (D y)).card = 1) :
    SumnerLocal.Round105.FourHeart D := by
  refine ⟨u,inj,ordered,A,sep,?_,unitDeg,?_⟩
  · intro x hx
    have eq : (univ.filter fun z => D z x) = {u c} := by ext z; simp [(leaves x hx).1]
    rw [eq,card_singleton]
  · intro x hx y hy _
    exact ⟨(leaves x hx).2 _, fun h => hy c (((leaves x hx).1 y).mp h)⟩

theorem palette : pal 0 1 ∧ pal 0 2 ∧ pal 0 4 ∧ pal 5 6 ∧ pal 3 0 := by decide

/-- Recursive ordering: vertex 1 points to 0, vertex 2 to i, vertex 3 to j. -/
def rootsOK (i : Fin 2) (j : Fin 3) (col : List (Fin 7)) : Bool :=
  col.length == 4 && col.Nodup && decide (pal col[1]! col[0]!) &&
    decide (pal col[2]! col[i.val]!) && decide (pal col[3]! col[j.val]!)
theorem inward_four : ∀ i : Fin 2, ∀ j : Fin 3,
    rootsOK i j [0, 3, 5, 6] = true ∨
    rootsOK i j [0, 3, 5, 1] = true ∨
    rootsOK i j [0, 3, 1, 5] = true ∨
    rootsOK i j [0, 3, 1, 2] = true ∨
    rootsOK i j [0, 3, 1, 4] = true := by decide
set_option linter.hashCommand false
#print axioms pure_count
#print axioms protected_eight
#print axioms seven_boundary
#print axioms leaf_heart
#print axioms palette
#print axioms inward_four
end SumnerLocal.Round110
