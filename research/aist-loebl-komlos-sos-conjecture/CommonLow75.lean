import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Permutation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic
/-!
# Concentration of common low neighbours, LKS-75
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Finite double counting. The theorem tollRare75 assumes an explicit cut
inequality. rarePair75 extracts a pair with at least three common lows.
This module does not prove a tree embedding or the conjecture.
Degree convention and basic degree identities from the LKS_H2 project.
-/
namespace LKS_H2
open SimpleGraph
def degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborFinset v ∩ X).card
lemma degIn_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v = (X.filter fun w => G.Adj v w).card := by
  unfold degIn
  congr 1
  ext w
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
lemma degIn_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G X v ≤ degIn G Y v :=
  Finset.card_le_card (Finset.inter_subset_inter_left hXY)
lemma degIn_union_of_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (v : Fin n) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  unfold degIn
  rw [Finset.inter_union_distrib_left]
  refine Finset.card_union_of_disjoint ?_
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY
lemma degIn_sdiff_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G (Y \ X) v + degIn G X v = degIn G Y v := by
  rw [← degIn_union_of_disjoint G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hXY]
end LKS_H2
open SimpleGraph Finset LKS_H2
namespace LKS.Spider
variable {n : ℕ}
def zone62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (i : Fin n) := G.neighborFinset i ∩ H
end LKS.Spider
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {Q H S X Y B C W Z A : Finset (Fin n)} {x y z u v w : Fin n}
open scoped Classical

theorem zone69 : z ∈ zone62 G A y ↔ G.Adj y z ∧ z ∈ A := by simp [zone62]
variable {a : ℕ}
def thin57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (r : ℕ) :=
  Hᶜ.filter fun y => degIn G H y ≤ r
def risk70 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (a : ℕ) :=
 H.filter fun x => degIn G H x + 2 ≤ a ∧ 2*a ≤ degIn G H x + degIn G (thin57 G H (a-1)) x + (a-2-(degIn G H x-4))
def credit75 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n) :=
  ∑ y ∈ zone62 G Hᶜ x, (4-degIn G H y)
def bill75 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n)
    (W : Finset (Fin n)) := ∑ v ∈ W, degIn G (zone62 G Hᶜ x) v

theorem paid75 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : X ⊆ H) :
    ∑ x ∈ X, credit75 G H x ≤ ∑ y ∈ Hᶜ, (4-degIn G (H \ X) y) := by
  have e (x) : zone62 G Hᶜ x = Hᶜ.filter fun y => G.Adj y x := by
    ext y
    rw [zone69,mem_filter,and_comm,G.adj_comm]
  unfold credit75
  simp_rw [e,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have b : (∑ x ∈ X, if G.Adj y x then 4-degIn G H y else 0) =
      degIn G X y * (4-degIn G H y) := by
    rw [degIn_eq_filter G X,←sum_filter,sum_const,smul_eq_mul]
  rw [b]
  have l := degIn_sdiff_add G s y
  by_cases h : 4 ≤ degIn G H y
  · simp [Nat.sub_eq_zero_of_le h]
  have : degIn G H y = 0 ∨ degIn G H y = 1 ∨ degIn G H y = 2 ∨ degIn G H y = 3 := by omega
  rcases this with a|a|a|a <;> rw [a] <;> norm_num <;> omega

noncomputable def pressure75 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (a : ℕ) :=
  (risk70 G H a).filter fun x =>
    ∃ W ⊆ H, x ∉ W ∧ W.card+2 ≤ a ∧ 3*a ≤ 2+credit75 G H x+bill75 G H x W
noncomputable def rare75 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (a : ℕ) :=
  (pressure75 G H a).filter fun x => credit75 G H x < a+2
theorem counts75 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (a : ℕ) :
    let X := pressure75 G H a
    let E := rare75 G H a
    let R := H \ X
    X ⊆ H ∧
    (a+2)*X.card ≤ (∑ y ∈ Hᶜ, (4-degIn G R y)) + (a+2)*E.card ∧
    4*X.card + (∑ i ∈ X, degIn G R i) ≤ (a+2)*X.card := by
  intro X E R
  have mem {x} (w : x ∈ X) := (mem_filter.mp (mem_filter.mp w).1)
  have sub : X ⊆ H := fun _ w => (mem w).1
  refine ⟨sub,?_,?_⟩
  · have s : E ⊆ X := filter_subset _ _
    have c := card_sdiff_add_card_eq_card s
    rw [←c,Nat.mul_add]
    refine Nat.add_le_add ?_ le_rfl
    have h : (a+2)*(X \ E).card ≤ ∑ x ∈ X \ E, credit75 G H x := by
      rw [show (a+2)*(X \ E).card=∑ _ ∈ X \ E,(a+2) by simp [mul_comm]]
      apply sum_le_sum
      intro x xm
      obtain ⟨u,v⟩ := mem_sdiff.mp xm
      exact le_of_not_gt fun t => v (mem_filter.mpr ⟨u,t⟩)
    exact h.trans ((sum_le_sum_of_subset sdiff_subset).trans (paid75 G sub))
  · rw [show 4*X.card=∑ _ ∈ X,4 by simp [mul_comm],←sum_add_distrib,
       show (a+2)*X.card=∑ _ ∈ X,(a+2) by simp [mul_comm]]
    apply sum_le_sum
    intro x xm
    have := (mem xm).2.1
    have := degIn_mono G (show R ⊆ H from sdiff_subset) x
    omega

theorem mass75 (h l d a x r e t : ℕ) (aa : 8 ≤ a) (med : l+d=h) (sum : r+x=h)
    (lower : (a+2)*x ≤ t+(a+2)*e) (capacity : t ≤ 4*l)
    (cut : 4*d+(a-7)*(r-r/2)+t ≤ (a+2)*x) :
    (a-2)*(a-7)*h+12*(a-1)*d ≤ (a+2)*(3*a-3)*e := by
  have q := Nat.mul_le_mul_left (a-7) (show r ≤ 2*(r-r/2) by omega)
  rw [Nat.mul_left_comm (a-7) 2] at q
  have c : 8*d+(a-7)*r ≤ 2*((a+2)*e) := by omega
  have l1 := Nat.mul_le_mul_left (a+2) c
  have l2 := Nat.mul_le_mul_left (a-7) (show (a+2)*x+4*d ≤ 4*h+(a+2)*e by omega)
  have e1 : a-7+7=a := by omega
  have e2 : a-2+2=a := by omega
  have e3 : a-1+1=a := by omega
  have e4 : 3*a-3+3=3*a := by omega
  generalize a-7=b, a-2=f, a-1=g, 3*a-3=i at *
  rw [←sum] at l2 ⊢
  zify at *
  nlinarith only [l1,l2,congrArg (fun z : ℤ => z*((r:ℤ)+x)*b) e2,
    congrArg (fun z : ℤ => z*d*12) e3,congrArg (fun z : ℤ => z*e*(a+2)) e4,
    congrArg (fun z : ℤ => z*(4*d-e*(a+2))) e1]

theorem tollRare75 (aa : 8 ≤ a) (med : n ≤ 2*H.card)
    (cut : let X := pressure75 G H a
           let R := H \ X
           4*(2*H.card-n)+(a-7)*(R.card-R.card/2)+(∑ y ∈ Hᶜ, (4-degIn G R y)) ≤
             4*X.card + ∑ i ∈ X, degIn G R i) :
    (a-2)*(a-7)*H.card+12*(a-1)*(2*H.card-n) ≤ (a+2)*(3*a-3)*(rare75 G H a).card := by
  obtain ⟨sub,b,c⟩ := counts75 G H a
  have hc : Hᶜ.card + H.card = n := by simp
  apply mass75 _ Hᶜ.card _ _ _ _ _ _ aa (by omega)
    (card_sdiff_add_card_eq_card sub) b _ (cut.trans c)
  rw [show 4*Hᶜ.card=∑ _ ∈ Hᶜ,4 by simp [mul_comm]]
  exact sum_le_sum fun _ _ => Nat.sub_le _ _

theorem rarePair75 {x : Fin n} (w : x ∈ rare75 G H a) :
    x ∈ H ∧ ∃ y ∈ H, y ≠ x ∧ 3 ≤ (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card := by
  obtain ⟨p,c⟩ := mem_filter.mp w
  obtain ⟨r,W,s,m,l,b⟩ := mem_filter.mp p
  refine ⟨(mem_filter.mp r).1,?_⟩
  by_contra! e
  have t : bill75 G H x W ≤ 2*W.card := by
    rw [show 2*W.card=∑ _ ∈ W,2 by simp [mul_comm]]
    apply sum_le_sum
    intro y ym
    have u := e y (s ym) (fun i => m (i ▸ ym))
    have f : zone62 G (zone62 G Hᶜ x) y ⊆ zone62 G Hᶜ x ∩ zone62 G Hᶜ y := by
      intro v vm
      obtain ⟨a,h⟩ := zone69.mp vm
      exact mem_inter.mpr ⟨h,zone69.mpr ⟨a,(zone69.mp h).2⟩⟩
    exact (card_le_card f).trans (by omega)
  omega

end LKS.Spider
