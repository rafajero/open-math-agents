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
# Shared low-neighbour charges and maximal cuts, LKS-76
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Degree identities from the LKS_H2 project. For any finite host with
at least half its vertices in H, choose76 provides a proper maximal
set with bounded cut cost containing every universally funded vertex.
transfer76 and move76 describe strict variation for blocks and singletons.
localPay76 is the numerical part of the application to at most three arms.
This independent module does not prove the tree embedding conjecture.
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
lemma sum_degIn_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) :
    ∑ x ∈ X, degIn G Y x = ∑ y ∈ Y, degIn G X y := by
  let E₁ := (X ×ˢ Y).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let E₂ := (Y ×ˢ X).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  have h1 : ∑ x ∈ X, degIn G Y x = E₁.card := by
    calc
      ∑ x ∈ X, degIn G Y x = ∑ x ∈ X, (Y.filter fun y => G.Adj x y).card :=
        Finset.sum_congr rfl fun x _ => degIn_eq_filter G Y x
      _ = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      _ = E₁.card := by
        dsimp only [E₁]
        rw [Finset.card_filter, Finset.sum_product]
  have h2 : ∑ y ∈ Y, degIn G X y = E₂.card := by
    calc
      ∑ y ∈ Y, degIn G X y = ∑ y ∈ Y, (X.filter fun x => G.Adj y x).card :=
        Finset.sum_congr rfl fun y _ => degIn_eq_filter G X y
      _ = ∑ y ∈ Y, ∑ x ∈ X, if G.Adj y x then 1 else 0 :=
        Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
      _ = E₂.card := by
        dsimp only [E₂]
        rw [Finset.card_filter, Finset.sum_product]
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpXY, hadj⟩
    rcases Finset.mem_product.mp hpXY with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩
  · intro a _ b _ hab
    exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpYX, hadj⟩
    rcases Finset.mem_product.mp hpYX with ⟨hp1, hp2⟩
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩, rfl⟩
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
end LKS.Spider
open Finset SimpleGraph LKS_H2
namespace LKS.Spider
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X Y S C A : Finset (Fin n)} {x y : Fin n}
open scoped Classical

def weight76 (h t : ℕ) :=
  max (3*(4-h)) (max (10-2*h) (3*(6-h-t)))

theorem cap76 (b t : ℕ) : t * weight76 (b+t) t ≤ 3*(4-b) := by
  by_cases z : t=0
  · simp [z]
  by_cases k : 5 ≤ b+t
  · have : weight76 (b+t) t = 0 := by unfold weight76;omega
    simp [this]
  have a : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  unfold weight76
  rcases a with h|h|h|h <;> subst t <;> omega

def score76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H X : Finset (Fin n)) (x : Fin n) :=
  ∑ y ∈ zone62 G Hᶜ x, weight76 (degIn G H y) (degIn G X y)

theorem total76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : X ⊆ H) :
    (∑ x ∈ X, score76 G H X x) ≤ 3 * ∑ y ∈ Hᶜ, (4-degIn G (H \ X) y) := by
  have e (x) : zone62 G Hᶜ x = Hᶜ.filter fun y => G.Adj y x := by
    ext y
    simp [zone62,G.adj_comm,and_comm]
  unfold score76
  simp_rw [e,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [←sum_filter,sum_const,smul_eq_mul,←degIn_eq_filter G X,←degIn_sdiff_add G s y]
  exact cap76 _ _

noncomputable def fund76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  H.filter fun x => ∀ X ⊆ H, x ∈ X →
    max 15 (3*(4+degIn G (H \ X) x)) ≤ score76 G H X x

theorem afford76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    let X := fund76 G H
    let D := ∑ y ∈ Hᶜ, (4-degIn G (H \ X) y)
    X ⊆ H ∧ 5*X.card ≤ D ∧ 4*X.card+(∑ i ∈ X, degIn G (H \ X) i) ≤ D := by
  intro X D
  have sub : X ⊆ H := filter_subset _ _
  have t := total76 G sub
  have f (x) (m : x ∈ X) := (mem_filter.mp m).2 X sub m
  have l : (∑ _x ∈ X, 15) ≤ 3*D :=
    le_trans (sum_le_sum fun i m => (le_max_left _ _).trans (f i m)) t
  have r : (∑ x ∈ X, 3*(4+degIn G (H \ X) x)) ≤ 3*D :=
    le_trans (sum_le_sum fun i m => (le_max_right _ _).trans (f i m)) t
  rw [sum_const,smul_eq_mul] at l
  rw [←Finset.mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at r
  exact ⟨sub,by omega,by omega⟩
end LKS.Spider
open Finset SimpleGraph LKS_H2
namespace LKS.Spider
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X Y S C A : Finset (Fin n)} {x y : Fin n}
open scoped Classical
def Sparse76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  ∀ x ∈ H, ∀ y ∈ H, y ≠ x → (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card ≤ 3

theorem sumBound76 (co : ∀ y ∈ S, y ≠ x → (zone62 G Hᶜ x ∩ zone62 G Hᶜ y).card ≤ 3) (m : x ∈ S) :
    (∑ y ∈ zone62 G Hᶜ x, degIn G S y) ≤ degIn G Hᶜ x + 3*(S.card-1) := by
  let N := zone62 G Hᶜ x
  rw [sum_degIn_comm,←add_sum_erase S _ m]
  apply Nat.add_le_add
  · exact card_le_card inter_subset_right
  rw [←card_erase_of_mem m,show 3*(S.erase x).card=∑ _ ∈ S.erase x,3 by simp [mul_comm]]
  refine sum_le_sum fun v vm => ?_
  obtain ⟨l,w⟩ := mem_erase.mp vm
  refine le_trans ?_ (co v w l)
  apply card_le_card
  change G.neighborFinset v ∩ (G.neighborFinset x ∩ Hᶜ) ⊆ _
  intro u h
  exact mem_inter.mpr ⟨(mem_inter.mp h).2,mem_inter.mpr ⟨(mem_inter.mp h).1,
    (mem_inter.mp (mem_inter.mp h).2).2⟩⟩

theorem localPay76 (q e l z b s t w : ℕ)
    (sp : q+1 ≤ s) (le : s ≤ 5+z) (bud : b+z ≤ 2) (degree : 16 ≤ l+q)
    (eq : q=6 → t+e=7) (ext : e ≤ q)
    (one : 12*l ≤ w+3*(l+3*(s-1))+18+9*b)
    (two : 10*l ≤ w+2*(l+3*(s-1))+20+8*b)
    (three : 18*l ≤ w+3*(l+3*(s-1))+3*(l+3*(t-1))+30+12*b) :
    max 15 (3*(4+e)) ≤ w := by
  by_cases q6 : q=6
  · have := eq q6
    omega
  omega
end LKS.Spider
open Finset SimpleGraph LKS_H2
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H X Y : Finset (Fin n)} {U : Finset (Fin (k+1))}
open scoped Classical
def cheap76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H X : Finset (Fin n)) :=
  4*X.card+(∑ x ∈ X, degIn G (H \ X) x) ≤ ∑ y ∈ Hᶜ, (4-degIn G (H \ X) y)

theorem choose76 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (med : n ≤ 2*H.card) :
    ∃ X ⊂ H, fund76 G H ⊆ X ∧ cheap76 G H X ∧
      ∀ Y ⊂ H, X ⊂ Y → ¬cheap76 G H Y := by
  let F := fund76 G H
  obtain ⟨sub,b,c⟩ := afford76 G H
  have d : (∑ y ∈ Hᶜ, (4-degIn G (H \ F) y)) ≤ 4*Hᶜ.card := by
    rw [show 4*Hᶜ.card=∑ _ ∈ Hᶜ,4 by simp [mul_comm]]
    exact sum_le_sum fun _ _ => Nat.sub_le _ _
  have ne : F ⊂ H := by
    have e : Hᶜ.card+H.card=n := by simp
    change 5*F.card ≤ _ at b
    have := b.trans d
    exact ⟨sub,fun h => by have := card_le_card h;omega⟩
  let B := H.powerset.filter fun Z => Z ⊂ H ∧ F ⊆ Z ∧ cheap76 G H Z
  have m : F ∈ B := mem_filter.mpr ⟨mem_powerset.mpr sub,ne,Subset.rfl,c⟩
  obtain ⟨X,xm,mx⟩ := exists_max_image B card ⟨_,m⟩
  obtain ⟨q,w,r⟩ := (mem_filter.mp xm).2
  refine ⟨X,q,w,r,fun Y yh xy ok => ?_⟩
  exact (card_lt_card xy).not_ge (mx Y (mem_filter.mpr ⟨mem_powerset.mpr yh.1,yh,w.trans xy.1,ok⟩))

end LKS.Spider
open Finset SimpleGraph LKS_H2
namespace LKS.Spider
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X A : Finset (Fin n)} {x : Fin n}
open scoped Classical

theorem transfer76 (ok : cheap76 G H X)
    (mx : ∀ Y ⊂ H, X ⊂ Y → ¬cheap76 G H Y)
    (ne : A.Nonempty) (sub : A ⊂ H \ X) (xh : X ⊆ H) :
    (∑ y ∈ Hᶜ, (4-degIn G ((H \ X) \ A) y)) + (∑ i ∈ A, degIn G X i) <
      (∑ y ∈ Hᶜ, (4-degIn G (H \ X) y)) + 4*A.card + ∑ i ∈ A, degIn G ((H \ X) \ A) i := by
  have dis : Disjoint X A := disjoint_left.mpr fun _ m a => (mem_sdiff.mp (sub.1 a)).2 m
  have yh : X ∪ A ⊂ H := by
    refine ⟨union_subset xh (sub.1.trans sdiff_subset),fun e => sub.2 ?_⟩
    intro i h
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    exact (mem_union.mp (e u)).resolve_left v
  have xy : X ⊂ X ∪ A := by
    obtain ⟨i,m⟩ := ne
    exact ⟨subset_union_left,fun h => (mem_sdiff.mp (sub.1 m)).2 (h (mem_union_right _ m))⟩
  have e : H \ (X ∪ A) = (H \ X) \ A := by ext; simp;tauto
  have b := mx _ yh xy
  unfold cheap76 at b ok
  rw [e,card_union_of_disjoint dis,sum_union dis] at b
  have t : (∑ i ∈ X, degIn G ((H \ X) \ A) i)+(∑ i ∈ A, degIn G X i) =
      ∑ i ∈ X, degIn G (H \ X) i := by
    rw [sum_degIn_comm G A X,←sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_sdiff_add G sub.1 i
  omega

theorem move76 (ok : cheap76 G H X) (mx : ∀ Y ⊂ H, X ⊂ Y → ¬cheap76 G H Y)
    (xh : X ⊆ H) (xm : x ∈ H \ X) (many : 2 ≤ (H \ X).card) :
    ((zone62 G Hᶜ x).filter fun y => degIn G (H \ X) y ≤ 4).card + degIn G X x <
      4+degIn G (H \ X) x := by
  have sub : ({x} : Finset (Fin n)) ⊂ H \ X :=
    ⟨singleton_subset_iff.mpr xm,fun h => by have := card_le_card h; rw [card_singleton] at this;omega⟩
  have t := transfer76 ok mx (singleton_nonempty _) sub xh
  rw [sum_singleton,sum_singleton,card_singleton] at t
  have dx : degIn G {x} x = 0 := by simp [degIn]
  have g := degIn_sdiff_add G sub.1 x
  have eq : ((zone62 G Hᶜ x).filter fun y => degIn G (H \ X) y ≤ 4) =
      Hᶜ.filter fun y => G.Adj y x ∧ degIn G (H \ X) y ≤ 4 := by
    ext; simp [zone69,G.adj_comm];tauto
  rw [eq]
  have d : (∑ y ∈ Hᶜ, (4-degIn G ((H \ X) \ {x}) y)) =
      (∑ y ∈ Hᶜ, (4-degIn G (H \ X) y)) +
      (Hᶜ.filter fun y => G.Adj y x ∧ degIn G (H \ X) y ≤ 4).card := by
    have iden (V : Finset (Fin n)) : V.card = ∑ _y ∈ V, (1 : ℕ) := by simp
    rw [iden (Hᶜ.filter _),sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have l := degIn_sdiff_add G sub.1 y
    have r : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter,filter_singleton];split <;> simp
    rw [r] at l
    by_cases a : G.Adj y x
    · rw [if_pos a] at l
      simp only [a,true_and];split <;> omega
    · rw [if_neg a] at l
      rw [if_neg (fun h => a h.1)];omega
  omega
end LKS.Spider
