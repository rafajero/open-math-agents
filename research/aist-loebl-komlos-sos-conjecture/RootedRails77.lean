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
# Rooted alternating paths with three offers from one anchor
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, LKS-77.
Theorem rooted77 assumes a finite simple graph, a nonempty high set H
of size at least half the order, minimum degree 16 on H and a two-list
bound for all X in H and Y outside H. It finds W in H and x in W.
Every one of the five positions can be prescribed for x, with four
different low links. Every such rail in W satisfies the joint Hall
inequalities for the four links and three requests from x.
The local definitions follow OneArm73 and SharedCost76. The final
inequality is the Hall test, with link and destination subsets variable.
This module makes no assertion about arbitrary trees.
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
lemma degIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
end LKS_H2
open SimpleGraph Finset LKS_H2
namespace LKS.Nine
variable {n : ℕ}
theorem splitDegree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (i : Fin n) : degIn G H i + degIn G Hᶜ i = G.degree i := by
  rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
end LKS.Nine
namespace LKS.Spider
variable {n : ℕ}
def zone62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (i : Fin n) := G.neighborFinset i ∩ H
def Offer57 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x i w : Fin n) : Prop :=
  G.Adj x i ∧ i ∉ S ∧ w ∈ H ∧ w ∉ S ∧ (i=w ∨ (i ∉ H ∧ G.Adj i w))
end LKS.Spider
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {Q H S X Y B C W Z A : Finset (Fin n)} {x y z u v w : Fin n}
open scoped Classical

theorem zone69 : z ∈ zone62 G A y ↔ G.Adj y z ∧ z ∈ A := by simp [zone62]
theorem grp69 (D : Finset (Fin n)) (a : x ∈ D) (s : zone62 G H x ⊆ D) :
 degIn G H x + 1 ≤ D.card := by
 have e : x ∉ zone62 G H x := fun m => (zone69.mp m).1.ne rfl
 exact (card_insert_of_notMem e) ▸ card_le_card (insert_subset a s)
end LKS.Spider
open SimpleGraph Finset LKS_H2
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H A I X Y B C : Finset (Fin n)} {x y z u v w : Fin n}
def near67 (i : Fin 4) (j : Fin 5) := j=i.castSucc ∨ j=i.succ
structure Rail69 (G : SimpleGraph (Fin n)) (H A : Finset (Fin n)) where
 a : Fin 5 → Fin n
 c : Fin 4 → Fin n
 ai : Function.Injective a
 ci : Function.Injective c
 ah : ∀ i, a i ∈ A
 cl : ∀ i, c i ∉ H
 ed : ∀ i j, near67 i j → G.Adj (c i) (a j)

variable (P : Rail69 G H A)
def Rail69.q := univ.image P.a
def Rail69.b := univ.image P.c
open scoped Classical
section
omit [DecidableRel G.Adj]
theorem Rail69.mem (j : Fin 5) : P.a j ∈ P.q := mem_image_of_mem _ (mem_univ _)
theorem Rail69.used (j : Fin 4) : P.c j ∈ P.b := mem_image_of_mem _ (mem_univ _)
theorem Rail69.sub : P.q ⊆ A := by
 rintro _ m
 obtain ⟨i,_,rfl⟩ := mem_image.mp m
 exact P.ah i
theorem Rail69.sz : P.q.card=5 ∧ P.b.card=4 := by
 simp [Rail69.q,Rail69.b,card_image_of_injective _ P.ai,card_image_of_injective _ P.ci]
end
end LKS.Spider
namespace LKS.Spider
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {H A : Finset (Fin n)}
variable (P : Rail69 G H A) {x y v : Fin n}

noncomputable def links71 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (a : Fin 5 → Fin n) := by
 classical
 exact fun i : Fin 4 => Hᶜ.filter fun u => ∀ j, near67 i j → G.Adj u (a j)

theorem link71 (i) : P.c i ∈ links71 G H P.a i :=
 mem_filter.mpr ⟨mem_compl.mpr (P.cl i),P.ed i⟩

theorem low71 (i : Fin 4) : links71 G H P.a i ⊆ Hᶜ := filter_subset _ _
end LKS.Spider
open SimpleGraph Finset Function LKS_H2
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H A : Finset (Fin n)}
open scoped Classical

omit [DecidableRel G.Adj] in
theorem into73 {a : Fin 5 → Fin n} {l : Fin 4} {y : Fin n}
    (hy : y ∈ Hᶜ ∧ ∀ j, near67 l j → G.Adj y (a j)) : y ∈ links71 G H a l := mem_filter.mpr hy
noncomputable def first70 (G : SimpleGraph (Fin n)) (H Q : Finset (Fin n)) (x v : Fin n) :=
  univ.filter fun j => Offer57 G H Q x j v
end LKS.Spider
open SimpleGraph Finset LKS_H2
namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H R X L W U : Finset (Fin n)} {a t : ℕ}

def credit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a t : ℕ)
    (L W : Finset (Fin n)) := ∑ y ∈ L, (min (a-1) (degIn G W y)-t)

theorem budget77 (ta : t ≤ a-1) (s : X ⊆ H) (r : R = H \ X)
    {k m l δ η : ℕ} (mk : k+2=m+l+t) (hm : 2 ≤ m)
    (med : H.card=Hᶜ.card+δ)
    (high : ∀ x ∈ R, k ≤ G.degree x)
    (cut : t*X.card+(∑ x ∈ R, degIn G X x)+η = ∑ y ∈ Hᶜ, (t-degIn G R y))
    (rectangle : ∀ Y ⊆ Hᶜ, (∑ x ∈ R, degIn G R x)+(∑ y ∈ Y, degIn G R y) ≤
      (m-2)*R.card+(a-1)*Y.card) :
    l*R.card+t*δ+η+(∑ x ∈ R, (G.degree x-k)) ≤ credit G a t Hᶜ R := by
  let Y := Hᶜ.filter fun y => a-1 ≤ degIn G R y
  have eq : credit G a t Hᶜ R + t*Hᶜ.card + (∑ y ∈ Y, degIn G R y) =
      (∑ y ∈ Hᶜ, degIn G R y) + (∑ y ∈ Hᶜ, (t-degIn G R y)) + (a-1)*Y.card := by
    unfold credit Y
    rw [show t*Hᶜ.card = ∑ _ ∈ Hᶜ,t by simp [mul_comm],
      show (a-1)*(Hᶜ.filter fun y => a-1 ≤ degIn G R y).card =
        ∑ _ ∈ Hᶜ.filter (fun y => a-1 ≤ degIn G R y), (a-1) by simp [mul_comm],
      sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  have tot : (∑ x ∈ R, degIn G R x)+(∑ x ∈ R, degIn G X x)+(∑ y ∈ Hᶜ, degIn G R y) =
      k*R.card+(∑ x ∈ R, (G.degree x-k)) := by
    rw [sum_degIn_comm G Hᶜ R, show k*R.card = ∑ _ ∈ R,k by simp [mul_comm],
        ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [r,degIn_sdiff_add G s,← degIn_union_of_disjoint G disjoint_compl_right,
        union_compl,degIn_univ,Nat.add_sub_of_le (high _ hx)]
  have h := rectangle Y (filter_subset _ _)
  have e : t*R.card+t*X.card = t*Hᶜ.card+t*δ := by
    rw [← mul_add,← mul_add,r,card_sdiff_add_card_eq_card s,med]
  have u : k*R.card = (m-2)*R.card+l*R.card+t*R.card := by
    rw [← add_mul,← add_mul,show m-2+l+t=k by omega]
  omega

def heavy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n)) :=
  L.filter fun y => 5 ≤ degIn G W y

theorem loss77 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℕ)
    (L W : Finset (Fin n)) (x : Fin n) :
    credit G a 4 L W ≤ credit G a 4 L (W.erase x) + degIn G (heavy G L W) x := by
  unfold credit heavy
  rw [degIn_eq_filter,filter_filter,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have s : G.neighborFinset y ∩ W ⊆ insert x (G.neighborFinset y ∩ W.erase x) := by
    intro z hz
    by_cases eq : z=x
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨(mem_inter.mp hz).1,
        mem_erase.mpr ⟨eq,(mem_inter.mp hz).2⟩⟩))
  have le : degIn G W y ≤ degIn G (W.erase x) y+1 :=
    (card_le_card s).trans (card_insert_le _ _)
  by_cases adj : G.Adj x y
  · simp only [adj,and_true]; split <;> omega
  have eq : degIn G W y ≤ degIn G (W.erase x) y := by
    apply card_le_card
    intro z hz
    have ne : z ≠ x := by
      rintro rfl
      exact adj ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_erase.mpr ⟨ne,(mem_inter.mp hz).2⟩⟩
  omega

theorem extract77 (a8 : 8 ≤ a) (ne : R.Nonempty)
    (ok : (a-6)*R.card ≤ credit G a 4 L R) :
    ∃ W ⊆ R, W.Nonempty ∧ (a-6)*W.card ≤ credit G a 4 L W ∧
      ∀ x ∈ W, a-5 ≤ degIn G (heavy G L W) x := by
  let P := R.powerset.filter fun W => W.Nonempty ∧ (a-6)*W.card ≤ credit G a 4 L W
  have h : R ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,ok⟩
  obtain ⟨W,w,mn⟩ := exists_min_image P card ⟨R,h⟩
  obtain ⟨ws,wn,b⟩ := mem_filter.mp w
  have sub := mem_powerset.mp ws
  refine ⟨W,sub,wn,b,?_⟩
  intro x hx
  have big : 5 ≤ W.card := by
    by_contra! bad
    have z : credit G a 4 L W = 0 := by
      apply sum_eq_zero
      intro y _
      have h : degIn G W y ≤ W.card := card_le_card inter_subset_right
      omega
    have := Nat.mul_pos (show 0 < a-6 by omega) (card_pos.mpr wn)
    omega
  have fail : credit G a 4 L (W.erase x) < (a-6)*(W.erase x).card := by
    by_contra! better
    exact (card_erase_lt_of_mem hx).not_ge (mn _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),
       card_pos.mp (by rw [card_erase_of_mem hx]; omega),better⟩))
  have u : (a-6)*W.card = (a-6)*(W.erase x).card+(a-6) := by
    rw [← Nat.mul_succ,card_erase_of_mem hx]; congr 1; omega
  have := loss77 G a L W x
  omega
end LKS.Round77

namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H R X L W Z U : Finset (Fin n)} {a t : ℕ}
theorem root77 (a8 : 8 ≤ a) (ne : W.Nonempty)
    (ok : (a-6)*W.card ≤ credit G a 4 L W)
    (many : ∀ x ∈ W, a-5 ≤ degIn G (heavy G L W) x) :
    ∃ x ∈ W, 4 ≤ degIn G (heavy G L W) x ∧
       (a = 8 → 5 ≤ degIn G (heavy G L W) x) := by
  by_cases eq : a=8
  · subst a
    have sum : 7*credit G 8 4 L W ≤ 3*(∑ x ∈ W, degIn G (heavy G L W) x) := by
      unfold credit
      rw [sum_degIn_comm]
      unfold heavy
      rw [sum_filter,mul_sum,mul_sum]
      apply sum_le_sum
      intro i _
      split <;> omega
    by_contra! bad
    have le : (∑ x ∈ W, degIn G (heavy G L W) x) ≤ ∑ _ ∈ W, (4:ℕ) := by
      apply sum_le_sum
      intro x hx
      by_contra! h
      exact (bad x hx (by omega)).2.not_ge h
    simp only [sum_const,smul_eq_mul] at le
    have := card_pos.mpr ne
    omega
  obtain ⟨x,hx⟩ := ne
  have := many x hx
  exact ⟨x,hx,by omega,fun e => (eq e).elim⟩

theorem reserved77 (a8 : 8 ≤ a) (ne : (R \ Z).Nonempty) {s : ℕ}
    (ok : (a-6)*R.card+s ≤ credit G a 4 L R)
    (cost : credit G a 4 L R-credit G a 4 (L \ U) (R \ Z) ≤ (a-6)*(R ∩ Z).card+s) :
    ∃ W ⊆ R \ Z, ∃ x ∈ W, 4 ≤ degIn G (heavy G (L \ U) W) x ∧
    ∀ y ∈ W, 3 ≤ degIn G (heavy G (L \ U) W) y := by
  have e := congrArg (fun r => (a-6)*r) (card_sdiff_add_card_inter R Z)
  rw [mul_add] at e
  obtain ⟨W,sub,m,h,b⟩ := extract77 (G := G) (L := L \ U) a8 ne (by omega)
  obtain ⟨x,hx,g,_⟩ := root77 a8 m h b
  exact ⟨W,sub,x,hx,g,fun y hy => by have := b y hy; omega⟩

theorem step77 {x : Fin n} {Q B : Finset (Fin n)}
    (free : B.card < degIn G (heavy G L W) x) (room : Q.card ≤ 4) :
    ∃ y ∈ L, y ∉ B ∧ G.Adj x y ∧ ∃ z ∈ W, z ∉ Q ∧ G.Adj y z := by
  obtain ⟨y,hy,yb⟩ := not_subset.mp (fun h => free.not_ge
    (card_le_card (show G.neighborFinset x ∩ heavy G L W ⊆ B from h)))
  obtain ⟨xy,m⟩ := mem_inter.mp hy
  obtain ⟨yl,d⟩ := mem_filter.mp m
  obtain ⟨z,hz,zq⟩ := not_subset.mp (fun h =>
    (show Q.card < degIn G W y by omega).not_ge
      (card_le_card (show G.neighborFinset y ∩ W ⊆ Q from h)))
  exact ⟨y,yl,yb,(G.mem_neighborFinset _ _).mp xy,z,(mem_inter.mp hz).2,zq,
    (G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1⟩
end LKS.Round77
open SimpleGraph Finset LKS_H2
namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H R X L W A : Finset (Fin n)}

def fee (d e : ℕ) := min 7 d - (4-e)
def bill (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, fee (degIn G X y) (degIn G W y)

theorem chain77 (s : A ⊆ W) (d : Disjoint X W) :
    bill G L (X ∪ A) (W \ A) ≤ bill G L X W + bill G L A (W \ A) := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold fee
  omega

theorem shave77 (ne : H.Nonempty)
    (ok : 2*H.card ≤ bill G L H ∅) :
    ∃ X ⊂ H, bill G L X (H \ X) ≤ 2*X.card ∧
    2*(H \ X).card ≤ bill G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 2*A.card < bill G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ bill G L X (H \ X) ≤ 2*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [bill,fee,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      bill G L (X ∪ A) (H \ (X ∪ A)) ≤ 2*X.card + bill G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chain77 asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change bill G L H ∅ ≤ 2*X.card + bill G L (H \ X) ∅ at e
    have := card_sdiff_add_card_eq_card sub.1
    omega
  intro A s live
  have dis : Disjoint X A := sdiff_disjoint.symm.mono_right s.1
  have u : X ∪ A ⊂ H := by
    refine ⟨union_subset sub.1 (s.1.trans sdiff_subset),fun hyp => s.2 ?_⟩
    intro i hi
    exact (mem_union.mp (hyp (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  by_contra! bad
  have c := add A s.1
  have h := mx (X ∪ A) (mem_filter.mpr ⟨mem_powerset.mpr u.1,u,by
    rw [card_union_of_disjoint dis];omega⟩)
  rw [card_union_of_disjoint dis] at h
  have := card_pos.mpr live
  omega

theorem shares77 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n))
    (x : Fin n) :
    (∑ y ∈ G.neighborFinset x ∩ L, ((420*(n+1)) / degIn G W y).min (105*(n+1))) =
    ∑ y ∈ L, if G.Adj x y then min ((420*(n+1)) / degIn G W y) (105*(n+1)) else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp [and_comm]

def price (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n)) (x : Fin n) :=
  ∑ y ∈ G.neighborFinset x ∩ L, min ((420*(n+1)) / degIn G W y) (105*(n+1))

theorem cheap77 (ne : W.Nonempty)
    (bound : (∑ y ∈ L, min 4 (degIn G W y)) ≤ 4*W.card + ∑ x ∈ W, degIn G X x) :
    ∃ x ∈ W, price G L W x ≤ (105*(n+1))*(4+degIn G X x) := by
  have e : (∑ x ∈ W, price G L W x) ≤ (105*(n+1))*(∑ y ∈ L, min 4 (degIn G W y)) := by
    unfold price
    simp_rw [shares77]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro y _
    rw [← sum_filter,sum_const,smul_eq_mul,degIn_eq_filter]
    rw [show (W.filter fun x => G.Adj x y)=(W.filter fun x => G.Adj y x) by ext; simp [G.adj_comm]]
    generalize (W.filter fun x => G.Adj y x).card = d
    by_cases lo : d ≤ 4
    · rw [min_eq_right lo,mul_comm (105*(n+1))]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)
    rw [min_eq_left (by omega : 4 ≤ d)]
    rw [show 105*(n+1)*4=420*(n+1) by omega]
    exact (Nat.mul_le_mul_left d (min_le_left _ _)).trans (Nat.mul_div_le (420*(n+1)) d)
  by_contra! bad
  have u := sum_lt_sum_of_nonempty ne bad
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at u
  have z := Nat.mul_le_mul_left (105*(n+1)) bound
  rw [mul_comm W.card 4] at u
  exact u.not_ge (e.trans z)

theorem paid77 (s : X ⊂ H) (med : L.card ≤ H.card)
    (pay : bill G L X (H \ X) ≤ 2*X.card)
    (deg : 6*X.card ≤ (∑ y ∈ L, min 7 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x) :
    ∃ x ∈ H \ X, price G L (H \ X) x ≤ (105*(n+1))*(4+degIn G X x) := by
  apply cheap77 (sdiff_nonempty.mpr s.2)
  have h : (∑ y ∈ L, min 7 (degIn G X y)) + (∑ y ∈ L, min 4 (degIn G (H \ X) y)) ≤
      bill G L X (H \ X) + 4*L.card := by
    unfold bill
    rw [show 4*L.card=∑ _ ∈ L,(4:ℕ) by simp [mul_comm],← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    unfold fee
    omega
  rw [sum_degIn_comm G X] at deg
  have := card_sdiff_add_card_eq_card s.1
  omega
end LKS.Round77
open SimpleGraph Finset LKS_H2
namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W X F : Finset (Fin n)} {x : Fin n}
theorem cells77 (r c : ℕ) (hr : r ≤ 4) (hc : c ≤ 2) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 105 ∧ (7-c-r/2-r%2)*p ≤ 420 ∧
    (105*(4+c) < (10-r)*p ∨ (c=2 ∧ r=4 ∧ p=105)) := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  have h : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rcases h with rfl|rfl|rfl <;>
    first | exact ⟨105,by decide⟩ | exact ⟨84,by decide⟩ | exact ⟨70,by decide⟩ | exact ⟨60,by decide⟩

theorem noBlock77 (r c : ℕ) (hr : r ≤ 4) (hc : c ≤ 2)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 10 ≤ F.card+r)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, 2*(degIn G W y+c)+r ≤ 14)
    (rich : 0 < degIn G (heavy G Hᶜ W) x) : False := by
  obtain ⟨p,_,p1,p2,p3⟩ := cells77 r c hr hc
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  have b : F.card*(p*(n+1)) ≤ ∑ y ∈ F, val y := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    refine le_min ((Nat.le_div_iff_mul_le (pos y hy)).mpr ?_) (Nat.mul_le_mul_right _ p1)
    have h := cap y hy
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right p
      (show degIn G W y ≤ 7-c-r/2-r%2 by omega)).trans p2)
  have a : 105*(4+c) ≤ F.card*p := by
    have g := Nat.mul_le_mul_right p (show 10-r ≤ F.card by omega)
    rcases p3 with k|⟨cc,rr,pp⟩
    · omega
    · rw [pp] at g ⊢; omega
  have lo : 105*(n+1)*(4+c) ≤ ∑ y ∈ F, val y := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right (n+1) a).trans (by rw [mul_assoc]; exact b)
  have inc : (∑ y ∈ F, val y) ≤ price G Hᶜ W x := sum_le_sum_of_subset sub
  rcases p3 with k|⟨cc,rr,_⟩
  · have g := Nat.mul_le_mul_right p (show 10-r ≤ F.card by omega)
    have z := Nat.mul_lt_mul_of_pos_right (k.trans_le g) (show 0 < n+1 by omega)
    rw [mul_assoc F.card] at z
    rw [mul_right_comm 105] at cheap
    exact z.not_ge (b.trans (inc.trans cheap))
  obtain ⟨y,hy⟩ := card_pos.mp rich
  obtain ⟨m,t⟩ := mem_inter.mp hy
  obtain ⟨l,d⟩ := mem_filter.mp t
  have no : y ∉ F := fun h => by have := cap y h;omega
  have s : insert y F ⊆ G.neighborFinset x ∩ Hᶜ := insert_subset (mem_inter.mpr ⟨m,l⟩) sub
  have h : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x := sum_le_sum_of_subset s
  rw [sum_insert no] at h
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le (by omega : 0 < degIn G W y)).mpr
    (by omega)) (by omega)
  omega
end LKS.Round77
open SimpleGraph Finset LKS_H2 LKS.Spider
namespace LKS.Round77
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W X : Finset (Fin n)} {x y : Fin n}


theorem omit77 (P : Rail69 G H W) (J : Finset (Fin 4)) (yl : y ∈ Hᶜ)
    (out : y ∉ J.biUnion (links71 G H P.a)) :
    2*degIn G P.q y + J.card ≤ 10 := by
  let D := P.q \ G.neighborFinset y
  let I := J.filter fun i => P.a i.castSucc ∈ D
  let K := J \ I
  have le : I.card ≤ D.card := by
    rw [← card_image_of_injective I (P.ai.comp (Fin.castSucc_injective 4))]
    exact card_le_card (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2)
  have ge : K.card ≤ D.card := by
    rw [← card_image_of_injective K (P.ai.comp (Fin.succ_injective 4))]
    apply card_le_card
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨m,u⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨P.mem _,fun h => out (mem_biUnion.mpr ⟨i,m,?_⟩)⟩
    refine into73 ⟨yl,?_⟩
    intro j hj
    rcases hj with rfl|rfl
    · by_contra bad
      exact u (mem_filter.mpr ⟨m,mem_sdiff.mpr ⟨P.mem _,fun l => bad ((G.mem_neighborFinset _ _).mp l)⟩⟩)
    exact (G.mem_neighborFinset _ _).mp h
  have count : K.card+I.card=J.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have m : D.card + degIn G P.q y = 5 := by
    unfold D degIn
    rw [inter_comm,card_sdiff_add_card_inter,P.sz.1]
  omega

def Supply77 (G : SimpleGraph (Fin n)) (H W : Finset (Fin n)) (x : Fin n)
    (P : Rail69 G H W) :=
    ∀ (J : Finset (Fin 4)) (Z : Finset (Fin n)),
      J.card + 3 ≤ Z.card + (J.biUnion (links71 G H P.a) ∪
       ((univ \ Z).biUnion fun v => first70 G H P.q x v)).card

set_option maxHeartbeats 1600000 in
theorem donor77 
    (P : Rail69 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 16 ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (rich : 0 < degIn G (heavy G Hᶜ W) x) :
    Supply77 G H W x P := by
  let M := links71 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => low71 P i
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',link71 P i⟩)

  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+3 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+2 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 2 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz.1] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 10 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  refine noBlock77 (G := G) (H := H) (W := W) (x := x) J.card A.card
    (by simpa using card_le_univ J) (by omega) cheap fsub fc ?_ ?_ rich
  · intro u hu
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  intro u hu
  obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
  have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
  have o := omit77 P J m (fun t => ub (mem_union_left _ t))
  have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
    intro v h
    obtain ⟨vu,vw⟩ := mem_inter.mp h
    by_cases vq : v ∈ P.q
    · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
    refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
    by_contra vz
    exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
      fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
      ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
  have a : degIn G W u ≤ degIn G P.q u+(E ∩ W).card :=
    (card_le_card inc).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter E W
  have := card_le_card ax
  omega
end LKS.Round77
open SimpleGraph Finset LKS_H2
namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W X L A : Finset (Fin n)} {x y : Fin n}
def tight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n)) :=
  (2*W.card ≤ bill G L W ∅) ∧
    ∀ A ⊂ W, A.Nonempty → 2*A.card < bill G L A (W \ A)
def row (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L W : Finset (Fin n)) (x : Fin n) :=
  G.neighborFinset x ∩ heavy G L W
def col (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (W : Finset (Fin n)) (y : Fin n) :=
  G.neighborFinset y ∩ W
theorem fan77 (ok : tight G L W) (s : A ⊆ W) (ne : A.Nonempty)
    (sm : ∀ v ∈ A, (row G L W v).card ≤ 3)
    (cl : ∀ v ∈ A, ∀ u ∈ row G L W v, degIn G (W \ A) u ≤ 1) : False := by
  have b : 2*A.card ≤ bill G L A (W \ A) := by
    rcases s.eq_or_ssubset with e|t
    · subst A;simpa using ok.1
    exact (ok.2 _ t ne).le
  have sum : 7*bill G L A (W \ A) ≤ 4*∑ v ∈ A, degIn G (heavy G L W) v := by
    rw [sum_degIn_comm]
    unfold bill heavy
    rw [sum_filter,mul_sum,mul_sum]
    apply sum_le_sum
    intro u hu
    have e := degIn_sdiff_add G s u
    unfold fee
    by_cases p : 0 < degIn G A u
    · obtain ⟨v,m⟩ := card_pos.mp p
      have h := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      split
      · next d =>
          have := cl v (mem_inter.mp m).2 u
            (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,mem_filter.mpr ⟨hu,d⟩⟩)
          omega
      · omega
    split <;> omega
  have l : (∑ v ∈ A, degIn G (heavy G L W) v) ≤ ∑ _ ∈ A, (3 : ℕ) := sum_le_sum sm
  simp only [sum_const,smul_eq_mul] at l
  have := card_pos.mpr ne
  omega

theorem rows77 (ok : tight G L W) (m : x ∈ W) : 3 ≤ (row G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun s => fan77 ok sub (singleton_nonempty _) ?_ ?_⟩
    · intro v _
      have e : heavy G L W = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have d := (mem_filter.mp hy).2
        have k : degIn G W y ≤ 1 := (card_le_card
          (inter_subset_right.trans s)).trans (by simp)
        omega
      simp [row,e]
    · intro v _ u _
      have : W \ {x} = ∅ := sdiff_eq_empty_iff_subset.mpr s
      simp [this,degIn]
  have b := ok.2 _ p (singleton_nonempty _)
  have e : bill G L {x} (W \ {x}) ≤ (row G L W x).card := by
    unfold bill row
    rw [show G.neighborFinset x ∩ heavy G L W =
      L.filter fun y => G.Adj y x ∧ 5 ≤ degIn G W y by
        ext; simp [heavy,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold fee
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega

theorem incident77 (m : y ∈ row G L W x) : G.Adj y x ∧ y ∈ heavy G L W ∧ 5 ≤ (col G W y).card :=
  ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,(mem_inter.mp m).2,
    (mem_filter.mp (mem_inter.mp m).2).2⟩
theorem back77 (m : y ∈ heavy G L W) (h : x ∈ col G W y) : y ∈ row G L W x :=
  mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm,m⟩
theorem toCol77 (m : y ∈ row G L W x) (h : x ∈ W) : x ∈ col G W y :=
  mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (incident77 m).1,h⟩

theorem escape77 (ok : tight G L W) (h : x ∈ W) (m : y ∈ row G L W x) :
    ∃ z ∈ col G W y, z ≠ x ∧ (4 ≤ (row G L W z).card ∨
      ∃ b ∈ row G L W z, ∃ u ∈ col G W b, u ∉ col G W y) := by
  let A := (col G W y).erase x
  have big := (incident77 m).2.2
  have ne : A.Nonempty := card_pos.mp (by
    unfold A;rw [card_erase_of_mem (toCol77 m h)];omega)
  by_contra! no
  apply fan77 ok (show A ⊆ W from (erase_subset _ _).trans inter_subset_right) ne
  · intro v hv
    obtain ⟨u,t⟩ := mem_erase.mp hv
    exact Nat.le_of_lt_succ (no v t u).1
  intro v hv b hb
  obtain ⟨u,t⟩ := mem_erase.mp hv
  have s : G.neighborFinset b ∩ (W \ A) ⊆ {x} := by
    intro i hi
    obtain ⟨ib,iw⟩ := mem_inter.mp hi
    have q := (no v t u).2 b hb i (mem_inter.mpr ⟨ib,(mem_sdiff.mp iw).1⟩)
    exact mem_singleton.mpr (by_contra fun a => (mem_sdiff.mp iw).2 (mem_erase.mpr ⟨a,q⟩))
  exact (card_le_card s).trans (by simp)
end LKS.Round77
open SimpleGraph Finset LKS_H2 LKS.Spider
namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W L : Finset (Fin n)} {x y z w v a b c d : Fin n}

set_option maxHeartbeats 3000000 in
theorem avoid77 {S B : Finset (Fin n)} (h : B.card < S.card) :
    ∃ i ∈ S, i ∉ B := not_subset.mp (fun t => h.not_ge (card_le_card t))

set_option maxHeartbeats 3000000 in
theorem pair77 (ok : tight G L W) (h : x ∈ W) :
    ∃ a ∈ row G L W x, ∃ y ∈ col G W a, y ≠ x ∧
        4 ≤ (row G L W x ∪ row G L W y).card := by
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < (row G L W x).card by have := rows77 ok h;omega)
  obtain ⟨z,k,o,t⟩ := escape77 ok h m
  by_contra! no
  have big := rows77 ok h
  have e : row G L W z ⊆ row G L W x := by
    have eq := eq_of_subset_of_card_le (subset_union_left (s₂ := row G L W z)
      (s₁ := row G L W x)) (by have := no a m z k o; omega)
    exact (show row G L W z ⊆ row G L W x ∪ row G L W z from subset_union_right).trans eq.ge
  rcases t with q|⟨b,bm,u,um,ua⟩
  · exact (no a m z k o).not_ge (q.trans (card_le_card subset_union_right))
  have un : u ≠ x := fun eq => ua (eq.symm ▸ toCol77 m h)
  have small := no b (e bm) u um un
  have l := rows77 ok (mem_inter.mp um).2
  have f : row G L W u = row G L W x ∪ row G L W u :=
    eq_of_subset_of_card_le subset_union_right (by omega)
  exact ua (toCol77 (show a ∈ row G L W u by rw [f]; exact mem_union_left _ m) (mem_inter.mp um).2)

set_option maxHeartbeats 3000000 in
theorem full77 {S : Finset (Fin n)} (m : 3 ≤ S.card) (s : S ⊆ {a,b,c}) :
    S = {a,b,c} := eq_of_subset_of_card_le s (by
  have := card_insert_le a ({b,c} : Finset (Fin n))
  have := card_insert_le b ({c} : Finset (Fin n))
  simp only [card_singleton] at *
  omega)

set_option maxHeartbeats 3000000 in
theorem upper77 (a b c d : Fin n) : ({a,b,c,d} : Finset _).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

set_option maxHeartbeats 3000000 in
theorem last77 (s : ¬ row G L W v ⊆ {a,b,c})
    (x y z : Fin n) :
    ∃ d ∈ row G L W v, d ∉ ({a,b,c} : Finset _) ∧
    ∃ w ∈ col G W d, w ∉ ({x,y,z,v} : Finset _) := by
  obtain ⟨d,h,o⟩ := not_subset.mp s
  exact ⟨d,h,o,avoid77 (lt_of_le_of_lt (upper77 _ _ _ _) (incident77 h).2.2)⟩

def PathAt (G : SimpleGraph (Fin n)) (H W : Finset (Fin n)) (x : Fin n) (i : Fin 5) :=
  ∃ P : Rail69 G H W, P.a i=x

set_option maxHeartbeats 3000000 in
theorem plant77 (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W) (mv : v ∈ W) (mw : w ∈ W)
    (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (yb : b ∈ row G Hᶜ W y) (zb : b ∈ row G Hᶜ W z)
    (zc : c ∈ row G Hᶜ W z) (vc : c ∈ row G Hᶜ W v)
    (vd : d ∈ row G Hᶜ W v) (wd : d ∈ row G Hᶜ W w)
    (h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ x ≠ w ∧ y ≠ z ∧ y ≠ v ∧ y ≠ w ∧ z ≠ v ∧ z ≠ w ∧ v ≠ w)
    (t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    PathAt G H W x 0 ∧ PathAt G H W y 1 ∧ PathAt G H W z 2 ∧
    PathAt G H W v 3 ∧ PathAt G H W w 4 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := t
  let q : Fin 5 → Fin n := fun i => if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else if i.val=3 then v else w
  let e : Fin 4 → Fin n := fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
  have qi : Function.Injective q := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have ei : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [e,t1,t2,t3,t4,t5,t6,Ne.symm t1,Ne.symm t2,Ne.symm t3,Ne.symm t4,Ne.symm t5,Ne.symm t6]
  have ah : ∀ i, q i ∈ W := by intro i;fin_cases i <;> simp [q,mx,my,mz,mv,mw]
  have la := mem_compl.mp (mem_filter.mp (incident77 xa).2.1).1
  have lb := mem_compl.mp (mem_filter.mp (incident77 yb).2.1).1
  have lc := mem_compl.mp (mem_filter.mp (incident77 zc).2.1).1
  have ld := mem_compl.mp (mem_filter.mp (incident77 vd).2.1).1
  have el : ∀ i, e i ∉ H := by intro i; fin_cases i <;> simp [e,la,lb,lc,ld]
  have ed : ∀ i j, near67 i j → G.Adj (e i) (q j) := by
    intro i j hj
    fin_cases i <;> rcases hj with rfl|rfl
    exact (incident77 xa).1
    exact (incident77 ya).1
    exact (incident77 yb).1
    exact (incident77 zb).1
    exact (incident77 zc).1
    exact (incident77 vc).1
    exact (incident77 vd).1
    exact (incident77 wd).1
  let P : Rail69 G H W := ⟨q,e,qi,ei,ah,el,ed⟩
  exact ⟨⟨P,rfl⟩,⟨P,rfl⟩,⟨P,rfl⟩,⟨P,rfl⟩,P,rfl⟩
end LKS.Round77
open SimpleGraph Finset LKS_H2 LKS.Spider
namespace LKS.Round77
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S R : Finset (Fin n)} {x y z w v a b c d : Fin n}

set_option maxHeartbeats 3000000 in
theorem pick77 (r : 3 ≤ R.card) (s : 3 ≤ S.card) (u : 4 ≤ (R ∪ S).card)
    (h : a ∈ S) : ∃ b ∈ R, b ≠ a ∧ ∀ c, ¬ S ⊆ {a,b,c} := by
  by_cases p : R ⊆ S
  · obtain ⟨i,m,o⟩ := avoid77 (show ({a} : Finset _).card < R.card by simp;omega)
    rw [union_eq_right.mpr p] at u
    refine ⟨i,m,by simpa using o,fun c t => ?_⟩
    rw [full77 s t] at u
    have l : ({a,i,c} : Finset _).card ≤ 3 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    omega
  obtain ⟨i,m,o⟩ := not_subset.mp p
  exact ⟨i,m,fun e => o (e.symm ▸ h),fun c t => o (by rw [full77 s t];simp)⟩

set_option maxHeartbeats 3000000 in
theorem turn77 (ok : tight G Hᶜ W) (mx : x ∈ W) (my : y ∈ W)
    (ne : x ≠ y) (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (u : 4 ≤ (row G Hᶜ W y ∪ row G Hᶜ W x).card) :
    PathAt G H W x 1 ∧ PathAt G H W y 2 := by
  obtain ⟨b,yb,ba,endx⟩ := pick77 (rows77 ok my) (rows77 ok mx) u xa
  obtain ⟨z,mz,zo⟩ := avoid77 (show ({x,y} : Finset _).card < (col G W b).card by
    have := (incident77 yb).2.2
    have := card_insert_le x ({y} : Finset _)
    simp only [card_singleton] at *
    omega)
  have zw : z ∈ W := (mem_inter.mp mz).2
  have zb := back77 (incident77 yb).2.1 mz
  obtain ⟨c,zc,co⟩ := avoid77 (show ({a,b} : Finset _).card < (row G Hᶜ W z).card by
    have := rows77 ok zw
    have := card_insert_le a ({b} : Finset _)
    simp only [card_singleton] at *
    omega)
  obtain ⟨v,mv,vo⟩ := avoid77 (show ({x,y,z} : Finset _).card < (col G W c).card by
    have := (incident77 zc).2.2
    have := card_insert_le x ({y,z} : Finset _)
    have := card_insert_le y ({z} : Finset _)
    simp only [card_singleton] at *
    omega)
  have vw : v ∈ W := (mem_inter.mp mv).2
  have vc := back77 (incident77 zc).2.1 mv
  obtain ⟨d,xd,dout,w,mw,wo⟩ := last77 (endx c) y z v
  have ww : w ∈ W := (mem_inter.mp mw).2
  have wd := back77 (incident77 xd).2.1 mw
  simp only [mem_insert,mem_singleton,not_or] at zo co vo dout wo
  have p := plant77 ww mx my zw vw wd xd xa ya yb zb zc vc (by grind) (by grind)
  exact ⟨p.2.1,p.2.2.1⟩

set_option maxHeartbeats 3000000 in
theorem close77 (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W) (mv : v ∈ W)
    (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (yb : b ∈ row G Hᶜ W y) (zb : b ∈ row G Hᶜ W z)
    (zc : c ∈ row G Hᶜ W z) (vc : c ∈ row G Hᶜ W v)
    (h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ y ≠ z ∧ y ≠ v ∧ z ≠ v)
    (t : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (out : ¬ row G Hᶜ W v ⊆ {a,b,c}) : PathAt G H W x 0 := by
  obtain ⟨d,vd,dout,w,mw,wo⟩ := last77 out x y z
  have ww : w ∈ W := (mem_inter.mp mw).2
  have wd := back77 (incident77 vd).2.1 mw
  simp only [mem_insert,mem_singleton,not_or] at dout wo
  exact (plant77 mx my mz mv ww xa ya yb zb zc vc vd wd (by grind) (by grind)).1

set_option maxHeartbeats 3000000 in
theorem start77 (ok : tight G Hᶜ W) (mx : x ∈ W) : PathAt G H W x 0 := by
  obtain ⟨a,xa⟩ := card_pos.mp (show 0 < (row G Hᶜ W x).card by have := rows77 ok mx;omega)
  obtain ⟨y,my,yx,t⟩ := escape77 ok mx xa
  have yw : y ∈ W := (mem_inter.mp my).2
  have ya := back77 (incident77 xa).2.1 my
  have step : ∃ b ∈ row G Hᶜ W y, b ≠ a ∧ ∃ z ∈ col G W b, z ≠ x ∧ z ≠ y ∧
      (4 ≤ (row G Hᶜ W y).card ∨ a ∉ row G Hᶜ W z) := by
    rcases t with g|⟨b,h,z,k,o⟩
    · obtain ⟨b,h,o⟩ := avoid77 (show ({a} : Finset _).card < (row G Hᶜ W y).card by simp;omega)
      obtain ⟨z,k,l⟩ := avoid77 (show ({x,y} : Finset _).card < (col G W b).card by
        have := (incident77 h).2.2
        have := card_insert_le x ({y} : Finset _)
        simp only [card_singleton] at *
        omega)
      simp only [mem_insert,mem_singleton,not_or] at o l
      exact ⟨b,h,o,z,k,l.1,l.2,.inl g⟩
    refine ⟨b,h,fun e => o (e ▸ k),z,k,?_,?_,.inr (fun u => o (toCol77 u (mem_inter.mp k).2))⟩
    · rintro rfl; exact o (toCol77 xa mx)
    · rintro rfl; exact o my
  obtain ⟨b,yb,ba,z,mz,zx,zy,q⟩ := step
  have zw : z ∈ W := (mem_inter.mp mz).2
  have zb := back77 (incident77 yb).2.1 mz
  obtain ⟨c,zc,co⟩ := avoid77 (show ({a,b} : Finset _).card < (row G Hᶜ W z).card by
    have := rows77 ok zw
    have := card_insert_le a ({b} : Finset _)
    simp only [card_singleton] at *
    omega)
  obtain ⟨v,mv,vo⟩ := avoid77 (show ({x,y,z} : Finset _).card < (col G W c).card by
    have := (incident77 zc).2.2
    have := card_insert_le x ({y,z} : Finset _)
    have := card_insert_le y ({z} : Finset _)
    simp only [card_singleton] at *
    omega)
  have vw : v ∈ W := (mem_inter.mp mv).2
  have vc := back77 (incident77 zc).2.1 mv
  simp only [mem_insert,mem_singleton,not_or] at vo co
  by_cases sub : row G Hᶜ W v ⊆ {a,b,c}
  · have eq := full77 (rows77 ok vw) sub
    have va : a ∈ row G Hᶜ W v := by rw [eq];simp
    have vb : b ∈ row G Hᶜ W v := by rw [eq];simp
    rcases q with g|o
    · apply close77 mx vw zw yw xa va vc zc zb yb (by grind) (by grind)
      intro s
      have := card_le_card s
      have := card_insert_le a ({c,b} : Finset _)
      have := card_insert_le c ({b} : Finset _)
      simp only [card_singleton] at *
      omega
    apply close77 mx yw vw zw xa ya yb vb vc zc (by grind) (by grind)
    intro s
    apply o
    rw [full77 (rows77 ok zw) s]
    simp
  exact close77 mx yw zw vw xa ya yb zb zc vc (by grind) (by grind) sub

set_option maxHeartbeats 3000000 in
theorem all77 (ok : tight G Hᶜ W) (mx : x ∈ W) (i : Fin 5) : PathAt G H W x i := by
  obtain ⟨a,m,y,t,o,h⟩ := pair77 ok mx
  have my : y ∈ W := (mem_inter.mp t).2
  have ya := back77 (incident77 m).2.1 t
  have r := (turn77 ok mx my o.symm m ya (by rw [union_comm];exact h)).1
  have b := (turn77 ok my mx o ya m h).2
  have reverse {j : Fin 5} (p : PathAt G H W x j) : PathAt G H W x j.rev := by
    obtain ⟨P,e⟩ := p
    have near : ∀ (u : Fin 4) (v : Fin 5), near67 u v → near67 u.rev v.rev := by
      unfold near67;decide
    have inj (k : ℕ) : Function.Injective (Fin.rev : Fin k → Fin k) :=
      Function.LeftInverse.injective (g := Fin.rev) (fun l => Fin.rev_rev l)
    refine ⟨⟨P.a ∘ Fin.rev,P.c ∘ Fin.rev,P.ai.comp (inj _),P.ci.comp (inj _),fun _ => P.ah _,
      fun _ => P.cl _,fun l k f => P.ed _ _ (near l k f)⟩,?_⟩
    change P.a j.rev.rev=x
    rwa [Fin.rev_rev]
  fin_cases i
  · exact start77 ok mx
  · exact r
  · exact b
  · exact reverse r
  · exact reverse (start77 ok mx)
end LKS.Round77
open SimpleGraph Finset LKS_H2 LKS.Spider
namespace LKS.Round77
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {U : Finset (Fin (k+1))} {p : Fin 9 → Fin (k+1)} {α : Type} [Fintype α]
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem clip77 (high : ∀ i ∈ H, 16 ≤ G.degree i)
    (recb : ∀ Y ⊆ Hᶜ, (∑ i ∈ X, degIn G X i)+(∑ y ∈ Y, degIn G X y) ≤
      10*X.card+7*Y.card) (sub : X ⊆ H) :
    6*X.card ≤ (∑ y ∈ Hᶜ, min 7 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
  let Y := Hᶜ.filter fun y => 7 ≤ degIn G X y
  have b := recb Y (filter_subset _ _)
  have e : (∑ y ∈ Hᶜ, min 7 (degIn G X y)) + (∑ y ∈ Y, degIn G X y) =
      (∑ y ∈ Hᶜ, degIn G X y)+7*Y.card := by
    rw [show 7*Y.card = ∑ _ ∈ Y,7 by simp [mul_comm]]
    unfold Y
    rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split <;> omega
  have d : 16*X.card ≤ (∑ i ∈ X, degIn G (H \ X) i) + (∑ i ∈ X, degIn G X i) +
      ∑ i ∈ Hᶜ, degIn G X i := by
    rw [sum_degIn_comm G Hᶜ X,← sum_add_distrib,← sum_add_distrib,
      show 16*X.card=∑ _ ∈ X,16 by simp [mul_comm]]
    apply sum_le_sum
    intro i hi
    rw [degIn_sdiff_add G sub, Nine.splitDegree]
    exact high i (sub hi)
  omega

set_option maxHeartbeats 3000000 in
theorem rooted77 (hn : 0 < n) (med : n ≤ 2*H.card)
    (hi : ∀ i ∈ H, 16 ≤ G.degree i)
    (rectangle : ∀ X ⊆ H, ∀ Y ⊆ Hᶜ, (∑ i ∈ X, degIn G X i)+(∑ y ∈ Y, degIn G X y) ≤
      10*X.card+7*Y.card) :
    ∃ W ⊆ H, ∃ x ∈ W, (∀ i, PathAt G H W x i) ∧
    ∀ P : Rail69 G H W, x ∈ P.q → Supply77 G H W x P := by
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have cap (X : Finset (Fin n)) (s : X ⊆ H) := clip77 hi (rectangle X s) s
  have c := cap H Subset.rfl
  simp [degIn] at c
  have base : 2*H.card ≤ bill G Hᶜ H ∅ := by
    have e' : (∑ y ∈ Hᶜ, min 7 (degIn G H y)) ≤ bill G Hᶜ H ∅ + 4*Hᶜ.card := by
      unfold bill
      rw [show 4*Hᶜ.card = ∑ _ ∈ Hᶜ,4 by simp [mul_comm],← sum_add_distrib]
      apply sum_le_sum
      intro y _
      unfold fee
      omega
    unfold degIn at e'
    omega
  obtain ⟨X,xs,pay,f,g⟩ := shave77 (card_pos.mp (by omega)) base
  have ok : tight G Hᶜ (H \ X) := ⟨f,g⟩
  obtain ⟨x,h,good⟩ := paid77 xs (by omega) pay (cap X xs.1)
  refine ⟨_,sdiff_subset,x,h,all77 ok h,fun P m => ?_⟩
  apply donor77 P sdiff_subset m (hi x (mem_sdiff.mp h).1)
  · rwa [show H \ (H \ X)=X by exact Finset.sdiff_sdiff_eq_self xs.1]
  exact lt_of_lt_of_le (by decide : 0 < 3) (rows77 ok h)
end LKS.Round77
