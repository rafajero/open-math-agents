import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two successive bipartite degree cores

Rafael Jerônimo de Lima e Silva and Codex, December 2026.
A standalone auxiliary result motivated by the Loebl–Komlós–Sós problem.
It does not assert the conjecture or any unconditional tree embedding.

The theorem doublePeel excludes simultaneous local conditions on two cores.
H is the high side, S a selected subset of the low side, and a and r are
parameters with r ≤ 2 and 13 + 3r ≤ a. The first core controls the
deficit after deleting rows. The second works only on retained rows
against S. Its surviving rows must have at least a + 2 neighbors in S.
The hypotheses cl, df, cage and rows are explicit inputs from the application.
The independent theorem precise bounds the sum of positive degree
excesses when every candidate core fails a row or column condition.
-/

namespace DoublePeeling
open Finset SimpleGraph
variable {n : ℕ}

def degIn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) (v : Fin n) :=
  (G.neighborFinset v ∩ X).card

theorem degIn_eq_filter (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) : degIn G X v = (X.filter (G.Adj v)).card := by
  unfold degIn
  congr 1
  ext
  simp [and_comm]

theorem degIn_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (s : X ⊆ Y) (v : Fin n) : degIn G X v ≤ degIn G Y v :=
  card_le_card (inter_subset_inter Subset.rfl s)

theorem degIn_sdiff_add (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (s : X ⊆ Y) (v : Fin n) :
    degIn G (Y \ X) v + degIn G X v = degIn G Y v := by
  simp only [degIn_eq_filter,card_filter]
  exact sum_sdiff s

theorem sum_degIn_comm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n)) :
    ∑ x∈X, degIn G Y x = ∑ y∈Y, degIn G X y := by
  simp only [degIn_eq_filter,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
end DoublePeeling
open Finset SimpleGraph
namespace DoublePeeling
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable {H L W Y : Finset (Fin n)} {p q : ℕ}

def edges (A B : Finset (Fin n)) := ∑ x∈A, degIn G B x

theorem flip (A B : Finset (Fin n)) : edges G A B = edges G B A :=
  sum_degIn_comm G A B

theorem split (A : Finset (Fin n)) (s : Y ⊆ L) :
    edges G A (L \ Y) + edges G A Y = edges G A L := by
  unfold edges
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => degIn_sdiff_add G s x

theorem splitLeft (A : Finset (Fin n)) (s : W ⊆ H) :
    edges G (H \ W) A + edges G W A = edges G H A := by
  rw [flip G _ A,flip G W A,flip G H A]
  exact split G A s

structure Kernel (H L W Y : Finset (Fin n)) (p q : ℕ) : Prop where
  wh : W ⊆ H
  yl : Y ⊆ L
  row : ∀ x∈W, p+1 ≤ degIn G Y x
  col : ∀ y∈Y, q+1 ≤ degIn G W y
  outside : ∀ x∈H \ W, degIn G Y x ≤ p
  other : ∀ y∈L \ Y, degIn G W y ≤ q
  lost : edges G (H \ W) L + edges G W (L \ Y) ≤ p*(H \ W).card + q*(L \ Y).card

set_option maxHeartbeats 800000 in
theorem peel (H L : Finset (Fin n)) (p q : ℕ) :
    ∃ W Y, Kernel G H L W Y p q := by
  let pairs := H.powerset ×ˢ L.powerset
  let score (z : Finset (Fin n) × Finset (Fin n)) : ℤ :=
    ↑(edges G z.1 z.2) - ↑(p*z.1.card + q*z.2.card)
  have all (A B : Finset (Fin n)) : (A,B)∈pairs ↔ A ⊆ H ∧ B ⊆ L := by simp [pairs]
  obtain ⟨z,hz,mx⟩ := exists_max_image pairs score ⟨(H,L),(all H L).mpr ⟨Subset.rfl,Subset.rfl⟩⟩
  let D := pairs.filter (fun t => score t = score z)
  obtain ⟨⟨W,Y⟩,m,mn⟩ := exists_min_image D (fun t => t.1.card+t.2.card)
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨s,e⟩ := mem_filter.mp m
  obtain ⟨wh,yl⟩ := (all _ _).mp s
  have best (A B : Finset (Fin n)) (ah : A ⊆ H) (bl : B ⊆ L) :
      edges G A B + (p*W.card+q*Y.card) ≤ edges G W Y + (p*A.card+q*B.card) ∧
      (A.card+B.card < W.card+Y.card →
       edges G A B + (p*W.card+q*Y.card) < edges G W Y + (p*A.card+q*B.card)) := by
    have t := (all _ _).mpr ⟨ah,bl⟩
    have a := (mx _ t).trans e.ge
    have b (l : A.card+B.card < W.card+Y.card) : score (A,B) < score (W,Y) :=
      lt_of_le_of_ne a fun eq => (mn _ (mem_filter.mpr ⟨t,eq.trans e⟩)).not_gt l
    dsimp [score] at a b
    constructor
    · omega
    intro l
    have := b l
    omega
  refine ⟨W,Y,wh,yl,?_,?_,?_,?_,?_⟩
  · intro x h
    have t := card_erase_add_one h
    have u := (best _ Y ((erase_subset x W).trans wh) yl).2 (by omega)
    have a : edges G (W.erase x) Y + degIn G Y x = edges G W Y := sum_erase_add _ _ h
    rw [← t,mul_add,mul_one] at u
    omega
  · intro y h
    have t := card_erase_add_one h
    have u := (best W _ wh ((erase_subset y Y).trans yl)).2 (by omega)
    have a : edges G (Y.erase y) W + degIn G W y = edges G Y W := sum_erase_add _ _ h
    rw [flip G _ W,flip G Y W] at a
    rw [← t,mul_add,mul_one] at u
    omega
  · intro x h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have u := (best _ Y (insert_subset a wh) yl).1
    have t : edges G (insert x W) Y = degIn G Y x + edges G W Y := sum_insert b
    rw [t,card_insert_of_notMem b,mul_add,mul_one] at u
    omega
  · intro y h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have u := (best W _ wh (insert_subset a yl)).1
    have t : edges G (insert y Y) W = degIn G W y + edges G Y W := sum_insert b
    rw [flip G _ W,flip G Y W] at t
    rw [t,card_insert_of_notMem b,mul_add,mul_one] at u
    omega
  have u := (best H L Subset.rfl Subset.rfl).1
  have a := splitLeft G L wh
  have b := split G W yl
  have c := congrArg (fun x => p*x) (card_sdiff_add_card_eq_card wh)
  have d := congrArg (fun x => q*x) (card_sdiff_add_card_eq_card yl)
  rw [mul_add] at c d
  omega
end DoublePeeling
open Finset SimpleGraph
namespace DoublePeeling
variable {n a p q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W L Y S B : Finset (Fin n)}

def deficitOn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n)) (a : ℕ) :=
  ∑ y∈Y, (a-1-degIn G H y)

def mass (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n)) (a : ℕ) :=
  ∑ y∈Y, min (a-1) (degIn G H y)

theorem massDef (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n)) (a : ℕ) :
    mass G H Y a + deficitOn G H Y a = (a-1)*Y.card := by
  unfold mass deficitOn
  rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ _ => by omega

theorem massLost (s : W ⊆ H) (Y : Finset (Fin n)) (a : ℕ) :
    mass G H Y a ≤ mass G W Y a + edges G (H \ W) Y := by
  rw [flip]
  unfold mass edges
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => by have := degIn_sdiff_add G s y; omega

theorem budget {D : ℕ} (k : Kernel G H L W Y p q)
    (d : deficitOn G H L a ≤ D) :
    deficitOn G W Y a + (a-1)*(L \ Y).card ≤ D+p*(H \ W).card+q*(L \ Y).card := by
  have u := massLost (G:=G) k.wh L a
  have z : mass G W L a ≤ mass G W Y a + edges G W (L \ Y) := by
    rw [flip G W (L \ Y)]
    unfold mass edges
    rw [add_comm,← sum_sdiff k.yl (f:=fun y => min (a-1) (degIn G W y))]
    exact Nat.add_le_add_right (sum_le_sum fun _ _ => min_le_right _ _) _
  have h := congrArg (fun x => (a-1)*x) (card_sdiff_add_card_eq_card k.yl)
  rw [mul_add] at h
  have := massDef G H L a
  have := massDef G W Y a
  have := k.lost
  omega

theorem payShort (wh : W ⊆ H) (sl : S ⊆ L) (small : ∀ y∈S, degIn G H y ≤ a-1) :
    mass G (H \ W) L a + edges G W S ≤ (a-1)*L.card := by
  have h : edges G W S ≤ deficitOn G (H \ W) L a := by
    rw [flip]
    refine le_trans ?_ (sum_le_sum_of_subset (f:=fun y => a-1-degIn G (H \ W) y) sl)
    exact sum_le_sum fun y m => by have := small y m;have := degIn_sdiff_add G wh y;omega
  exact (Nat.add_le_add_left h _).trans (massDef G _ _ _).le

theorem lowerEdges {c : ℕ} (h : ∀ w∈W, c ≤ degIn G S w) : c*W.card ≤ edges G W S := by
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem splitRows {c : ℕ} (lo : ∀ w∈W, c ≤ degIn G S w)
    (hi : ∀ w∈B, a+2 ≤ degIn G S w) :
    c*(W \ B).card+(a+2)*(W ∩ B).card ≤ edges G W S := by
  have h := lowerEdges (W:=W \ B) fun w m => lo w (mem_sdiff.mp m).1
  have j := lowerEdges (W:=W ∩ B) fun w m => hi w (mem_inter.mp m).2
  refine (Nat.add_le_add h j).trans ?_
  unfold edges
  have e : W \ B = W \ (W ∩ B) := by ext;simp
  rw [e,sum_sdiff (show W ∩ B ⊆ W from inter_subset_left)]

theorem lostRows {c : ℕ} (k : Kernel G H S B Y p q) (wh : W ⊆ H)
    (lo : ∀ w∈W, c ≤ degIn G S w) :
    c*(W \ B).card ≤ p*(H \ B).card+q*(S \ Y).card := by
  have h := lowerEdges (W:=W \ B) fun w m => lo w (mem_sdiff.mp m).1
  have t : W \ B ⊆ H \ B := sdiff_subset_sdiff wh Subset.rfl
  exact h.trans ((sum_le_sum_of_subset (f:=degIn G S) t).trans ((Nat.le_add_right ..).trans k.lost))
end DoublePeeling
open Finset SimpleGraph
namespace DoublePeeling

theorem weightedRows {n a c : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H W S : Finset (Fin n)}
    (cage : ∀ w∈W, c ≤ ((G.neighborFinset w ∩ S).filter fun y =>
      degIn G (H \ W) w + degIn G W y ≤ a-1).card) :
    c * edges G W (H \ W) ≤ ∑ y∈S, degIn G W y * (a-1-degIn G W y) := by
  let D (y) := a-1-degIn G W y
  have row (w) (h : w∈W) :
      c * degIn G (H \ W) w ≤ ∑ y∈G.neighborFinset w ∩ S, D y := by
    have p := Nat.mul_le_mul_right (degIn G (H \ W) w) (cage w h)
    nth_rw 2 [← smul_eq_mul] at p
    rw [← sum_const] at p
    refine p.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset (f:=D) (filter_subset ..)))
    intro y m
    have := (mem_filter.mp m).2
    unfold D
    omega
  have cols : (∑ w∈W, ∑ y∈G.neighborFinset w ∩ S, D y) =
      ∑ y∈S, degIn G W y * D y := by
    have conv (w) : G.neighborFinset w ∩ S = S.filter (fun y => G.Adj w y) := by
      ext; simp [and_comm]
    simp_rw [conv,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter,sum_const,smul_eq_mul,show W.filter (fun w => G.Adj w y)=G.neighborFinset y ∩ W by
      ext; simp [SimpleGraph.adj_comm,and_comm]]
    rfl
  have b := (sum_le_sum row).trans cols.le
  rw [← Finset.mul_sum] at b
  exact b

theorem debtShort {n a c : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H W S : Finset (Fin n)} (_wh : W ⊆ H)
    (cage : ∀ w∈W, c ≤ ((G.neighborFinset w ∩ S).filter fun y =>
      degIn G (H \ W) w + degIn G W y ≤ a-1).card) :
    c * edges G W (H \ W) ≤ (a-2) * (∑ y∈S, (a-1-degIn G W y)) := by
  refine (weightedRows cage).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  by_cases p : degIn G W y ≤ a-2
  · exact Nat.mul_le_mul_right _ p
  rw [show a-1-degIn G W y=0 by omega]
  simp

theorem debtBound {n a c : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H W Y : Finset (Fin n)} (_wh : W ⊆ H) (yl : Y ⊆ Hᶜ)
    (cage : ∀ w∈W, c ≤ ((G.neighborFinset w ∩ Hᶜ).filter fun y =>
      degIn G (H \ W) w + degIn G W y ≤ a-1).card) :
    c * edges G W (H \ W) ≤ (a-2) * ((∑ y∈Y, (a-1-degIn G W y)) + edges G W (Hᶜ \ Y)) := by
  have b := weightedRows cage
  rw [← sum_sdiff yl] at b
  refine b.trans ?_
  rw [add_comm (∑ _∈Hᶜ \ Y, _),flip G W (Hᶜ \ Y),mul_add]
  unfold edges
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Nat.add_le_add <;> apply sum_le_sum <;> intro y _
  · by_cases p : degIn G W y ≤ a-2
    · exact Nat.mul_le_mul_right _ p
    rw [show a-1-degIn G W y=0 by omega]
    simp
  rw [mul_comm (degIn G W y)]
  by_cases p : degIn G W y=0
  · simp [p]
  exact Nat.mul_le_mul_right _ (by omega)
end DoublePeeling
namespace DoublePeeling

theorem squeeze {a p q r H x u e z d : ℕ}
    (lo : 2+r+p ≤ a) (k : 2*q+1 ≤ a)
    (zq : z ≤ q*u) (out : (a-2)*x+z ≤ e+p*x+q*u)
    (cost : (a-2-r)*e ≤ (a-2)*(d+z))
    (budget : d+(a-1)*u ≤ H+p*x+q*u) :
    (a-2-r-p)*x ≤ d+q*u ∧ d+q*u ≤ H+p*x := by
  have i := Nat.mul_le_mul_right u (show 2*q ≤ a-1 by omega)
  rw [mul_assoc] at i
  have j := Nat.mul_le_mul_left (a-2-r) out
  have aux : (a-2)*((a-2-r-p)*x) ≤ (a-2)*(d+q*u) := by
    have h := Nat.sub_add_cancel (show r ≤ a-2 by omega)
    have l := Nat.sub_add_cancel (show p ≤ a-2-r by omega)
    have s := congrArg (fun v => v*((a-2-r)*x)) h
    have t := congrArg (fun v => v*((a-2)*x)) l
    have v := congrArg (fun w => w*(q*u)) h
    have w := congrArg (fun w => w*z) h
    have y := congrArg (fun w => w*(p*x)) h
    nlinarith only [s,t,v,w,y,j,cost,Nat.mul_le_mul_left r zq,Nat.zero_le (r*(p*x))]
  by_cases h : a=2
  · simp [h];omega
  exact ⟨Nat.le_of_mul_le_mul_left aux (by omega),by omega⟩

set_option maxHeartbeats 1200000 in
theorem clash {a r H x b v D σ : ℕ}
    (hp : 0 < H) (hr : r ≤ 2) (lo : 13+3*r ≤ a)
    (cx : (a-2-r-(3+r))*x ≤ D) (dx : D ≤ H+(3+r)*x)
    (ds : D ≤ σ)
    (row : (a-2-r)*b ≤ (3+r)*b+(5+r)*v)
    (col : (a-1)*v ≤ σ+(3+r)*b+(5+r)*v)
    (cov : 3*H+σ ≤ (a+2)*x+(4+r)*b)
    (edge : r=2 → a=19 → 21*x ≤ 2*D) : False := by
  have t := Nat.mul_le_mul_right x (show 8+r ≤ a-2-r-(3+r) by omega)
  have f := Nat.mul_le_mul_right b (show 11+2*r ≤ a-2-r by omega)
  have g := Nat.mul_le_mul_right v (show 12+3*r ≤ a-1 by omega)
  have l : (a+2)*x = (a-2-r-(3+r))*x + (7+2*r)*x := by rw [← add_mul];congr 1;omega
  rw [l] at cov
  have R : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases R with rfl|rfl|rfl
  · norm_num at *; omega
  · norm_num at *; omega
  by_cases y : a=19
  · have := edge rfl y
    subst a
    norm_num at *
    omega
  have t' := Nat.mul_le_mul_right x (show 11 ≤ a-2-2-(3+2) by omega)
  have f' := Nat.mul_le_mul_right b (show 16 ≤ a-2-2 by omega)
  have g' := Nat.mul_le_mul_right v (show 19 ≤ a-1 by omega)
  norm_num at *
  omega
end DoublePeeling
open Finset SimpleGraph
namespace DoublePeeling
variable {n a r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W L Y S B : Finset (Fin n)}

theorem massLeEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n)) (a : ℕ) :
    mass G H Y a ≤ edges G H Y := by
  rw [flip]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem relative (wh : W ⊆ H) (sl : S ⊆ Hᶜ) (med : Hᶜ.card ≤ H.card)
    (small : ∀ y∈S, degIn G H y ≤ a-1) :
    deficitOn G W S a ≤ (a-1)*H.card-edges G W S ∧
    deficitOn G W Hᶜ a ≤ (a-1)*H.card-edges G W S ∧
    edges G W S ≤ (a-1)*H.card := by
  have h : edges G W S ≤ mass G W Hᶜ a := by
    rw [flip]
    refine le_trans ?_ (sum_le_sum_of_subset (f:=fun y => min (a-1) (degIn G W y)) sl)
    exact sum_le_sum fun y m => le_min ((degIn_mono G wh y).trans (small _ m)) le_rfl
  have t := (massDef G W Hᶜ a).le.trans (Nat.mul_le_mul_left _ med)
  have d : deficitOn G W S a ≤ deficitOn G W Hᶜ a := sum_le_sum_of_subset sl
  omega

theorem gainBound (k : Kernel G H Hᶜ W Y (3+r) (5+r)) (lo : 13+3*r ≤ a) :
    deficitOn G W Y a + (5+r)*(Hᶜ \ Y).card ≤ deficitOn G W Hᶜ a := by
  have t := (massDef G W (Hᶜ \ Y) a)
  have z := (massLeEdges G W (Hᶜ \ Y) a).trans
    (show edges G W (Hᶜ \ Y) ≤ (5+r)*(Hᶜ \ Y).card from by
      rw [flip,mul_comm,← smul_eq_mul,← sum_const]
      exact sum_le_sum k.other)
  have h := Nat.mul_le_mul_right (Hᶜ \ Y).card (show 5+r+(5+r) ≤ a-1 by omega)
  rw [add_mul] at h
  unfold deficitOn at *
  rw [← sum_sdiff k.yl (f:=fun y => a-1-degIn G W y)]
  omega

theorem coverage {h x w b j σ m : ℕ} (xw : x+w=h) (bj : b+j=w)
    (amt : m+σ=(a-1)*h) (row : (a-2-r)*b+(a+2)*j ≤ m) (lo : 2+r ≤ a) :
    3*h+σ ≤ (a+2)*x+(4+r)*b := by
  have t := congrArg (fun y => (a+2)*y) xw
  have u := congrArg (fun y => (a+2)*y) bj
  have e : a-2-r+(4+r) = a+2 := by omega
  have f : a-1+3=a+2 := by omega
  have k := congrArg (fun y => y*b) e
  have l := congrArg (fun y => y*h) f
  rw [mul_add] at t u
  rw [add_mul] at k l
  omega

set_option maxHeartbeats 1600000 in
theorem doublePeel (hp : 0 < H.card) (med : Hᶜ.card ≤ H.card)
    (hr : r ≤ 2) (lo : 13+3*r ≤ a) (sl : S ⊆ Hᶜ) (small : ∀ y∈S, degIn G H y ≤ a-1)
    (cl : ∀ X ⊆ H, (a-2)*X.card ≤ mass G X Hᶜ a + edges G X (H \ X))
    (df : deficitOn G H Hᶜ a ≤ H.card)
    (cage : ∀ W Y, Kernel G H Hᶜ W Y (3+r) (5+r) →
      ∀ w∈W, a-2-r ≤ ((G.neighborFinset w ∩ S).filter fun y =>
        degIn G (H \ W) w + degIn G W y ≤ a-1).card)
    (rows : ∀ W ⊆ H, ∀ B Y, Kernel G W S B Y (3+r) (5+r) →
      ∀ w∈B, a+2 ≤ degIn G S w) : False := by
  obtain ⟨W,Y,k⟩ := peel G H Hᶜ (3+r) (5+r)
  have u := cage W Y k
  have uc : ∀ w∈W, a-2-r ≤ ((G.neighborFinset w ∩ Hᶜ).filter fun y =>
      degIn G (H \ W) w + degIn G W y ≤ a-1).card := by
    intro w m
    refine (u w m).trans (card_le_card ?_)
    exact filter_subset_filter _ (inter_subset_inter Subset.rfl sl)
  have fee := debtBound k.wh k.yl uc
  have v := cl (H \ W) sdiff_subset
  rw [show H \ (H \ W) = W by ext x; have l : x∈W → x∈H := fun m => k.wh m;simp only [mem_sdiff];tauto,
      flip G (H \ W) W] at v
  have z : edges G W (Hᶜ \ Y) ≤ (5+r)*(Hᶜ \ Y).card := by
    rw [flip,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum k.other
  have out : (a-2)*(H \ W).card + edges G W (Hᶜ \ Y) ≤
      edges G W (H \ W) + (3+r)*(H \ W).card + (5+r)*(Hᶜ \ Y).card := by
    have := k.lost
    have := massLeEdges G (H \ W) Hᶜ a
    omega
  have bud := budget k df
  obtain ⟨cx,dx⟩ := squeeze (a:=a) (r:=r) (p:=3+r) (q:=5+r) (d:=deficitOn G W Y a)
    (by omega) (by omega) z out fee bud
  obtain ⟨B,V,j⟩ := peel G W S (3+r) (5+r)
  obtain ⟨ds,dt,em⟩ := relative k.wh sl med small
  let σ := (a-1)*H.card-edges G W S
  have low : ∀ w∈W, a-2-r ≤ degIn G S w :=
    fun w m => (u w m).trans (card_le_card (filter_subset ..))
  have row := lostRows j Subset.rfl low
  have bc := budget j ds
  have col : (a-1)*(S \ V).card ≤ σ+(3+r)*(W \ B).card+(5+r)*(S \ V).card := by
    unfold σ
    omega
  have cv := coverage (card_sdiff_add_card_eq_card k.wh) (card_sdiff_add_card_inter W B)
    (Nat.add_sub_of_le em) (splitRows low (rows W k.wh B V j)) (by omega)
  apply clash hp hr lo cx dx ((gainBound k lo).trans dt) row col cv
  intro e l
  subst r a
  change (19-2-2)*_ ≤ (19-2)*(deficitOn G W Y 19+_) at fee
  norm_num at z out fee ⊢
  omega
end DoublePeeling
open Finset SimpleGraph
namespace DoublePeeling
variable {n p q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {X Y : Finset (Fin n)}

theorem precise (none : ∀ W ⊆ X, ∀ V ⊆ Y, W.Nonempty →
    (∀ x∈W, p+1 ≤ degIn G V x) → (∀ y∈V, q+1 ≤ degIn G W y) → False) :
    (∑ y∈Y, (degIn G X y-q)) ≤ p*(X.card-q) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases s : X.card ≤ q
    · have z : (∑ y∈Y, (degIn G X y-q)) = 0 := by
        apply sum_eq_zero
        intro y _
        exact Nat.sub_eq_zero_of_le ((card_le_card inter_subset_right).trans s)
      omega
    let V := Y.filter fun y => q+1 ≤ degIn G X y
    obtain ⟨x,xm,h⟩ : ∃ x∈X, degIn G V x ≤ p := by
      by_contra! bad
      exact none X Subset.rfl V (filter_subset ..) (card_pos.mp (by omega))
        bad fun y m => (mem_filter.mp m).2
    have u := ih (X.erase x) (erase_ssubset xm)
      (fun W w => none W (w.trans (erase_subset ..)))
    have j : (∑ y∈Y, (degIn G X y-q)) ≤
        (∑ y∈Y, (degIn G (X.erase x) y-q)) + degIn G V x := by
      rw [show degIn G V x = (Y.filter fun y => G.Adj y x ∧ q+1 ≤ degIn G X y).card by
        unfold degIn;congr 1;ext;simp [V,G.adj_comm];tauto,card_filter,← sum_add_distrib]
      apply sum_le_sum
      intro y _
      have t := degIn_sdiff_add G (singleton_subset_iff.mpr xm) y
      rw [sdiff_singleton_eq_erase] at t
      have e : degIn G {x} y = if G.Adj y x then 1 else 0 := by
        rw [degIn_eq_filter,filter_singleton];split <;> simp
      rw [e] at t
      by_cases b : G.Adj y x
      · simp only [b,if_true,true_and] at t ⊢
        split <;> omega
      simp only [b,if_false,false_and] at t ⊢
      omega
    have t := card_erase_add_one xm
    rw [show X.card-q=(X.erase x).card-q+1 by omega,mul_add,mul_one]
    exact j.trans (Nat.add_le_add u h)

theorem preciseEdges (none : ∀ W ⊆ X, ∀ V ⊆ Y, W.Nonempty →
    (∀ x∈W, p+1 ≤ degIn G V x) → (∀ y∈V, q+1 ≤ degIn G W y) → False) :
    (∑ y∈Y, degIn G X y) ≤ p*(X.card-q)+q*Y.card := by
  refine le_trans ?_ (Nat.add_le_add_right (precise none) (q*Y.card))
  rw [mul_comm q,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun _ _ => by omega

end DoublePeeling
