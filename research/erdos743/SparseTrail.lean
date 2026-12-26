import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# Gap filling and sparse extra deletions along adaptive paths

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, December 2026.
For the bounded-degree packing reduction by @science-prince, R2.H3.R2.H1.
This is a local extension and conditional trajectory theorem only.

Given finite lists, closeGaps assigns distinct labels with uniform marginals.
The previous sample may already include other random choices. Each new
label joins one fixed and one random endpoint. Frame.trajectory controls
cumulative extra degree at every vertex and every prefix on one path.
It allows a separate nonnegative potential with nonpositive conditional
drift on protected histories. Frame.surcharge bounds changes of statistics.
Neither the graph-specific lists nor global legal transitions are assumed
to follow automatically from the tree packing conjecture.
-/
namespace GapTrail743
open Finset
open scoped Classical
noncomputable section
namespace Common743
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {Ω V S I : Type} [Fintype Ω]
def bit (R : Type*) [Zero R] [One R] (A : Prop) : R := if A then 1 else 0
def mass (p : Ω → R) (A : Ω → Prop) := ∑ w, p w * bit R (A w)

theorem mono (p : Ω → R) (nn : ∀ w, 0 ≤ p w) {A B : Ω → Prop}
    (h : ∀ w, 0 < p w → A w → B w) : mass p A ≤ mass p B := by
  apply sum_le_sum
  intro w _
  rcases (nn w).eq_or_lt with z | z
  · simp [←z]
  apply mul_le_mul_of_nonneg_left _ z.le
  by_cases ha : A w
  · simp [bit,ha,h w z ha]
  simp only [bit, if_neg ha]
  split <;> simp

theorem either (p : Ω → R) (nn : ∀ w, 0 ≤ p w) (A B : Ω → Prop) :
    mass p (fun w => A w ∨ B w) ≤ mass p A + mass p B := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (nn w)
  by_cases a : A w <;> by_cases b : B w <;> simp [bit,a,b]

theorem rows {J : Type} (p : Ω → R) (nn : ∀ w, 0 ≤ p w) (t : Finset J)
    (A : J → Ω → Prop) (r : R) (price : ∀ j ∈ t, mass p (A j) ≤ r) :
    mass p (fun w => ∃ j ∈ t, A j w) ≤ (t.card:R)*r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mass, bit]
  | @insert j s hj ih =>
    simp only [exists_mem_insert, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [add_comm]
    exact (either p nn (A j) _).trans (add_le_add (price j (mem_insert_self ..))
      (ih fun i hi => price i (mem_insert_of_mem hi)))

end Common743
end
open Finset Equiv
open scoped Classical
noncomputable section
namespace FP53
variable {V : Type} [Fintype V] [DecidableEq V]
def hit (P : Prop) : ℝ := if P then 1 else 0
def supp (p : V → V → ℝ) := univ.filter (fun e : V × V => 0 < p e.1 e.2)

theorem peel [Nonempty V] (p : V → V → ℝ) (s : ℝ)
    (nn : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = s)
    (col : ∀ j, ∑ i, p i j = s) :
    ∃ w : Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = s ∧
      ∀ i j, ∑ σ, w σ * hit (σ i = j) = p i j := by
  by_cases z : s ≤ 0
  · have e (i j : V) : p i j = 0 :=
      le_antisymm ((single_le_sum (f := p i) (fun x _ => nn i x) (mem_univ j)).trans
        ((row i).le.trans z)) (nn i j)
    have hs := row (Classical.arbitrary V)
    simp only [e,sum_const_zero] at hs
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp [← hs],by simp [e]⟩
  have pos := lt_of_not_ge z
  let L i := univ.filter fun j => 0 < p i j
  have hall (A : Finset V) : A.card ≤ (A.biUnion L).card := by
    let B := A.biUnion L
    have r (i) (hi : i ∈ A) : ∑ j ∈ B, p i j = s := by
      refine (sum_subset (subset_univ B) ?_).trans (row i)
      intro j _ hj
      exact (nn i j).eq_or_lt.resolve_right (fun h =>
        hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) |>.symm
    have h : (A.card:ℝ)*s ≤ (B.card:ℝ)*s := by
      calc
        _ = ∑ i ∈ A, ∑ j ∈ B, p i j := by rw [sum_congr rfl r,sum_const,nsmul_eq_mul]
        _ ≤ ∑ j ∈ B, ∑ i, p i j := by
          rw [sum_comm]
          exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ A)
            (fun i _ _ => nn i j)
        _ = _ := by simp [col]
    exact_mod_cast (le_of_mul_le_mul_right h pos)
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let e : Perm V := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hf,rfl⟩)
  obtain ⟨x,_,xm⟩ := exists_min_image univ (fun i => p i (e i)) univ_nonempty
  let a := p x (e x)
  have ha : 0 < a := (mem_filter.mp (hf' x)).2
  let q i j := p i j - a * hit (e i = j)
  have qn (i j) : 0 ≤ q i j := by
    by_cases b : e i = j
    · simpa [q,hit,← b,sub_nonneg] using xm i (mem_univ _)
    simp [q,hit,b,nn]
  have qr (i) : ∑ j, q i j = s-a := by simp [q,hit,sum_sub_distrib,row]
  have qc (j) : ∑ i, q i j = s-a := by
    have h : ∑ i, hit (e i = j) = 1 := by
      rw [Equiv.sum_comp e (fun k => hit (k = j))]
      rw [sum_eq_single j]
      · simp [hit]
      · exact fun k _ h => by simp [hit,h]
      · simp
    simp only [q,sum_sub_distrib,col,← mul_sum,h,mul_one]
  have lt : (supp q).card < (supp p).card := by
    apply card_lt_card
    constructor
    · intro b hb
      refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hb).2 ?_⟩
      apply sub_le_self
      unfold hit
      split <;> simp [ha.le]
    · intro h
      have k := (mem_filter.mp (h (show (x,e x) ∈ supp p from
        mem_filter.mpr ⟨mem_univ _,ha⟩))).2
      simp [q,a,hit] at k
  obtain ⟨w,wn,wt,we⟩ := peel q (s-a) qn qr qc
  refine ⟨fun σ => w σ + if σ = e then a else 0, ?_, ?_, ?_⟩
  · intro σ
    exact add_nonneg (wn σ) (by split <;> simp [ha.le])
  · simp [sum_add_distrib,wt]
  · intro i j
    simp [add_mul,sum_add_distrib,we,ite_mul,q]
termination_by (supp p).card

lemma sumDiv {I : Type} (s : Finset I) (f : I → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i)/c = ∑ i ∈ s, f i / c := by simp only [div_eq_mul_inv,sum_mul]

lemma hits {X : Type} (W : Finset X) (p : X → Prop) :
    ∑ x ∈ W, hit (p x) = (W.filter p).card := by simp [hit,sum_boole]


/- CENT07, pad and assign, with the finite Hall proof above. -/
theorem pad (S : Finset V) (small : S.card < Fintype.card V)
    (p : V → V → ℝ) (pn : ∀ i ∈ S, ∀ z, 0 ≤ p i z)
    (row : ∀ i ∈ S, ∑ z, p i z = 1)
    (col : ∀ z, ∑ i ∈ S, p i z ≤ 1) :
    ∃ w : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      (∀ i ∈ S, ∀ z, ∑ σ, w σ * hit (σ i = z) = p i z) ∧
      ∀ σ, 0 < w σ → ∀ i ∈ S, 0 < p i (σ i) := by
  let r z := 1 - ∑ i ∈ S, p i z
  let m : ℝ := Sᶜ.card
  have mp : 0 < m := by
    unfold m; rw [card_compl];exact_mod_cast Nat.sub_pos_of_lt small
  have total : ∑ z, r z = m := by
    unfold r m
    rw [sum_sub_distrib,sum_comm (s := univ) (t := S),sum_congr rfl row,card_compl,Nat.cast_sub small.le]
    simp
  let M : V → V → ℝ := fun i z => if i ∈ S then p i z else r z / m
  have h : (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ (∀ j, ∑ i, M i j = 1) := by
    refine ⟨?_,?_,?_⟩
    · intro i z
      simp only [M]
      split
      · exact pn i (by assumption) z
      · exact div_nonneg (sub_nonneg.mpr (col z)) mp.le
    · intro i
      by_cases hi : i ∈ S
      · simpa [M,hi] using row i hi
      · simp [M,hi,← sumDiv,total,mp.ne']
    · intro z
      rw [← sum_add_sum_compl S (fun i => M i z)]
      have ha (i) (hi : i ∈ S) : M i z = p i z := if_pos hi
      have hb (i) (hi : i ∈ Sᶜ) : M i z = r z / m := if_neg (mem_compl.mp hi)
      rw [sum_congr rfl ha,sum_congr rfl hb,sum_const,nsmul_eq_mul,
        show (↑Sᶜ.card:ℝ) = m from rfl,mul_div_cancel₀ _ mp.ne']
      unfold r
      ring
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt small)
  obtain ⟨w,wn,wt,hw⟩ := peel M 1 h.1 h.2.1 h.2.2
  have exactRow (i) (hi : i ∈ S) (z) : ∑ σ, w σ * hit (σ i = z) = p i z :=
    (hw i z).trans (if_pos hi)
  refine ⟨w,wn,wt,exactRow,?_⟩
  intro σ hs i hi
  rw [← exactRow i hi]
  apply lt_of_lt_of_le _ (single_le_sum (f := fun τ => w τ * hit (τ i = σ i))
    (fun τ _ => mul_nonneg (wn τ) (by unfold hit;split <;> norm_num)) (mem_univ σ))
  simpa [hit] using hs

theorem assign (S : Finset V) (small : S.card < Fintype.card V)
    (L : V → Finset V) (D : ℕ) (pos : 0 < D) (lo : ∀ i ∈ S, D ≤ (L i).card)
    (hi : ∀ z, (S.filter fun i => z ∈ L i).card ≤ D) :
    ∃ w : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      (∀ i ∈ S, ∀ z, ∑ σ, w σ * hit (σ i = z) = hit (z ∈ L i)/(L i).card) ∧
      ∀ σ, 0 < w σ → ∀ i ∈ S, σ i ∈ L i := by
  let p (i z : V) := hit (z ∈ L i)/(L i).card
  have hp (i) (hi : i ∈ S) : (0:ℝ) < (L i).card := by exact_mod_cast pos.trans_le (lo i hi)
  have row (i) (hi : i ∈ S) : ∑ z, p i z = 1 := by
    simp [p,← sumDiv,hits,(hp i hi).ne']
  have col (z) : ∑ i ∈ S, p i z ≤ 1 := by
    have pd : (0:ℝ) < D := by exact_mod_cast pos
    calc
      _ ≤ ∑ i ∈ S, hit (z ∈ L i)/D := by
        apply sum_le_sum
        intro i h
        exact div_le_div_of_nonneg_left (by unfold hit; split <;> norm_num) pd
          (by exact_mod_cast lo i h)
      _ ≤ 1 := by
        rw [← sumDiv,hits,div_le_iff₀ pd,one_mul]
        exact_mod_cast (show _ ≤ D from (by convert hi z using 2; ext; simp))
  obtain ⟨w,wn,wt,eq,ok⟩ := pad S small p (by
    intro i _ z; unfold p hit;split <;> positivity) row col
  refine ⟨w,wn,wt,eq,?_⟩
  intro σ hs i h
  by_contra bad
  have := ok σ hs i h
  simp [p,hit,bad] at this


end FP53

end

open Finset Equiv
open scoped Classical
noncomputable section
namespace FP53
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J]

theorem liftRows (e : J → V) (inj : Function.Injective e)
    (small : Fintype.card J < Fintype.card V)
    (L : J → Finset V) (D : ℕ) (pos : 0 < D) (lo : ∀ i, D ≤ (L i).card)
    (hi : ∀ y, (univ.filter fun i => y ∈ L i).card ≤ D) :
    ∃ w : Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      (∀ i y, ∑ σ, w σ * hit (σ (e i) = y) = hit (y ∈ L i)/(L i).card) ∧
      ∀ σ, 0 < w σ → ∀ i, σ (e i) ∈ L i := by
  let S := univ.image e
  let W := Function.extend e L fun _ => ∅
  have h (i) : W (e i) = L i := inj.extend_apply _ _ _
  have a : S.card < Fintype.card V := by rwa [show S = _ from rfl,card_image_of_injective _ inj,card_univ]
  have b (x) (hx : x ∈ S) : D ≤ (W x).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [h]; exact lo i
  have c (y) : (S.filter fun x => y ∈ W x).card ≤ D := by
    unfold S
    rw [filter_image,card_image_of_injective _ inj]
    simpa only [h] using hi y
  obtain ⟨w,wn,wt,eq,ok⟩ := assign S a W D pos b c
  have u (i) : e i ∈ S := mem_image_of_mem _ (mem_univ _)
  exact ⟨w,wn,wt,fun i y => by simpa only [h] using eq _ (u i) y,
    fun σ hs i => by simpa only [h] using ok σ hs _ (u i)⟩


end FP53
end
namespace FP53
open Finset
open scoped Classical
noncomputable section
variable {V : Type}
def price (L : Finset V) (y : V) := hit (y ∈ L) / L.card
theorem price_le (B : Finset V) (D : ℕ) (pos : 0 < D) (lo : D ≤ B.card) (y : V) :
    price B y ≤ 1/(D:ℝ) := by
  unfold price hit
  split
  · exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast pos) (by exact_mod_cast lo)
  simp

end
end FP53
open Finset Equiv Common743
open scoped Classical
noncomputable section
namespace FP53
variable {V J Ω : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype Ω]

def addGap (P : Ω → ℝ) (R : Ω → Perm V → ℝ) (w : Ω × Perm V) := P w.1 * R w.1 w.2

structure Gap (P : Ω → ℝ) (e : J → V) (L : Ω → J → Finset V)
    (R : Ω → Perm V → ℝ) : Prop where
  low : ∀ w, 0 ≤ P w
  prob : ∑ w, P w = 1
  inj : Function.Injective e
  run : ∀ w, 0 < P w → (∀ σ, 0 ≤ R w σ) ∧ ∑ σ, R w σ = 1 ∧
    (∀ j y, ∑ σ, R w σ * hit (σ (e j) = y) = price (L w j) y) ∧
    ∀ σ, 0 < R w σ → ∀ j, σ (e j) ∈ L w j

variable {P : Ω → ℝ} {R : Ω → Perm V → ℝ} {L : Ω → J → Finset V} {e : J → V}

theorem closeGaps (nn : ∀ w, 0 ≤ P w) (norm : ∑ w, P w = 1)
    (inj : Function.Injective e) (small : Fintype.card J < Fintype.card V)
    (D : ℕ) (pos : 0 < D) (few : Fintype.card J ≤ D)
    (floorW : ∀ w, 0 < P w → ∀ j, D ≤ (L w j).card) :
    ∃ R, Gap P e L R := by
  have ex (w) : ∃ v : Perm V → ℝ, 0 < P w →
      (∀ σ, 0 ≤ v σ) ∧ ∑ σ, v σ = 1 ∧
      (∀ j y, ∑ σ, v σ * hit (σ (e j) = y) = price (L w j) y) ∧
      ∀ σ, 0 < v σ → ∀ j, σ (e j) ∈ L w j := by
    by_cases b : 0 < P w
    · obtain ⟨v,h⟩ := liftRows _ inj small _ _ pos (floorW w b)
        (fun _ => (card_le_univ _).trans few)
      exact ⟨v,fun _ => h⟩
    exact ⟨fun _ => 0,fun h => (b h).elim⟩
  choose v h using ex
  exact ⟨v,nn,norm,inj,h⟩

variable (H : Gap P e L R)
include H

omit [Fintype J] in
theorem Gap.keep (f : Ω → ℝ) : ∑ w, addGap P R w * f w.1 = ∑ w, P w * f w := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rcases (H.low a).eq_or_lt with z|z
  · simp [addGap,← z]
  simp only [addGap,← sum_mul,← mul_sum,(H.run a z).2.1,mul_one]

omit [Fintype J] in
theorem Gap.valid :
    (∀ w, 0 ≤ addGap P R w) ∧ (∑ w, addGap P R w = 1) ∧
      ∀ w, 0 < addGap P R w → 0 < P w.1 ∧ Function.Injective (w.2 ∘ e) ∧
        ∀ j, w.2 (e j) ∈ L w.1 j := by
  refine ⟨fun w => ?_,?_,fun w hw => ?_⟩
  · rcases (H.low w.1).eq_or_lt with b|b
    · simp [addGap,← b]
    exact mul_nonneg b.le ((H.run _ b).1 _)
  · simpa only [mul_one,H.prob] using H.keep (fun _ => 1)
  have b := (H.low w.1).lt_of_ne fun z => by simp [addGap,← z] at hw
  exact ⟨b,w.2.injective.comp H.inj,(H.run _ b).2.2.2 _ (pos_of_mul_pos_right hw b.le)⟩

theorem Gap.hazard (D : ℕ) (pos : 0 < D)
    (floorW : ∀ w, 0 < P w → ∀ j, D ≤ (L w j).card)
    (C : J → Ω → Prop) (y : V) (u : ℝ)
    (old : ∀ j, mass P (C j) ≤ u) :
    mass (addGap P R) (fun w => ∃ j, C j w.1 ∧ w.2 (e j) = y) ≤
      Fintype.card J * (u*(1/D)) := by
  have per (j : J) : mass (addGap P R) (fun w => C j w.1 ∧ w.2 (e j) = y) ≤ u*(1/D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (old j) (by positivity : 0 ≤ 1/(D:ℝ)))
    unfold mass
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_le_sum fun a _ => ?_
    rcases (H.low a).eq_or_lt with z|z
    · simp [addGap,← z]
    by_cases h : C j a
    · have x := (H.run a z).2.2.1 j y
      simp only [addGap,h,true_and,mul_assoc,← mul_sum]
      rw [show Common743.bit ℝ True = 1 by simp [Common743.bit],one_mul]
      exact mul_le_mul_of_nonneg_left (x.le.trans (price_le _ _ pos (floorW a z j) y)) z.le
    simp [Common743.bit,h]
  simpa only [mem_univ,true_and,card_univ] using
    rows _ H.valid.1 univ (fun j w => C j w.1 ∧ w.2 (e j) = y) _ (fun j _ => per j)

end FP53


end
section

/- Adaptive sparse touches on the same path as a protected process.
   Rafael Jerônimo de Lima e Silva (@rafajero) and Codex. The selection
   argument adapts FP53.weightedStep and FP53.stopped. -/
open Finset
open scoped Classical
noncomputable section
namespace Sparse743

variable {V Ω : Type} [Fintype V] [Fintype Ω]

def mark (E : Prop) : ℕ := if E then 1 else 0
def charge (P : Ω → ℝ) (E : Ω → Prop) := ∑ w, P w * (mark (E w) : ℝ)
def purse (Z B : ℝ) (c : V → ℕ) := B * Z + ∑ z, (2:ℝ)^(c z)

omit [Fintype V] in
theorem double (P : Ω → ℝ) (one : ∑ w, P w = 1) (E : Ω → Prop) (m : ℕ) :
    ∑ w, P w * (2:ℝ)^(m+mark (E w)) = (1+charge P E)*2^m := by
  have h (w) : P w * (2:ℝ)^(m+mark (E w)) =
      (P w + P w*(mark (E w):ℝ))*2^m := by
    by_cases b : E w
    · simp only [mark,if_pos b,pow_succ,Nat.cast_one]; ring
    simp [mark,b]
  rw [sum_congr rfl (fun w _ => h w),← sum_mul,sum_add_distrib,one,charge]

theorem balance (P : Ω → ℝ) (nn : ∀ w, 0 ≤ P w) (one : ∑ w, P w = 1)
    (Z B r : ℝ) (hb : 0 ≤ B) (hr : 0 ≤ r) (Y : Ω → ℝ)
    (zstep : ∑ w, P w * Y w ≤ Z) (c : V → ℕ) (E : V → Ω → Prop)
    (rare : ∀ z, charge P (E z) ≤ r) :
    ∃ w, 0 < P w ∧ purse (Y w) (B*(1+r)) (fun z => c z + mark (E z w)) ≤
      (1+r)*purse Z B c := by
  let F w := purse (Y w) (B*(1+r)) (fun z => c z + mark (E z w))
  have av : ∑ w, P w * F w ≤ (1+r)*purse Z B c := by
    simp only [F,purse,mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm (f := fun w z => P w * (2:ℝ) ^ (c z + mark (E z w)))]
    apply add_le_add
    · calc
        _ = B*(1+r)*(∑ w, P w*Y w) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ B*(1+r)*Z := mul_le_mul_of_nonneg_left zstep (by positivity)
        _ = _ := by ring
    · apply sum_le_sum
      intro z _
      rw [double P one (E z)]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (rare z)) (by positivity)
  have ex : ∃ w, 0 < P w := by
    by_contra! h
    have a : ∑ w, P w ≤ 0 := sum_nonpos (fun w _ => h w)
    linarith
  obtain ⟨u,hu⟩ := ex
  by_contra! bad
  let C := (1+r)*purse Z B c
  have lt : ∑ w, P w * C < ∑ w, P w * F w := by
    refine sum_lt_sum (fun w _ => ?_) ⟨u,mem_univ _,mul_lt_mul_of_pos_left (bad u hu) hu⟩
    rcases (nn w).eq_or_lt with t|t
    · simp [← t]
    exact mul_le_mul_of_nonneg_left (bad w t).le t.le
  rw [← sum_mul,one,one_mul] at lt
  exact lt.not_ge av

theorem protect (Z B M : ℝ) (c : V → ℕ) (hp : 0 < B) (hz : 0 ≤ Z)
    (h : purse Z B c ≤ B*M) :
    Z ≤ M ∧ ∀ z, (2:ℝ)^c z ≤ B*M := by
  have nn (z : V) (_ : z ∈ univ) : (0:ℝ) ≤ 2^c z := by positivity
  constructor
  · exact le_of_mul_le_mul_left ((le_add_of_nonneg_right (sum_nonneg nn)).trans h) hp
  intro z
  exact ((single_le_sum nn (mem_univ z)).trans (le_add_of_nonneg_left
    (mul_nonneg hp.le hz))).trans h

def reserve (r : ℕ → ℝ) (t : ℕ) := ∏ j ∈ range t, (1+r j)

/-- A path with sparse touches and an additional protected nonnegative potential.
The one-step assumptions only have to hold on protected histories. -/
theorem path {A : Type} (X : ℕ → A → Type) [∀ t a, Fintype (X t a)]
    (P : ∀ t a, X t a → ℝ) (go : ∀ t a, X t a → A)
    (E : ∀ t a, V → X t a → Prop) (fixed : ℕ → A → V → Prop)
    (cost : ℕ → A → V → ℕ) (legal : ℕ → A → Prop) (start : A)
    (Z : ℕ → A → ℝ) (M : ℝ) (K : ℕ) (r : ℕ → ℝ)
    (init : legal 0 start) (zero : ∀ z, cost 0 start z = 0)
    (base : Z 0 start + Fintype.card V ≤ M)
    (nz : ∀ t a, legal t a → 0 ≤ Z t a) (nr : ∀ t, 0 ≤ r t)
    (N : ℕ) (step : ∀ t < N, ∀ a, legal t a → Z t a ≤ M →
      (∀ w, 0 ≤ P t a w) ∧ (∑ w, P t a w = 1) ∧
      (∑ w, P t a w * Z (t+1) (go t a w) ≤ Z t a) ∧
      (∀ z, charge (P t a) (E t a z) ≤ r t) ∧
      ∀ w, 0 < P t a w → legal (t+1) (go t a w) ∧
        ∀ z, cost (t+1) (go t a w) z ≤ cost t a z +
          K * (mark (fixed t a z) + mark (E t a z w))) :
    ∃ (f : ℕ → A) (c : ℕ → V → ℕ), f 0 = start ∧ (∀ z, c 0 z = 0) ∧
      (∀ t < N, ∃ w, 0 < P t (f t) w ∧ f (t+1) = go t (f t) w ∧
        ∀ z, c (t+1) z = c t z + mark (E t (f t) z w)) ∧
      ∀ t ≤ N, legal t (f t) ∧ Z t (f t) ≤ M ∧ ∀ z, (2:ℝ)^(c t z) ≤ reserve r t * M ∧
        cost t (f t) z ≤ K*((∑ j ∈ range t, mark (fixed j (f j) z)) + c t z) := by
  have pos (t) : 0 < reserve r t :=
    prod_pos (fun j _ => add_pos_of_pos_of_nonneg one_pos (nr j))
  suffices ∃ (f : ℕ → A) (c : ℕ → V → ℕ), f 0 = start ∧ (∀ z, c 0 z = 0) ∧
      (∀ t < N, ∃ w, 0 < P t (f t) w ∧ f (t+1) = go t (f t) w ∧
        ∀ z, c (t+1) z = c t z + mark (E t (f t) z w)) ∧
      ∀ t ≤ N, legal t (f t) ∧ purse (Z t (f t)) (reserve r t) (c t) ≤ reserve r t * M ∧
        ∀ z, cost t (f t) z ≤ K*((∑ j ∈ range t, mark (fixed j (f j) z)) + c t z) by
    obtain ⟨f,c,hf,hc,steps,ok⟩ := this
    refine ⟨f,c,hf,hc,steps,fun t ht => ?_⟩
    obtain ⟨l,h,b⟩ := ok t ht
    have h' := protect _ _ _ _ (pos t) (nz _ _ l) h
    exact ⟨l,h'.1,fun z => ⟨h'.2 z,b z⟩⟩
  induction N with
  | zero =>
    refine ⟨fun _ => start,fun _ _ => 0,rfl,fun _ => rfl,by simp,fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    exact ⟨init,by simpa [purse,reserve] using base,fun z => by simp [zero]⟩
  | succ n ih =>
    obtain ⟨f,c,hf,hc,steps,ok⟩ := ih (fun t ht => step t (by omega))
    obtain ⟨l,h,b⟩ := ok n le_rfl
    obtain ⟨nn,one,drift,rare,legal'⟩ :=
      step n (by omega) _ l (protect _ _ _ _ (pos n) (nz _ _ l) h).1
    obtain ⟨w,pw,win⟩ := balance _ nn one _ _ _ (pos n).le (nr n) _ drift (c n) _ rare
    let F i := if i ≤ n then f i else go n (f n) w
    let C i := if i ≤ n then c i else fun z => c n z + mark (E n (f n) z w)
    have ef (i) (hi : i ≤ n) : F i = f i := if_pos hi
    have ec (i) (hi : i ≤ n) : C i = c i := if_pos hi
    have same (i) (hi : i ≤ n) (z) :
        (∑ j ∈ range i, mark (fixed j (F j) z)) =
        ∑ j ∈ range i, mark (fixed j (f j) z) :=
      sum_congr rfl fun j hj => by rw [ef j ((mem_range.mp hj).le.trans hi)]
    refine ⟨F,C,(ef 0 (Nat.zero_le _)).trans hf,by rw [ec 0 (Nat.zero_le _)];exact hc,?_,?_⟩
    · intro t ht
      by_cases eq : t = n
      · subst t
        rw [ef n le_rfl,ec n le_rfl]
        exact ⟨w,pw,if_neg (by omega),fun z => by simp [C]⟩
      rw [ef t (by omega),ef (t+1) (by omega),ec t (by omega),ec (t+1) (by omega)]
      exact steps t (by omega)
    intro t ht
    by_cases e : t ≤ n
    · rw [ef t e,ec t e]
      exact ⟨(ok t e).1,(ok t e).2.1,fun z => by rw [same t e];exact (ok t e).2.2 z⟩
    obtain rfl : t = n+1 := by omega
    rw [show F (n+1) = go n (f n) w from if_neg (by omega),
      show C (n+1) = fun z => c n z + mark (E n (f n) z w) from if_neg (by omega)]
    refine ⟨(legal' w pw).1,?_,fun z => ?_⟩
    · rw [show reserve r (n+1) = reserve r n * (1+r n) from prod_range_succ _ _]
      exact win.trans ((mul_le_mul_of_nonneg_left h (by linarith [nr n] : 0 ≤ 1+r n)).trans
        (by apply le_of_eq;ring))
    rw [sum_range_succ,same n le_rfl,ef n le_rfl]
    exact ((legal' w pw).2 z).trans ((Nat.add_le_add_right (b z) _).trans (by apply le_of_eq;ring))

theorem budget (K s hits c L : ℕ) (B : ℝ)
    (paid : s ≤ K*(hits+c)) (bar : (2:ℝ)^c ≤ B) (small : B < 2^L) :
    s + K ≤ K*(hits+L) := by
  have hc : c < L := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (bar.trans_lt small)
  exact (Nat.add_le_add_right paid K).trans (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega))

end Sparse743

end
end
section
open Finset Common743 FP53
open scoped Classical
noncomputable section
namespace M8

variable {V J Ω : Type} [DecidableEq V] [Fintype V] [Fintype J] [Fintype Ω]
  {P : Ω → ℝ} {R : Ω → Equiv.Perm V → ℝ} {L : Ω → J → Finset V} {e : J → V}

def half (e A : J → V) (B : J → Ω → V) (x y : V) (w : Ω × Equiv.Perm V) :=
  ∃ j, (A j = x ∨ B j w.1 = x) ∧ w.2 (e j) = y
def extra (e A : J → V) (B : J → Ω → V) (w : Ω × Equiv.Perm V) (x y : V) :=
  half e A B x y w ∨ half e A B y x w
def touch (e : J → V) (B : J → Ω → V) (z : V) (w : Ω × Equiv.Perm V) :=
  (∃ j, B j w.1 = z) ∨ ∃ j, w.2 (e j) = z

theorem touchPrice (H : Gap P e L R) (B : J → Ω → V)
    (d : ℕ) (pos : 0 < d) (floorW : ∀ w, 0 < P w → ∀ j, d ≤ (L w j).card)
    (z : V) (u : ℝ) (cap : ∀ j, mass P (fun w => B j w = z) ≤ u) :
    mass (addGap P R) (touch e B z) ≤ Fintype.card J * (u + 1/(d:ℝ)) := by
  rw [mul_add]
  apply (either _ H.valid.1 _ _).trans
  apply add_le_add
  · refine le_trans (H.keep (fun w => bit ℝ (∃ j, B j w = z))).le ?_
    simpa only [mem_univ,true_and,card_univ,mass] using
      rows P H.low univ (fun j w => B j w = z) u (fun j _ => cap j)
  · simpa only [true_and,one_mul] using H.hazard d pos floorW (fun _ _ => True) z 1
      (fun _ => by simp [mass,bit,H.prob])

theorem edgePrice (H : Gap P e L R) (A : J → V) (B : J → Ω → V)
    (d : ℕ) (pos : 0 < d) (floorW : ∀ w, 0 < P w → ∀ j, d ≤ (L w j).card)
    (x y : V) (u : V → ℝ)
    (cap : ∀ z j, mass P (fun w => A j = z ∨ B j w = z) ≤ u z) :
    mass (addGap P R) (fun w => extra e A B w x y) ≤
      Fintype.card J * ((u x + u y) * (1/(d:ℝ))) := by
  rw [add_mul,mul_add]
  exact (either _ H.valid.1 _ _).trans (add_le_add
    (H.hazard d pos floorW _ y _ (cap x)) (H.hazard d pos floorW _ x _ (cap y)))

omit [Fintype V] [Fintype Ω] in
theorem deg (e A : J → V) (B : J → Ω → V) (w : Ω × Equiv.Perm V)
    (inj : Function.Injective (w.2 ∘ e)) (G : Finset V) (z : V)
    (ne : ∀ i j, w.2 (e i) ≠ A j ∧ w.2 (e i) ≠ B j w.1) :
    (G.filter fun x => extra e A B w x z).card ≤
      if (∃ j, A j = z) ∨ touch e B z w then max (Fintype.card J) 2 else 0 := by
  split
  · by_cases hz : ∃ i, w.2 (e i) = z
    · obtain ⟨i,rfl⟩ := hz
      refine le_trans (card_le_card ?_) ((card_le_two (a := A i) (b := B i w.1)).trans
        (le_max_right _ _))
      intro x hx
      rcases (mem_filter.mp hx).2 with ⟨j,hj,eq⟩|⟨j,hj,_⟩
      · have t : j = i := inj eq
        subst j
        simpa only [mem_insert,mem_singleton,eq_comm] using hj
      exact (hj.elim (Ne.symm (ne i j).1) (Ne.symm (ne i j).2)).elim
    · refine le_trans (card_le_card ?_) ((card_image_le (f := w.2 ∘ e)
        (s := univ)).trans ((card_univ).le.trans (le_max_left _ _)))
      intro x hx
      rcases (mem_filter.mp hx).2 with ⟨j,_,hj⟩|⟨j,_,hj⟩
      · exact (hz ⟨j,hj⟩).elim
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  · rename_i h
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    apply h
    rcases (mem_filter.mp hx).2 with ⟨j,_,hj⟩|⟨j,hj,_⟩
    · exact Or.inr (Or.inr ⟨j,hj⟩)
    exact hj.elim (fun t => Or.inl ⟨j,t⟩) (fun t => Or.inr (Or.inl ⟨j,t⟩))

theorem bill (A : J → V) (B : J → Ω → V) (H : Gap P e L R)
    (d : ℕ) (pos : 0 < d) (floorW : ∀ w, 0 < P w → ∀ j, d ≤ (L w j).card)
    (u : ℝ) (cap : ∀ z j, mass P (fun w => B j w = z) ≤ u) (x y : V) :
    let fee := fun z => if ∃ j, A j = z then (1:ℝ) else u
    mass (addGap P R) (fun w => extra e A B w x y) ≤
      Fintype.card J * ((fee x + fee y) * (1/(d:ℝ))) := by
  intro fee
  apply edgePrice H A B d pos floorW x y fee
  intro z j
  unfold fee
  split
  · apply le_trans (b := mass P (fun _ => True))
    · exact Common743.mono _ H.low fun _ _ _ => trivial
    simp [mass,bit,H.prob]
  · rename_i h
    simpa only [show A j ≠ z from fun t => h ⟨j,t⟩,false_or] using cap z j

end M8

end
end
section

open Finset Common743 FP53 Sparse743
open scoped Classical
noncomputable section
namespace M8

/-- The type of the old sample and the number of gaps may both depend on the history. -/
structure Frame (V : Type) [Fintype V] [DecidableEq V] where
  J : Type
  [ij : Fintype J]
  Ω : Type
  [io : Fintype Ω]
  A : J → V
  B : J → Ω → V
  e : J → V
  P : Ω → ℝ
  R : Ω → Equiv.Perm V → ℝ
  L : Ω → J → Finset V
  D : ℕ
  u : ℝ
  G : V → Finset V
  law : Gap P e L R
  pos : 0 < D
  low : ∀ w, 0 < P w → ∀ j, D ≤ (L w j).card
  rare : ∀ x j, mass P (fun w => B j w = x) ≤ u
  sep : ∀ w, 0 < P w → ∀ i j x, x ∈ L w i → x ≠ A j ∧ x ≠ B j w

instance {V : Type} [Fintype V] [DecidableEq V] (b : Frame V) : Fintype b.J := b.ij
instance {V : Type} [Fintype V] [DecidableEq V] (b : Frame V) : Fintype b.Ω := b.io

namespace Frame
variable {V : Type} [Fintype V] [DecidableEq V] (b : Frame V)
abbrev X := b.Ω × Equiv.Perm V
def lawW := addGap b.P b.R
def prescribed (z : V) := ∃ j, b.A j = z
def event := touch b.e b.B
def cut := extra b.e b.A b.B
def fee := (Fintype.card b.J:ℝ) * (b.u + 1/(b.D:ℝ))
def limit := max (Fintype.card b.J) 2
def load (w : b.X) (z : V) := ((b.G z).filter fun x => b.cut w x z).card

theorem rate (z : V) : charge b.lawW (b.event z) ≤ b.fee := by
  have h := touchPrice b.law b.B b.D b.pos b.low z b.u (b.rare z)
  refine le_trans (le_of_eq ?_) h
  unfold charge mass
  apply sum_congr rfl
  intro w _
  by_cases a : touch b.e b.B z w <;> simp [event,lawW,mark,bit,a]

theorem pointwise (w : b.X) (hw : 0 < b.lawW w) (z : V) :
    b.load w z ≤ b.limit * (mark (b.prescribed z) + mark (b.event z w)) := by
  obtain ⟨hp,inj,mem⟩ := b.law.valid.2.2 _ hw
  have t := deg b.e b.A b.B w inj (b.G z) z (fun i j => b.sep _ hp i j _ (mem i))
  apply t.trans
  by_cases h : ∃ j, b.A j = z <;> by_cases k : touch b.e b.B z w <;>
    simp [mark,prescribed,event,limit,h,k]

theorem price (x y : V) :
    let q := fun z => if ∃ j, b.A j = z then (1:ℝ) else b.u
    mass b.lawW (fun w => b.cut w x y) ≤
      Fintype.card b.J * ((q x+q y)*(1/(b.D:ℝ))) :=
  bill b.A b.B b.law b.D b.pos b.low b.u b.rare x y

theorem retain (Y : b.Ω → ℝ) :
    ∑ w, b.lawW w * Y w.1 = ∑ w, b.P w * Y w := b.law.keep Y

/-- Deterministic choice at every prefix, including the added physical cuts.
The cost ledger can also record a smaller loss dominated by the extra degree. -/
theorem trajectory {A : Type} (s : ℕ → A → Frame V)
    (go : ∀ t a, (s t a).X → A) (cost : ℕ → A → V → ℕ)
    (legal : ℕ → A → Prop) (start : A) (Z : ℕ → A → ℝ)
    (M : ℝ) (K : ℕ) (r : ℕ → ℝ)
    (init : legal 0 start) (zero : ∀ z, cost 0 start z = 0)
    (base : Z 0 start + Fintype.card V ≤ M)
    (nz : ∀ t a, legal t a → 0 ≤ Z t a) (nr : ∀ t, 0 ≤ r t)
    (N : ℕ) (step : ∀ t < N, ∀ a, legal t a → Z t a ≤ M →
      (s t a).limit ≤ K ∧ (s t a).fee ≤ r t ∧
      (∑ w, (s t a).lawW w * Z (t+1) (go t a w) ≤ Z t a) ∧
      ∀ w, 0 < (s t a).lawW w → legal (t+1) (go t a w) ∧
        ∀ z, cost (t+1) (go t a w) z ≤ cost t a z + (s t a).load w z) :
    ∃ f : ℕ → A, f 0 = start ∧
      (∀ t < N, ∃ w, 0 < (s t (f t)).lawW w ∧ f (t+1) = go t (f t) w) ∧
      ∀ t ≤ N, legal t (f t) ∧ Z t (f t) ≤ M ∧
        ∀ L : ℕ, reserve r t * M < 2^L → ∀ z, cost t (f t) z + K ≤
          K * ((∑ j ∈ range t, mark ((s j (f j)).prescribed z)) + L) := by
  have h := Sparse743.path (V := V) (fun t a => (s t a).X) (fun t a => (s t a).lawW)
    go (fun t a => (s t a).event) (fun t a => (s t a).prescribed)
    cost legal start Z M K r init zero base nz nr N
  have out := h (by
    intro t ht a la safe
    obtain ⟨k,fee',drift,next⟩ := step t ht a la safe
    exact ⟨(s t a).law.valid.1,(s t a).law.valid.2.1,drift,
      fun z => ((s t a).rate z).trans fee',fun w hw =>
      ⟨(next w hw).1,fun z => ((next w hw).2 z).trans
        (Nat.add_le_add_left (((s t a).pointwise w hw z).trans (Nat.mul_le_mul_right _ k)) _)⟩⟩)
  obtain ⟨f,c,hf,_,hs,ok⟩ := out
  refine ⟨f,hf,fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨w,hw,eg,_⟩ := hs t ht
    exact ⟨w,hw,eg⟩
  obtain ⟨le,safe,hc⟩ := ok t ht
  exact ⟨le,safe,fun L hL z => budget _ _ _ _ _ _ (hc z).2 (hc z).1 hL⟩
end Frame
end M8

end
end
section
open Finset Common743 FP53 Sparse743
open scoped Classical
noncomputable section
namespace M8.Frame
variable {V : Type} [Fintype V] [DecidableEq V] (b : Frame V)

theorem meanLoad (z : V) :
    (∑ w, b.lawW w * (b.load w z:ℝ)) ≤ b.limit * ((mark (b.prescribed z):ℝ) + b.fee) := by
  have norm : ∑ w, b.lawW w = 1 := b.law.valid.2.1
  calc
    _ ≤ ∑ w, b.lawW w * ((b.limit:ℝ) *
        ((mark (b.prescribed z):ℝ) + (mark (b.event z w):ℝ))) := by
      apply sum_le_sum
      intro w _
      rcases (show 0 ≤ b.lawW w from b.law.valid.1 w).eq_or_lt with h|h
      · simp [←h]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast b.pointwise w h z) h.le
    _ = (b.limit:ℝ)*((mark (b.prescribed z):ℝ) + charge b.lawW (b.event z)) := by
      simp only [mul_left_comm (b.lawW _) (b.limit:ℝ),← mul_sum,mul_add,
        sum_add_distrib,← sum_mul,norm,one_mul,charge]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (b.rate z)) (by positivity)

/-- A statistic of the previous draw may be extended after closing all gaps.
Each unit of physical incidence can change its value by at most the indicated weight. -/
theorem surcharge (Y : b.Ω → ℝ) (Z : b.X → ℝ) (a : V → ℝ)
    (nn : ∀ z, 0 ≤ a z) (delta : ∀ w, 0 < b.lawW w →
      |Z w - Y w.1| ≤ ∑ z, a z * b.load w z) :
    |(∑ w, b.lawW w * Z w) - ∑ w, b.P w * Y w| ≤
      ∑ z, a z * (b.limit * ((mark (b.prescribed z):ℝ) + b.fee)) := by
  rw [← b.retain Y,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ w, ∑ z, a z * (b.lawW w * b.load w z) := by
      apply sum_le_sum
      intro w _
      rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ b.lawW w from b.law.valid.1 _)]
      rcases (show 0 ≤ b.lawW w from b.law.valid.1 w).eq_or_lt with h|h
      · simp [←h]
      refine (mul_le_mul_of_nonneg_left (delta _ h) h.le).trans (le_of_eq ?_)
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun z _ => by
        rw [←mul_sum];exact mul_le_mul_of_nonneg_left (b.meanLoad z) (nn z)

def incidence (w : b.X) (i : b.J × Bool) : V × V :=
  (w.2 (b.e i.1),if i.2 then b.A i.1 else b.B i.1 w.1)

theorem twoEach (w : b.X) (hw : 0 < b.lawW w)
    (ne : ∀ j, b.A j ≠ b.B j w.1) :
    (univ.image (b.incidence w)).card = 2*Fintype.card b.J ∧
    ∀ i j, b.incidence w i ≠ (b.incidence w j).swap := by
  obtain ⟨hp,inj,mem⟩ := b.law.valid.2.2 _ hw
  have distinct : Function.Injective (b.incidence w) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have h : i = j := inj (congrArg Prod.fst eq)
    subst j
    have he := congrArg Prod.snd eq
    cases u <;> cases v <;> simp_all only [incidence,Bool.false_eq_true,if_false,if_true,
      Prod.mk.injEq,true_and,Ne.symm (ne i)]
  constructor
  · rw [card_image_of_injective _ distinct,card_univ,Fintype.card_prod,Fintype.card_bool,
      Nat.mul_comm]
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  have h := b.sep _ hp i j _ (mem i)
  have he := congrArg Prod.fst eq
  cases v
  · exact h.2 he
  exact h.1 he
end M8.Frame

end
end

end GapTrail743
