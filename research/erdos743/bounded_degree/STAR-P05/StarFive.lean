import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite mixing estimate for the alternative approach to Erdős 743
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. This is the
Doeblin minorisation estimate, with an explicit two-step walk criterion.
The graph can be irregular and the reference distribution need not be uniform.
-/

namespace StarMix
open Finset
variable {V : Type} [Fintype V]

/-- A lower bound for one row contracts a density around its mean. -/
theorem contract (q π f : V → ℝ) (δ R : ℝ)
    (hq : ∑ v, q v = 1) (hp : ∑ v, π v = 1)
    (hm : ∀ v, δ * π v ≤ q v)
    (hmean : ∑ v, π v * f v = 1) (hf : ∀ v, |f v - 1| ≤ R) :
    |∑ v, q v * f v - 1| ≤ (1-δ) * R := by
  let a := fun v => q v - δ * π v
  have ha (v) : 0 ≤ a v := sub_nonneg.mpr (hm v)
  have sumA : ∑ v, a v = 1 - δ := by
    simp only [a,sum_sub_distrib,← mul_sum,hq,hp,mul_one]
  have sumF : ∑ v, a v * (f v - 1) = ∑ v, q v * f v - 1 := by
    simp only [a,sub_mul,mul_sub,mul_one,mul_assoc,sum_sub_distrib,← mul_sum,hmean,hq,hp]
    ring
  rw [← sumF,← sumA,abs_le]
  constructor
  · rw [← mul_neg,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).1 (ha i)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).2 (ha i)

/-- Every common intermediary contributes at least h², so k of them
    give a uniform lower bound. Only these k paths are needed. -/
theorem twoStep (P : V → V → ℝ) (h : ℝ) (k : ℕ)
    (h0 : 0 ≤ h) (pos : ∀ x y, 0 ≤ P x y)
    (paths : ∀ x y, ∃ S : Finset V, k ≤ S.card ∧ ∀ z ∈ S, h ≤ P x z ∧ h ≤ P z y)
    (x y : V) : k * (h*h) ≤ ∑ z, P x z * P z y := by
  obtain ⟨S,hS,hp⟩ := paths x y
  calc
    _ ≤ (S.card : ℝ) * (h*h) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (mul_nonneg h0 h0)
    _ = ∑ _z ∈ S, h*h := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ S, P x z * P z y := sum_le_sum fun z hz =>
      mul_le_mul (hp z hz).1 (hp z hz).2 h0 (pos _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (pos _ _) (pos _ _))

/-- Iterate the estimate for a stationary measure, using only functions
    of mean one. -/
theorem iterate (Q : V → V → ℝ) (π : V → ℝ) (δ R : ℝ)
    (hq : ∀ x, ∑ v, Q x v = 1) (hp : ∑ v, π v = 1)
    (hm : ∀ x v, δ * π v ≤ Q x v)
    (hs : ∀ v, ∑ x, π x * Q x v = π v)
    (f : ℕ → V → ℝ) (step : ∀ n x, f (n+1) x = ∑ v, Q x v * f n v)
    (hmean : ∑ v, π v * f 0 v = 1) (hf : ∀ v, |f 0 v - 1| ≤ R)
    (n : ℕ) : (∑ v, π v * f n v = 1) ∧ ∀ v, |f n v - 1| ≤ (1-δ)^n * R := by
  induction n with
  | zero => exact ⟨hmean,by simpa using hf⟩
  | succ n ih =>
    constructor
    · simp_rw [step,mul_sum,← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul,hs]
      exact ih.1
    intro v
    rw [step,pow_succ',mul_assoc]
    exact contract _ π _ δ _ (hq v) hp (hm v) ih.1 ih.2

end StarMix



/- 
# Probabilities of using a fixed edge in a blocked tree walk
Erdős 743, bounded degree, R2.H1.R1.H1. Rafael Jerônimo de Lima e Silva
(@rafajero) with Codex. Finite laws, with no independence hypothesis.
This file does not assume or prove an asymptotic packing theorem.
-/

namespace StarEdge
open Finset
open scoped Classical
variable {Ω V : Type} [Fintype Ω]

/-- Finite event mass, evaluated on a probability vector. -/
noncomputable def mass (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ w, if E w then p w else 0

theorem mono {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) {E F : Ω → Prop}
    (h : ∀ w, E w → F w) : mass p E ≤ mass p F := by
  unfold mass
  refine sum_le_sum fun w _ => ?_
  by_cases e : E w
  · simp [e,h w e]
  simp [e]
  split <;> simp [hp]

theorem nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (E : Ω → Prop) : 0 ≤ mass p E := by
  refine sum_nonneg fun w _ => ?_
  split <;> simp [hp]

/-- A union bound, also valid with an auxiliary event already imposed. -/
theorem cover {I : Type} {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (s : Finset I)
    (A : Ω → Prop) (B : I → Ω → Prop) (h : ∀ w, A w → ∃ i ∈ s, B i w) :
    mass p A ≤ ∑ i ∈ s, mass p (B i) := by
  unfold mass
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro w _
  have pos (i) (_ : i ∈ s) : 0 ≤ (if B i w then p w else 0) := by
    split <;> simp [hp]
  split
  next hw =>
    obtain ⟨i,hi,he⟩ := h w hw
    simpa only [if_pos he] using single_le_sum pos hi
  exact sum_nonneg pos

/-- A variable visible before position i. -/
def Past {T : Type} (X : ℕ → Ω → V) (i : ℕ) (u : Ω → T) : Prop :=
  ∀ w z, (∀ j < i, X j w = X j z) → u w = u z

/-- Bound on each conditional atom. The predicted label may depend on the past. -/
def Cap (p : Ω → ℝ) (X : ℕ → Ω → V) (l : ℕ) (r : ℝ) : Prop :=
  ∀ i < l, ∀ (E : Ω → Prop) (u : Ω → V), Past X i E → Past X i u →
    mass p (fun w => E w ∧ X i w = u w) ≤ mass p E * r

def pin (X : ℕ → Ω → V) (s : Finset ℕ) (u : ℕ → Ω → V) (w : Ω) : Prop :=
  ∀ i ∈ s, X i w = u i w

variable {p : Ω → ℝ} {X : ℕ → Ω → V} {l : ℕ} {r : ℝ}

/-- Product estimate for any list of predictable targets. -/
theorem predict (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ)
    (hs : s ⊆ range l) (u : ℕ → Ω → V) (hu : ∀ i ∈ s, Past X i (u i)) :
    mass p (pin X s u) ≤ r^s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [mass,pin,total]
  | insert i s h ih =>
    have sub : s ⊆ range l := (subset_insert _ _).trans hs
    have hl := mem_range.mp (hs (mem_insert_self _ _))
    have hne : i ∉ s := fun he => (h _ he).false
    have vis : Past X i (pin X s u) := by
      intro w z agree
      apply propext
      have t (j) (hj : j ∈ s) : X j w = u j w ↔ X j z = u j z := by
        have hj' := h j hj
        rw [agree j hj',hu j (mem_insert_of_mem hj) w z
          (fun a ha => agree a (ha.trans hj'))]
      exact ⟨fun a j hj => (t j hj).mp (a j hj),fun a j hj => (t j hj).mpr (a j hj)⟩
    rw [card_insert_of_notMem hne,pow_succ]
    refine le_trans (mono hp ?_) ((cap i hl _ _ vis (hu i (mem_insert_self _ _))).trans
      (mul_le_mul_of_nonneg_right (ih sub (fun j hj => hu j (mem_insert_of_mem hj))) hr))
    exact fun _ e => ⟨fun j hj => e j (mem_insert_of_mem hj),e i (mem_insert_self _ _)⟩

def fixed (X : ℕ → Ω → V) (s : Finset ℕ) (a : ℕ → V) : Ω → Prop :=
  pin X s (fun i _ => a i)

theorem fixed_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V) :
    mass p (fixed X s a) ≤ r^s.card :=
  predict hp total hr cap s hs _ (fun _ _ _ _ _ => rfl)

/-- An additional predictable constraint at a new index costs one more factor r. -/
theorem extra (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (i : ℕ) (hi : i < l) (fresh : i ∉ s) (u : Ω → V) (hu : Past X i u) :
    mass p (fun w => fixed X s a w ∧ X i w = u w) ≤ r^s.card * r := by
  let f := fun j w => if j = i then u w else a j
  have vis (j) (_ : j ∈ insert i s) : Past X j (f j) := by
    by_cases h : j = i
    · simpa [f,h] using hu
    simp only [f,if_neg h]
    exact fun _ _ _ => rfl
  have b := predict hp total hr cap _ (insert_subset (mem_range.mpr hi) hs) f vis
  rw [card_insert_of_notMem fresh,pow_succ] at b
  apply le_trans (mono hp ?_) b
  rintro w ⟨h,e⟩ j hj
  rcases mem_insert.mp hj with rfl|hj'
  · simpa [f] using e
  have hji : j ≠ i := by rintro rfl; contradiction
  simpa [f,hji] using h j hj'

def clash (X : ℕ → Ω → V) (l : ℕ) (w : Ω) : Prop :=
  ∃ i < l, ∃ j < i, X i w = X j w

/-- A collision may share an endpoint with an already prescribed edge.
    If the later coordinate is pinned, force the earlier one to its value.
    Otherwise the earlier coordinate itself is a predictable target. -/
theorem one_clash (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (inj : Set.InjOn a ↑s) (i j : ℕ) (hi : i < l) (hj : j < i) :
    mass p (fun w => fixed X s a w ∧ X i w = X j w) ≤ r^s.card * r := by
  by_cases e : i ∈ s
  · by_cases g : j ∈ s
    · have h (w) : ¬ (fixed X s a w ∧ X i w = X j w) := by
        rintro ⟨b,c⟩
        exact hj.ne (inj g e ((b j g).symm.trans (c.symm.trans (b i e))))
      simpa [mass,h] using (show 0 ≤ r^s.card * r by positivity)
    apply le_trans (mono hp ?_) (extra hp total hr cap s hs a j (hj.trans hi) g
      (fun _ => a i) (fun _ _ _ => rfl))
    exact fun w b => ⟨b.1,b.2.symm.trans (b.1 i e)⟩
  exact extra hp total hr cap s hs a i hi e (X j) (fun _ _ he => he j hj)


/-- Number of possible collisions, counted once per unordered pair. -/
noncomputable def pairs (l : ℕ) : ℝ := ∑ i ∈ range l, (i : ℝ)

theorem pairs_eq (l : ℕ) : 2 * pairs l = (l : ℝ) * (l - 1 : ℝ) := by
  induction l with
  | zero => simp [pairs]
  | succ l ih =>
    unfold pairs at *
    rw [sum_range_succ]
    push_cast
    linarith

theorem collide (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (inj : Set.InjOn a ↑s) :
    mass p (fun w => fixed X s a w ∧ clash X l w) ≤ pairs l * (r^s.card * r) := by
  let B := fun i w => fixed X s a w ∧ ∃ j < i, X i w = X j w
  unfold pairs
  rw [sum_mul]
  refine (cover hp (range l) _ B ?_).trans (sum_le_sum ?_)
  · rintro w ⟨h,i,hi,c⟩
    exact ⟨i,mem_range.mpr hi,h,c⟩
  intro i hi
  have hu : mass p (B i) ≤ ∑ j ∈ range i,
      mass p (fun w => fixed X s a w ∧ X i w = X j w) := by
    apply cover hp
    rintro w ⟨h,j,hj,c⟩
    exact ⟨j,mem_range.mpr hj,h,c⟩
  refine hu.trans ?_
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range i)
    (fun j => mass p (fun w => fixed X s a w ∧ X i w = X j w)) (r^s.card * r)
    (fun j hj => one_clash hp total hr cap s hs a inj i j (mem_range.mp hi) (mem_range.mp hj))

theorem collision_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) :
    mass p (clash X l) ≤ pairs l * r := by
  by_cases hv : Nonempty V
  · let a : ℕ → V := fun _ => Classical.choice hv
    simpa [fixed,pin,mass] using collide hp total hr cap ∅ (empty_subset _) a (by simp)
  have : IsEmpty Ω := ⟨fun w => hv ⟨X 0 w⟩⟩
  simp at total

/-- Probability of E after rejecting the event F. -/
noncomputable def accepted (p : Ω → ℝ) (F E : Ω → Prop) :=
  (mass p E - mass p (fun w => E w ∧ F w)) / (1 - mass p F)

theorem split_mass (p : Ω → ℝ) (F E : Ω → Prop) :
    mass p (fun w => E w ∧ ¬ F w) + mass p (fun w => E w ∧ F w) = mass p E := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by by_cases h : F w <;> simp [h]

theorem conditional (total : ∑ w, p w = 1) (F E : Ω → Prop) :
    accepted p F E = mass p (fun w => E w ∧ ¬ F w) / mass p (fun w => ¬ F w) := by
  have q : mass p (fun w => ¬ F w) + mass p F = 1 := by
    have h1 : mass p (fun _ => True) = 1 := by simp [mass,total]
    simpa only [true_and,h1] using split_mass p F (fun _ => True)
  unfold accepted
  rw [← eq_sub_of_add_eq (split_mass p F E),← eq_sub_of_add_eq q]

/-- Perturbation without the factor two of a separate triangle estimate. -/
theorem reject_cost (b t x y q : ℝ) (hb : 0 ≤ b) (hs : b < 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hxt : x ≤ t) (hy : 0 ≤ y) (hyb : y ≤ t*b)
    (hq : 0 ≤ q) (hqb : q ≤ b) :
    |(x-y)/(1-q) - x| ≤ t*b/(1-b) := by
  have d : 0 < 1-q := by linarith
  rw [div_sub' d.ne',abs_div,abs_of_pos d]
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg ht hb) (by linarith)
    (show 1-b ≤ 1-q by linarith))
  apply div_le_div_of_nonneg_right _ d.le
  have h := mul_le_mul hxt hqb hq ht
  have := mul_nonneg hx hq
  rw [abs_le]
  constructor <;> nlinarith

/-- With l positions and atom cap r, prescribing k distinct images costs
    at most r^k b/(1-b) extra after conditioning, b = binom(l,2) r. -/
theorem pins_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V) (inj : Set.InjOn a ↑s) :
    0 < mass p (fun w => ¬ clash X l w) ∧
    |accepted p (clash X l) (fixed X s a) - mass p (fixed X s a)| ≤
      r^s.card * (pairs l * r) / (1 - pairs l * r) := by
  have h := collision_bound hp total hr cap
  have hsuc : mass p (fun w => ¬ clash X l w) + mass p (clash X l) = 1 := by
    have h1 : mass p (fun _ => True) = 1 := by simp [mass,total]
    simpa only [true_and,h1] using split_mass p (clash X l) (fun _ => True)
  have hq := nonneg hp (clash X l)
  refine ⟨by linarith,reject_cost _ _ _ _ _ (hq.trans h) small (pow_nonneg hr _)
    (nonneg hp _) (fixed_bound hp total hr cap s hs a) (nonneg hp _) ?_ hq h⟩
  exact (collide hp total hr cap s hs a inj).trans (by apply le_of_eq; ring)


/-- Specialization to a prescribed oriented edge. -/
theorem edge_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (i j : ℕ) (hi : i < l) (hj : j < l) (ne : i ≠ j) (x y : V) (xy : x ≠ y) :
    let E := fun w => X i w = x ∧ X j w = y
    |accepted p (clash X l) E - mass p E| ≤
      r^2 * (pairs l * r) / (1 - pairs l * r) := by
  let a := fun z => if z = i then x else y
  have sub : ({i,j} : Finset ℕ) ⊆ range l := by
    simp [insert_subset_iff,hi,hj]
  have inj : Set.InjOn a ↑({i,j} : Finset ℕ) := by
    intro z hz w hw e
    simp only [mem_coe,mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
      simp_all only [a,if_true,if_neg ne.symm,Ne.symm xy]
  have eq : fixed X {i,j} a = fun w => X i w = x ∧ X j w = y := by
    funext w
    simp [fixed,pin,a,ne.symm]
  have h := (pins_after_rejection hp total hr cap small _ sub a inj).2
  rw [eq] at h
  simpa [ne] using h

/-- General finite weighted-error estimate. -/
theorem weighted {I : Type} (s : Finset I) (w f : I → ℝ)
    (x e : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, |f i - x| ≤ e) :
    |∑ i ∈ s, w i * f i - (∑ i ∈ s, w i) * x| ≤ (∑ i ∈ s, w i) * e := by
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)

/-- For two available labels, joint loss enters only at second order.
    Each loss probability has error e from l/m = a, with joint loss ≤ j. -/
theorem local_survival (u v both a e j : ℝ) (hu : |u-a| ≤ e) (hv : |v-a| ≤ e)
    (h : 0 ≤ both) (hj : both ≤ j) :
    |(1-u-v+both) - (1-a)^2| ≤ 2*e + max j (a^2) := by
  rw [abs_le] at hu hv ⊢
  have h1 := le_max_left j (a^2)
  have h2 := le_max_right j (a^2)
  constructor <;> nlinarith [sq_nonneg a]

/-- One transition between blocks. H lists the histories with both labels
    available and no earlier stop. The losses U,V count either endpoint.
    The stop term excludes trajectories first stopped in this transition. -/
theorem from_histories {I : Type} (H : Finset I) (w U V' J : I → ℝ)
    (a e j loss : ℝ) (hw : ∀ i ∈ H, 0 ≤ w i) (hw1 : ∑ i ∈ H, w i ≤ 1)
    (hl : 0 ≤ loss) (he : 0 ≤ e)
    (hu : ∀ i ∈ H, |U i-a| ≤ e) (hv : ∀ i ∈ H, |V' i-a| ≤ e)
    (hj : ∀ i ∈ H, 0 ≤ J i ∧ J i ≤ j) :
    |((∑ i ∈ H, w i * (1-U i-V' i+J i)) - loss) -
      (∑ i ∈ H, w i) * (1-a)^2| ≤ 2*e + max j (a^2) + loss := by
  have hm : 0 ≤ max j (a^2) := le_trans (sq_nonneg _) (le_max_right _ _)
  have h := weighted H w (fun i => 1-U i-V' i+J i) ((1-a)^2) (2*e + max j (a^2)) hw
    (fun i hi => local_survival _ _ _ _ _ _ (hu i hi) (hv i hi) (hj i hi).1 (hj i hi).2)
  have h' := h.trans (mul_le_of_le_one_left (by positivity) hw1)
  rw [abs_le] at h' ⊢
  constructor <;> linarith

/-- Contraction of absolute errors for a declining reference profile.
    The errors are additive, without an exponential loss. -/
theorem track (N : ℕ) (S A q e : ℕ → ℝ) (base : S 0 = A 0)
    (step : ∀ i < N, |S (i+1) - S i * q i| ≤ e i)
    (ideal : ∀ i < N, A (i+1) = A i * q i)
    (unit : ∀ i < N, 0 ≤ q i ∧ q i ≤ 1) :
    |S N - A N| ≤ ∑ i ∈ range N, e i := by
  induction N with
  | zero => simp [base]
  | succ n ih =>
    have old := ih (fun i hi => step i (by omega)) (fun i hi => ideal i (by omega))
      (fun i hi => unit i (by omega))
    obtain ⟨hp,hq⟩ := unit n (by omega)
    rw [sum_range_succ,ideal n (by omega),add_comm _ (e n)]
    apply (abs_sub_le _ (S n*q n) _).trans
    apply add_le_add (step n (by omega))
    rw [← sub_mul,abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans old

/-- Survival of a pair before block N. m is the deterministic free size. -/
theorem survival (N : ℕ) (S m e : ℕ → ℝ) (start : S 0 = 1)
    (pos : ∀ i ≤ N, 0 < m i) (dec : ∀ i < N, m (i+1) ≤ m i)
    (step : ∀ i < N, |S (i+1) - S i * (m (i+1) / m i)^2| ≤ e i) :
    |S N - (m N / m 0)^2| ≤ ∑ i ∈ range N, e i := by
  have nz := pos 0 (Nat.zero_le _)
  refine track N S (fun i => (m i / m 0)^2) (fun i => (m (i+1)/m i)^2) e
    (by simp [start,nz.ne']) step ?_ ?_
  · intro i hi
    have hp := pos i hi.le
    rw [← mul_pow]
    congr 1
    field_simp
  intro i hi
  have p1 := pos i hi.le
  have p2 := pos (i+1) hi
  have t := (div_le_one p1).mpr (dec i hi)
  exact ⟨sq_nonneg _,pow_le_one₀ (div_nonneg p2.le p1.le) t⟩


/-- From the parent density and the oriented stationary edge flow
    to the unconditioned probability. A is the sum of current degrees. -/
theorem raw_edge (p₀ π t A b z ε : ℝ) (hA : 0 < A) (hb : 0 < b)
    (flow : π * t * A = 1) (ht : 0 ≤ t)
    (mix : |p₀ - π| ≤ ε * π) (vol : |A - b| ≤ z * b) :
    |p₀ * t - 1/b| ≤ (ε + z)/A := by
  have h₁ : |p₀ * t * A - 1| ≤ ε := by
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mix ht) hA.le
    rw [← abs_of_nonneg ht,← abs_mul,← abs_of_nonneg hA.le,← abs_mul] at u
    rw [abs_of_nonneg ht,abs_of_nonneg hA.le] at u
    rw [mul_assoc ε π t,mul_assoc ε,flow,mul_one,sub_mul,sub_mul,flow] at u
    exact u
  have h₂ : |1 - A/b| ≤ z := by
    rw [← div_self hb.ne',div_sub_div_same,abs_div,abs_of_pos hb,div_le_iff₀ hb,abs_sub_comm]
    exact vol
  rw [le_div_iff₀ hA,← abs_of_nonneg hA.le,← abs_mul,sub_mul,one_div,inv_mul_eq_div]
  exact (abs_sub_le _ 1 _).trans (add_le_add h₁ h₂)

/-- Unconditional cancellation of the shrinking free-set factor, averaged
    only on histories that still contain both endpoints. -/
theorem cancel {I : Type} (H : Finset I) (w P : I → ℝ)
    (m m₀ D E B : ℝ) (hm : 0 < m) (hz : 0 < m₀) (hd : 0 < D)
    (hw : ∀ i ∈ H, 0 ≤ w i) (hw1 : ∑ i ∈ H, w i ≤ 1)
    (surv : |∑ i ∈ H, w i - (m/m₀)^2| ≤ B)
    (localError : ∀ i ∈ H, |P i - 1/(D*m^2)| ≤ E) (he : 0 ≤ E) :
    |∑ i ∈ H, w i * P i - 1/(D*m₀^2)| ≤ E + B/(D*m^2) := by
  have u := (weighted H w P _ _ hw localError).trans (mul_le_of_le_one_left he hw1)
  apply (abs_sub_le _ ((∑ i ∈ H, w i) * (1/(D*m^2))) _).trans
  refine add_le_add u ?_
  have h : 1/(D*m₀^2) = (m/m₀)^2 * (1/(D*m^2)) := by field_simp
  rw [h,← sub_mul,abs_mul,abs_of_pos (show 0 < 1/(D*m^2) by positivity),← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right surv (by positivity)

/-- A mixed internal directed edge in a fixed mask. History weights may
    be subprobabilities. E is an upper bound for the flow error before
    rejection. No independence between survival and the local walk. -/
theorem edge_in_mask {I : Type} (H : Finset I) (w : I → ℝ)
    (p' : I → Ω → ℝ) (X' : I → ℕ → Ω → V) (l' i j : ℕ) (x y : V)
    (m m₀ D r' E B : ℝ) (hm : 0 < m) (hz : 0 < m₀) (hd : 0 < D)
    (hw : ∀ h ∈ H, 0 ≤ w h) (hw1 : ∑ h ∈ H, w h ≤ 1)
    (surv : |∑ h ∈ H, w h - (m/m₀)^2| ≤ B)
    (hi : i < l') (hj : j < l') (ne : i ≠ j) (xy : x ≠ y)
    (hp : ∀ h ∈ H, ∀ a, 0 ≤ p' h a) (total : ∀ h ∈ H, ∑ a, p' h a = 1)
    (hr : 0 ≤ r') (cap : ∀ h ∈ H, Cap (p' h) (X' h) l' r') (small : pairs l' * r' < 1)
    (raw : ∀ h ∈ H, |mass (p' h) (fun a => X' h i a = x ∧ X' h j a = y)
      - 1/(D*m^2)| ≤ E) (he : 0 ≤ E) :
    |∑ h ∈ H, w h * accepted (p' h) (clash (X' h) l')
      (fun a => X' h i a = x ∧ X' h j a = y) - 1/(D*m₀^2)| ≤
      r'^2 * (pairs l' * r') / (1 - pairs l' * r') + E + B/(D*m^2) := by
  apply cancel H w _ m m₀ D _ _ hm hz hd hw hw1 surv
  · intro h hh
    exact (abs_sub_le _ _ _).trans (add_le_add
      (edge_after_rejection (hp h hh) (total h hh) hr (cap h hh) small i j hi hj ne x y xy)
      (raw h hh))
  have hx : 0 ≤ pairs l' := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hq : 0 < 1 - pairs l' * r' := by linarith
  positivity

/-- Sum over both orientations and all blocks. The indices may include
    connector edges or shallow edges with their own error budgets.
    A final abort can remove at most the mass of stopped executions. -/
theorem tree_total {I : Type} (s : Finset I) (P Q e : I → ℝ)
    (D m₀ killed : ℝ)
    (localP : ∀ i ∈ s, |P i - 1/(D*m₀^2)| ≤ e i)
    (localQ : ∀ i ∈ s, |Q i - 1/(D*m₀^2)| ≤ e i)
    (hk : 0 ≤ killed) :
    |((∑ i ∈ s, (P i + Q i)) - killed) - 2*s.card/(D*m₀^2)| ≤
      2*(∑ i ∈ s, e i) + killed := by
  have hh : |∑ i ∈ s, ((P i + Q i) - 2*(1/(D*m₀^2)))| ≤ ∑ i ∈ s, 2*e i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [show P i + Q i - 2*(1/(D*m₀^2)) =
        (P i - 1/(D*m₀^2)) + (Q i - 1/(D*m₀^2)) by ring,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (localP i hi) (localQ i hi))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
  rw [show 2*(s.card : ℝ)/(D*m₀^2) = s.card * (2*(1/(D*m₀^2))) by ring]
  rw [abs_le] at hh ⊢
  constructor <;> linarith


/-- Sum the one-position estimates after rejection. Each accepted
    trajectory uses any fixed label at most once. -/
def hit (X : ℕ → Ω → V) (l : ℕ) (x : V) (w : Ω) : Prop :=
  ∃ i < l, X i w = x

theorem hit_sum (total : ∑ w, p w = 1) (X : ℕ → Ω → V) (l : ℕ) (x : V) :
    accepted p (clash X l) (hit X l x) =
      ∑ i ∈ range l, accepted p (clash X l) (fun w => X i w = x) := by
  simp_rw [conditional total,div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  unfold mass
  rw [sum_comm (s := range l)]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : clash X l w
  · simp [hw]
  by_cases h : hit X l x w
  · obtain ⟨i,hi,e⟩ := h
    have hx : hit X l x w := ⟨i,hi,e⟩
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [hw,hx,e]
    intro j hj ne
    have hneq : X j w ≠ x := by
      intro g
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hw ⟨i,hi,j,lt,e.trans g.symm⟩
      exact hw ⟨j,mem_range.mp hj,i,gt,g.trans e.symm⟩
    simp [hneq]
  rw [if_neg (fun t => h t.1),eq_comm]
  exact sum_eq_zero (fun i hi => if_neg (fun a => h ⟨i,mem_range.mp hi,a.1⟩))

theorem one_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (i : ℕ) (hi : i < l) (x : V) :
    |accepted p (clash X l) (fun w => X i w = x) - mass p (fun w => X i w = x)| ≤
      r * (pairs l * r) / (1 - pairs l * r) := by
  have sub : ({i} : Finset ℕ) ⊆ range l := singleton_subset_iff.mpr (mem_range.mpr hi)
  have eq : fixed X {i} (fun _ => x) = fun w => X i w = x := by
    funext w
    simp [fixed,pin]
  have h := (pins_after_rejection hp total hr cap small _ sub (fun _ => x) (by simp)).2
  rw [eq] at h
  simpa using h

theorem hit_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x : V) (a : ℝ) (e : ℕ → ℝ)
    (raw : ∀ i < l, |mass p (fun w => X i w = x) - a| ≤ e i) :
    |accepted p (clash X l) (hit X l x) - l * a| ≤
      l * (r * (pairs l * r) / (1 - pairs l * r)) + ∑ i ∈ range l, e i := by
  let q := r * (pairs l * r) / (1 - pairs l * r)
  have aux :
      |∑ i ∈ range l, (accepted p (clash X l) (fun w => X i w = x) - a)| ≤
        ∑ i ∈ range l, (q + e i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    exact fun i hi => (abs_sub_le _ _ _).trans
      (add_le_add (one_after_rejection hp total hr cap small i (mem_range.mp hi) x)
        (raw i (mem_range.mp hi)))
  rw [hit_sum total]
  simpa only [q,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] using aux

theorem double_hit (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x y : V) (xy : x ≠ y) :
    let J := accepted p (clash X l) (fun w => hit X l x w ∧ hit X l y w)
    0 ≤ J ∧ J ≤ (l : ℝ)^2 * r^2 / (1 - pairs l * r) := by
  let B := fun (ij : ℕ × ℕ) w => X ij.1 w = x ∧ X ij.2 w = y
  let S := range l ×ˢ range l
  have bound (z : ℕ × ℕ) (hz : z ∈ S) : mass p (B z) ≤ r^2 := by
    obtain ⟨i,j⟩ := z
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    by_cases ne : i = j
    · subst j
      have no (w : Ω) : ¬ B (i,i) w := fun h => xy (h.1.symm.trans h.2)
      simpa [mass,no] using sq_nonneg r
    let a := fun z => if z = i then x else y
    have sub : ({i,j} : Finset ℕ) ⊆ range l :=
      insert_subset hi (singleton_subset_iff.mpr hj)
    have t := fixed_bound hp total hr cap _ sub a
    have eq : fixed X {i,j} a = B (i,j) := by
      funext w
      simp [fixed,pin,a,B,Ne.symm ne]
    rw [eq] at t
    simpa [ne] using t
  have prob := collision_bound hp total hr cap
  have pos : 0 < 1 - pairs l * r := by linarith
  have pos' : 0 < 1 - mass p (clash X l) := by linarith
  let E := fun w => hit X l x w ∧ hit X l y w
  have h₁ : mass p E ≤ (l : ℝ)^2 * r^2 := by
    refine (cover hp S E B ?_).trans ?_
    · rintro w ⟨⟨i,hi,ex⟩,j,hj,ey⟩
      exact ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,ex,ey⟩
    simpa only [S,card_product,card_range,nsmul_eq_mul,Nat.cast_mul,sq] using
      sum_le_card_nsmul S (fun z => mass p (B z)) (r^2) bound
  have h₂ := mono hp (E := fun w => E w ∧ clash X l w) (F := E) (fun w h => h.1)
  have h₃ := nonneg hp (fun w => E w ∧ clash X l w)
  change 0 ≤ accepted p _ E ∧ accepted p _ E ≤ _
  unfold accepted
  refine ⟨div_nonneg (sub_nonneg.mpr h₂) pos'.le,?_⟩
  exact (div_le_div_of_nonneg_right ((sub_le_self _ h₃).trans h₁) pos'.le).trans
    (div_le_div_of_nonneg_left (by positivity) pos (by linarith))


/-- It suffices to test each fixed label under every past event.
    This makes the cap usable for sequential samplers with a finite range. -/
theorem cap_of_atoms [Fintype V]
    (bound : ∀ i < l, ∀ E : Ω → Prop, Past X i E → ∀ x : V,
      mass p (fun w => E w ∧ X i w = x) ≤ mass p E * r) : Cap p X l r := by
  classical
  intro i hi E u he hu
  have partition (A : Ω → Prop) :
      (∑ v : V, mass p (fun w => A w ∧ u w = v)) = mass p A := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_eq_single_of_mem (u w) (mem_univ _)]
    · simp
    exact fun v _ h => if_neg (fun a => h a.2.symm)
  rw [← partition (fun w => E w ∧ X i w = u w),← partition E,sum_mul]
  refine sum_le_sum fun v _ => ?_
  have h : Past X i (fun w => E w ∧ u w = v) := by
    intro w z a
    dsimp only
    rw [he w z a,hu w z a]
  have eq : (fun w => (E w ∧ X i w = u w) ∧ u w = v) =
      (fun w => (E w ∧ u w = v) ∧ X i w = v) := by
    funext w
    by_cases t : u w = v <;> simp [t]
  rw [eq]
  exact bound i hi _ h v

/-- Survival in a single actual rejected-and-resampled block. -/
theorem untouched (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x y : V) (xy : x ≠ y) (m : ℝ) (hm : 0 < m) (e : ℕ → ℝ)
    (rawX : ∀ i < l, |mass p (fun w => X i w = x) - 1/m| ≤ e i)
    (rawY : ∀ i < l, |mass p (fun w => X i w = y) - 1/m| ≤ e i) :
    |accepted p (clash X l) (fun w => ¬ hit X l x w ∧ ¬ hit X l y w) -
      ((m-l)/m)^2| ≤
      2 * (l * (r * (pairs l * r) / (1 - pairs l * r)) + ∑ i ∈ range l, e i) +
        max ((l : ℝ)^2 * r^2 / (1 - pairs l * r)) (((l : ℝ) * (1/m))^2) := by
  have k := double_hit hp total hr cap small x y xy
  have h := local_survival _ _ _ _ _ _ (hit_bound hp total hr cap small x (1/m) e rawX)
    (hit_bound hp total hr cap small y (1/m) e rawY) k.1 k.2
  have hn : 0 < mass p (fun w => ¬ clash X l w) := by
    have t := collision_bound hp total hr cap
    have h1 : mass p (fun _ => True) = 1 := by simp [mass,total]
    have q := split_mass p (clash X l) (fun _ => True)
    simp only [true_and,h1] at q
    linarith
  let A := hit X l x
  let B := hit X l y
  let C := fun w => ¬ clash X l w
  have q : mass p (fun w => (¬ A w ∧ ¬ B w) ∧ C w) =
      mass p C - mass p (fun w => A w ∧ C w) - mass p (fun w => B w ∧ C w) +
        mass p (fun w => (A w ∧ B w) ∧ C w) := by
    unfold mass
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases a : A w <;> by_cases b : B w <;> by_cases c : C w <;> simp [a,b,c]
  have idn : accepted p (clash X l) (fun w => ¬ A w ∧ ¬ B w) =
      1 - accepted p (clash X l) A - accepted p (clash X l) B +
        accepted p (clash X l) (fun w => A w ∧ B w) := by
    simp_rw [conditional total]
    unfold C at q
    rw [q,add_div,sub_div,sub_div,div_self hn.ne']
  rw [idn,show (m-l)/m = 1 - (l : ℝ) * (1/m) by field_simp]
  exact h

/-- Main fixed-mask estimate. The masses before block N are updated using
    the conditional probability of retaining both endpoints, allowing
    additional loss through a stopping rule. In block N the unconditioned
    directed edge law factors through a parent and a transition.
    Only the final block needs a mixing estimate for the chosen edge. -/
theorem mask_estimate {I : Type} (N : ℕ) (H : ℕ → Finset I) (w : ℕ → I → ℝ)
    (stay : ℕ → I → ℝ) (loss m err : ℕ → ℝ)
    (hw : ∀ k ≤ N, ∀ h ∈ H k, 0 ≤ w k h)
    (bounded : ∀ k ≤ N, ∑ h ∈ H k, w k h ≤ 1)
    (base : ∑ h ∈ H 0, w 0 h = 1)
    (positive : ∀ k ≤ N, 0 < m k) (dec : ∀ k < N, m (k+1) ≤ m k)
    (hloss : ∀ k < N, 0 ≤ loss k) (herr : ∀ k < N, 0 ≤ err k)
    (law : ∀ k < N, (∑ h ∈ H (k+1), w (k+1) h) =
      (∑ h ∈ H k, w k h * stay k h) - loss k)
    (ret : ∀ k < N, ∀ h ∈ H k, |stay k h - (m (k+1)/m k)^2| ≤ err k)
    (p' : I → Ω → ℝ) (X' : I → ℕ → Ω → V) (L i j : ℕ) (x y : V)
    (D r' E : ℝ) (hd : 0 < D) (he : 0 ≤ E)
    (hi : i < L) (hj : j < L) (ne : i ≠ j) (xy : x ≠ y)
    (hp : ∀ h ∈ H N, ∀ a, 0 ≤ p' h a) (total : ∀ h ∈ H N, ∑ a, p' h a = 1)
    (hr : 0 ≤ r') (cap : ∀ h ∈ H N, Cap (p' h) (X' h) L r') (small : pairs L * r' < 1)
    (flow : ∀ h ∈ H N, ∃ u π t A z ε : ℝ, 0 < A ∧ 0 ≤ t ∧ π*t*A = 1 ∧
      mass (p' h) (fun a => X' h i a = x ∧ X' h j a = y) = u*t ∧
      |u-π| ≤ ε*π ∧ |A-D*m N^2| ≤ z*(D*m N^2) ∧ (ε+z)/A ≤ E) :
    |∑ h ∈ H N, w N h * accepted (p' h) (clash (X' h) L)
      (fun a => X' h i a = x ∧ X' h j a = y) - 1/(D*m 0^2)| ≤
      r'^2 * (pairs L * r') / (1 - pairs L * r') + E +
      (∑ k ∈ range N, (err k + loss k))/(D*m N^2) := by
  let S := fun k => ∑ h ∈ H k, w k h
  have surv := survival N S m (fun k => err k + loss k) base positive dec
  have hS : |S N - (m N / m 0)^2| ≤ ∑ k ∈ range N, (err k + loss k) := by
    apply surv
    intro k hk
    have h := (weighted _ _ _ _ _ (hw k hk.le) (ret k hk)).trans
      (mul_le_of_le_one_left (herr k hk) (bounded k hk.le))
    unfold S
    rw [law k hk]
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h,hloss k hk]
  refine edge_in_mask _ _ _ _ L i j x y (m N) (m 0) D r' E _
    (positive N le_rfl) (positive 0 (Nat.zero_le _)) hd (hw N le_rfl)
    (bounded N le_rfl) hS hi hj ne xy hp total hr cap small ?_ he
  intro h hh
  obtain ⟨u,π,t,A,z,ε,ha,ht,f,q,mix,vol,b⟩ := flow h hh
  rw [q]
  have hm := positive N le_rfl
  exact (raw_edge u π t A _ z ε ha (by positivity) f ht mix vol).trans b

end StarEdge



/- 
# Ordered finite tree walks before and after rejecting collisions
Erdős 743, bounded degree, STAR-P03. Rafael Jerônimo de Lima e Silva
(@rafajero) with Codex. The walk is on a fixed free set within one block.
No assumption of independence of the revealed labels is needed.
-/

namespace StarWalk
open Finset
open scoped Classical
noncomputable section

structure Law (S : Type) [Fintype S] where
  p : S → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

variable {S V : Type} [Fintype S] [Fintype V]

def mean (p : Law S) (g : S → ℝ) := ∑ x, p.p x * g x

def pureLaw (x : S) : Law S where
  p y := if x = y then 1 else 0
  pos y := by split <;> simp
  total := by simp

theorem mean_pure (x : S) (g : S → ℝ) : mean (pureLaw x) g = g x := by
  simp [mean,pureLaw,ite_mul]

def uniform (s : Finset V) (h : s.Nonempty) : Law V where
  p v := if v ∈ s then 1 / (s.card : ℝ) else 0
  pos v := by split <;> positivity
  total := by
    have t : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [← sum_filter,show (univ.filter fun v => v ∈ s) = s by ext; simp,
      sum_const,nsmul_eq_mul]
    field_simp

theorem mean_const (q : Law V) (b : ℝ) : mean q (fun _ => b) = b := by
  unfold mean
  rw [← sum_mul,q.total,one_mul]

/-- A finite stochastic transition followed by a deterministic update. -/
def advance (p : Law S) (K : S → Law V) (U : S → V → S) : Law S where
  p y := ∑ x, p.p x * ∑ v, (K x).p v * (if U x v = y then 1 else 0)
  pos y := by
    refine sum_nonneg fun x _ => mul_nonneg (p.pos x)
      (sum_nonneg fun v _ => mul_nonneg ((K x).pos v) ?_)
    split <;> simp
  total := by
    rw [sum_comm]
    conv_rhs => rw [← p.total]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum,sum_comm]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,(K x).total]

theorem transition (p : Law S) (K : S → Law V) (U : S → V → S) (g : S → ℝ) :
    mean (advance p K U) g = mean p (fun x => mean (K x) (fun v => g (U x v))) := by
  unfold mean
  simp only [advance,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]

/-- Law after n updates. -/
def run (p : Law S) (K : ℕ → S → Law V) (U : ℕ → S → V → S) : ℕ → Law S
  | 0 => p
  | n+1 => advance (run p K U n) (K n) (U n)

theorem evolve (p : Law S) (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (n : ℕ) (g : S → ℝ) :
    mean (run p K U (n+1)) g =
    mean (run p K U n) (fun x => mean (K n x) (fun v => g (U n x v))) :=
  transition _ _ _ _

theorem mass_mean (p : Law S) (E : S → Prop) :
    StarEdge.mass p.p E = mean p (fun x => if E x then 1 else 0) := by
  simp [StarEdge.mass,mean,mul_ite]

variable {L : ℕ}
abbrev Tape (L : ℕ) (V : Type) := Fin L → V

def read (v₀ : V) (i : ℕ) (x : Tape L V) : V :=
  if h : i < L then x ⟨i,h⟩ else v₀

def write (i : ℕ) (x : Tape L V) (v : V) : Tape L V :=
  fun j => if j.val = i then v else x j

omit [Fintype V] in
theorem same (v₀ : V) (i : ℕ) (hi : i < L) (x : Tape L V) (v : V) :
    read v₀ i (write i x v) = v := by simp [read,write,hi]

omit [Fintype V] in
theorem before (v₀ : V) (i j : ℕ) (hj : j < i) (x : Tape L V) (v : V) :
    read v₀ j (write i x v) = read v₀ j x := by
  simp [read,write,hj.ne]

def paths (v₀ : V) (K : ℕ → Tape L V → Law V) :=
  run (pureLaw (fun _ => v₀)) K write

theorem stable (v₀ : V) (K : ℕ → Tape L V → Law V) (i n : ℕ)
    (g : Tape L V → ℝ) (hg : StarEdge.Past (read v₀) i g) (hn : i ≤ n) :
    mean (paths v₀ K n) g = mean (paths v₀ K i) g := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    unfold paths
    rw [evolve]
    refine sum_congr rfl fun x _ => ?_
    have e : (fun v => g (write n x v)) = fun _ : V => g x := by
      funext v
      exact hg _ _ (fun j hj => before v₀ n j (hj.trans_le hn) x v)
    dsimp only
    rw [e,mean_const]

theorem event_stable (v₀ : V) (K : ℕ → Tape L V → Law V) (i n : ℕ)
    (E : Tape L V → Prop) (he : StarEdge.Past (read v₀) i E) (hn : i ≤ n) :
    StarEdge.mass (paths v₀ K n).p E = StarEdge.mass (paths v₀ K i).p E := by
  rw [mass_mean,mass_mean]
  apply stable _ _ _ _ _ _ hn
  intro x y h
  dsimp only
  rw [he _ _ h]

/-- The final tape records the sampler's exact conditional probabilities
    on all past events, including those of probability zero. -/
theorem reveal (v₀ : V) (K : ℕ → Tape L V → Law V) (i : ℕ) (hi : i < L)
    (E : Tape L V → Prop) (he : StarEdge.Past (read v₀) i E) (a : V) :
    StarEdge.mass (paths v₀ K L).p (fun x => E x ∧ read v₀ i x = a) =
      ∑ x, if E x then (paths v₀ K i).p x * (K i x).p a else 0 := by
  have vis : StarEdge.Past (read v₀) (i+1)
      (fun x : Tape L V => E x ∧ read v₀ i x = a) := by
    intro x y h
    dsimp only
    rw [he x y (fun j hj => h j (by omega)),h i (by omega)]
  rw [event_stable _ _ _ _ _ vis hi,mass_mean]
  unfold paths
  rw [evolve]
  refine sum_congr rfl fun x _ => ?_
  have pre (v : V) : E (write i x v) = E x :=
    he _ _ (fun j hj => before v₀ i j hj x v)
  by_cases b : E x <;> simp [mean,pre,same v₀ i hi,b,mul_ite]

theorem cap (v₀ : V) (K : ℕ → Tape L V → Law V) (r : ℝ)
    (bound : ∀ i < L, ∀ x v, (K i x).p v ≤ r) :
    StarEdge.Cap (paths v₀ K L).p (read v₀) L r := by
  apply StarEdge.cap_of_atoms
  intro i hi E he a
  rw [reveal _ _ i hi E he,event_stable _ _ _ _ _ he hi.le]
  unfold StarEdge.mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases b : E x
  · simp only [if_pos b]
    exact mul_le_mul_of_nonneg_left (bound i hi x a) ((paths v₀ K i).pos x)
  simp [b]


def kernel (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (x : Tape L V) : Law V :=
  if i = 0 then ρ else P (read v₀ (parent i) x)

theorem joint (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (a b : V) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    StarEdge.mass p.p (fun x => read v₀ (parent i) x = a ∧ read v₀ i x = b) =
      StarEdge.mass p.p (fun x => read v₀ (parent i) x = a) * (P a).p b := by
  have he : StarEdge.Past (read v₀) i (fun x : Tape L V => read v₀ (parent i) x = a) :=
    fun x y e => by dsimp; rw [e _ h]
  dsimp only
  rw [reveal _ _ _ hi _ he,event_stable _ _ _ _ _ he hi.le]
  unfold StarEdge.mass
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : read v₀ (parent i) x = a <;> simp [kernel,show i ≠ 0 by omega,e]

def walk (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (x : V) := uniform (N x) (hn x)

theorem tree_cap (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V)
    (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (r : ℝ)
    (root : ∀ v, ρ.p v ≤ r) (deg : ∀ x, 1 / ((N x).card : ℝ) ≤ r) :
    StarEdge.Cap (paths v₀ (kernel (L := L) v₀ parent ρ (walk N hn)) L).p (read v₀) L r := by
  apply cap
  intro i _ x v
  by_cases e : i = 0
  · simpa [kernel,e] using root v
  simp only [kernel,if_neg e,walk,uniform]
  split
  · exact deg _
  exact (ρ.pos v).trans (root v)

def vol (N : V → Finset V) : ℝ := ∑ x, ((N x).card : ℝ)

def degreeLaw (N : V → Finset V) (ha : 0 < vol N) : Law V where
  p x := (N x).card / vol N
  pos x := by positivity
  total := by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ ha.ne'

theorem flow (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (ha : 0 < vol N)
    (x y : V) (h : y ∈ N x) :
    (degreeLaw N ha).p x * (walk N hn x).p y * vol N = 1 := by
  have hd : 0 < ((N x).card : ℝ) := by exact_mod_cast card_pos.mpr (hn x)
  simp only [degreeLaw,walk,uniform,if_pos h]
  field_simp

theorem stationary (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (ha : 0 < vol N)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y) (y : V) :
    mean (degreeLaw N ha) (fun x => (walk N hn x).p y) = (degreeLaw N ha).p y := by
  have eq (x : V) : (degreeLaw N ha).p x * (walk N hn x).p y =
      (degreeLaw N ha).p y * (walk N hn y).p x := by
    by_cases e : y ∈ N x
    · apply mul_right_cancel₀ ha.ne'
      rw [flow N hn ha _ _ e,flow N hn ha _ _ ((sym x y).mp e)]
    simp [walk,uniform,e,mt (sym x y).mpr e]
  simp only [mean,eq,← mul_sum,(walk N hn y).total,mul_one]

def reject (p : Law S) (F : S → Prop) (h : 0 < StarEdge.mass p.p (fun s => ¬F s)) :
    Law S where
  p s := (if ¬F s then p.p s else 0) / StarEdge.mass p.p (fun x => ¬F x)
  pos s := div_nonneg (by split <;> simp [p.pos]) h.le
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    refine Eq.trans ?_ (mul_inv_cancel₀ h.ne')
    congr 1
    refine sum_congr rfl fun s _ => ?_
    by_cases e : F s <;> simp [e]

theorem accepted_law (p : Law S) (F : S → Prop) (h : 0 < StarEdge.mass p.p (fun s => ¬F s))
    (E : S → Prop) :
    StarEdge.mass (reject p F h).p E = StarEdge.accepted p.p F E := by
  rw [StarEdge.conditional p.total]
  unfold StarEdge.mass
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : E s <;> simp [e,reject,StarEdge.mass,div_eq_mul_inv]

theorem feasible (p : Law (Tape L V)) (v₀ : V) (r : ℝ) (hr : 0 ≤ r)
    (hc : StarEdge.Cap p.p (read v₀) L r) (hs : StarEdge.pairs L * r < 1) :
    0 < StarEdge.mass p.p (fun x => ¬StarEdge.clash (read v₀) L x) := by
  have h := (StarEdge.collision_bound p.pos p.total hr hc).trans_lt hs
  have s := StarEdge.split_mass p.p (StarEdge.clash (read v₀) L) (fun _ => True)
  simp only [true_and,show StarEdge.mass p.p (fun _ => True) = 1 by
    simp [StarEdge.mass,p.total]] at s
  linarith


/-- The unconditioned marginal at one position. -/
def marginal (v₀ : V) (p : Law (Tape L V)) (i : ℕ) : Law V where
  p a := StarEdge.mass p.p (fun x => read v₀ i x = a)
  pos a := StarEdge.nonneg p.pos _
  total := by
    unfold StarEdge.mass
    rw [sum_comm]
    simp [p.total]

theorem propagation (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (y : V) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    (marginal v₀ p i).p y = mean (marginal v₀ p (parent i)) (fun x => (P x).p y) := by
  simp only [mean,marginal,← joint v₀ parent ρ P i hi h]
  unfold StarEdge.mass
  rw [sum_comm (s := univ (α := V))]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : read v₀ i x = y <;> simp [e]

theorem root (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (hl : 0 < L) (y : V) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    (marginal v₀ p 0).p y = ρ.p y := by
  have he : StarEdge.Past (read v₀) 0 (fun _ : Tape L V => True) := fun _ _ _ => rfl
  have h := reveal v₀ (kernel v₀ parent ρ P) 0 hl _ he y
  simpa only [true_and,if_true,kernel,← sum_mul,Law.total,one_mul,marginal] using h

/-- Centering before applying the minorisation makes the contraction
    multiplicative in the stationary mass of the target vertex. -/
theorem column (p π : Law V) (q : V → ℝ) (b δ R : ℝ)
    (stat : mean π q = b) (minor : ∀ x, δ*b ≤ q x)
    (near : ∀ x, |p.p x - π.p x| ≤ R * π.p x) :
    |mean p q - b| ≤ ((1-δ)*R)*b := by
  have s : ∑ x, π.p x * (q x-δ*b) = b-δ*b := by
    unfold mean at stat
    simp only [mul_sub,sum_sub_distrib,← sum_mul,stat,π.total,one_mul]
  have e : ∑ x, (p.p x - π.p x)*(q x-δ*b) = mean p q-b := by
    simp only [sub_mul,sum_sub_distrib,s]
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul]
    ring
  rw [← e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, R*(π.p x*(q x-δ*b)) := by
      refine sum_le_sum fun x _ => ?_
      have h := sub_nonneg.mpr (minor x)
      rw [abs_mul,abs_of_nonneg h,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (near x) h
    _ = _ := by rw [← mul_sum,s]; ring

def two (P : V → Law V) (x y : V) := mean (P x) (fun z => (P z).p y)

theorem twice (p : Law V) (P : V → Law V) (y : V) :
    mean p (fun x => two P x y) =
      ∑ z, mean p (fun x => (P x).p z) * (P z).p y := by
  simp only [mean,two,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- A common-neighbour lower bound contracts the actual tree marginal
    across a child and grandchild, even with other branches interleaved. -/
theorem grandchild (v₀ : V) (parent : ℕ → ℕ) (ρ π : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (g : parent (parent i) < parent i)
    (k : ℕ) (a δ R : ℝ) (ha : 0 ≤ a)
    (common : ∀ x y, ∃ B : Finset V, k ≤ B.card ∧ ∀ z ∈ B, a ≤ (P x).p z ∧ a ≤ (P z).p y)
    (stat : ∀ y, mean π (fun x => (P x).p y) = π.p y)
    (minor : ∀ y, δ * π.p y ≤ k*(a*a)) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    (∀ x, |(marginal v₀ p (parent (parent i))).p x - π.p x| ≤ R * π.p x) →
    ∀ y, |(marginal v₀ p i).p y - π.p y| ≤ ((1-δ)*R)*π.p y := by
  intro p near y
  have s : mean π (fun x => two P x y) = π.p y := by
    rw [twice]
    simp only [stat]
    exact stat y
  have u (x : V) : δ * π.p y ≤ two P x y :=
    (minor y).trans (StarMix.twoStep (fun x z => (P x).p z) a k ha
      (fun x => (P x).pos) common x y)
  have c := column _ _ _ _ _ _ s u near
  rw [twice] at c
  have d (z : V) : (marginal v₀ p (parent i)).p z = mean (marginal v₀ p (parent (parent i))) (fun x => (P x).p z) :=
    propagation v₀ parent ρ P (parent i) (h.trans hi) g z
  simp_rw [← d] at c
  have dy : (marginal v₀ p i).p y = mean (marginal v₀ p (parent i)) (fun x => (P x).p y) :=
    propagation v₀ parent ρ P i hi h y
  rw [dy]
  exact c

end
end StarWalk


/- 
# Finite Azuma bound with a common stopping barrier
Erdős 743, bounded degree, STAR-P03. Rafael Jerônimo de Lima e Silva
(@rafajero) with Codex. Finite-kernel proof using Mathlib's exponential
convexity and hyperbolic cosine estimate. The state may include the clock.
-/

namespace StarStop
open StarWalk Finset Real
open scoped Classical
noncomputable section
variable {S V I : Type} [Fintype S] [Fintype V]

/-- Chord bound on the conditional exponential. -/
theorem chord (x t c : ℝ) (hc : 0 < c) (hx : |x| ≤ c) :
    exp (t*x) ≤ cosh (t*c) + x * ((exp (t*c)-exp (-(t*c)))/(2*c)) := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  let a := (c+x)/(2*c)
  let b := (c-x)/(2*c)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t*c)) (Set.mem_univ (-(t*c))) ha hb hab
  simp only [smul_eq_mul] at h
  have eq : a*(t*c)+b*(-(t*c)) = t*x := by unfold a b; field_simp; ring
  rw [eq] at h
  apply h.trans
  rw [cosh_eq]
  unfold a b
  apply le_of_eq
  field_simp
  ring

/-- Hoeffding's estimate for a finite centered increment.
    Only outcomes of positive probability need to obey the bound. -/
theorem hoeffding (q : Law V) (X : V → ℝ) (t c : ℝ) (hc : 0 < c)
    (center : mean q X = 0) (bounded : ∀ v, 0 < q.p v → |X v| ≤ c) :
    mean q (fun v => exp (t*X v)) ≤ exp ((t*c)^2/2) := by
  let k := (exp (t*c)-exp (-(t*c)))/(2*c)
  have h : mean q (fun v => exp (t*X v)) ≤
      mean q (fun v => cosh (t*c)+X v*k) := by
    refine sum_le_sum fun v _ => ?_
    rcases (q.pos v).eq_or_lt with e|lt
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (chord _ _ _ hc (bounded v lt)) lt.le
  apply h.trans
  unfold mean at center ⊢
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,q.total,center,one_mul,zero_mul,add_zero]
  exact cosh_le_exp_half_sq _

def bad (Y : I → S → ℝ) (R : S → ℝ) (s : S) : Prop :=
  ∃ i, R s ≤ |Y i s|

def stop (Y : I → S → ℝ) (R : S → ℝ) (U : ℕ → S → V → S)
    (j : ℕ) (s : S) (v : V) := if bad Y R s then s else U j s v

def change (U : ℕ → S → V → S) (g : S → ℝ) (j : ℕ) (s : S) (v : V) :=
  g (U j s v) - g s

/-- Control of the conditional mean by the increase in the barrier. -/
structure Control (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c : ℝ) (n : ℕ) : Prop where
  drift : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i v, 0 < (K j s).p v →
    |mean (K j s) (change U (Y i) j s)| ≤ R (U j s v) - R s
  noise : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i v, 0 < (K j s).p v →
    |change U (Y i) j s v - mean (K j s) (change U (Y i) j s)| ≤ c

omit [Fintype S] in
/-- One exponential step, simultaneously valid for both signs of t. -/
theorem step_mgf (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c t : ℝ) (n : ℕ)
    (hc : 0 < c) (ctl : Control K U Y R c n) (i : I) (j : ℕ) (hj : j < n) (s : S) :
    let f := fun x => exp (t*Y i x - |t| * R x)
    mean (K j s) (fun v => f (stop Y R U j s v)) ≤ f s * exp ((t*c)^2/2) := by
  intro f
  by_cases h : bad Y R s
  · have e : (fun v => f (stop Y R U j s v)) = fun _ : V => f s := by
      funext v; simp [stop,h]
    rw [e,mean_const]
    apply le_mul_of_one_le_right (exp_pos _).le
    exact Real.one_le_exp_iff.mpr (by positivity)
  let X := change U (Y i) j s
  let m := mean (K j s) X
  let Z := fun v => X v - m
  have cen : mean (K j s) Z = 0 := by
    simp only [mean,Z,mul_sub,sum_sub_distrib,← sum_mul,(K j s).total,one_mul]
    exact sub_self _
  have mg := hoeffding (K j s) Z t c hc cen (ctl.noise j hj s h i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mg (show 0 ≤ f s from (exp_pos _).le))
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rcases ((K j s).pos v).eq_or_lt with e|lt
  · simp only [← e,zero_mul,mul_zero,le_refl]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ lt.le
  have b : t*m ≤ |t| * (R (U j s v) - R s) :=
    (le_abs_self (t*m)).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ctl.drift j hj s h i v lt) (abs_nonneg t))
  simp only [f,stop,if_neg h,← exp_add,Real.exp_le_exp,Z,X,change]
  linarith

theorem mgf (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c t : ℝ) (n : ℕ)
    (hc : 0 < c) (ctl : Control K U Y R c n) (i : I) (s₀ : S) (j : ℕ) (hj : j ≤ n) :
    mean (run (pureLaw s₀) K (stop Y R U) j) (fun x => exp (t*Y i x - |t| * R x)) ≤
      exp (t*Y i s₀ - |t| * R s₀ + j*((t*c)^2/2)) := by
  induction j with
  | zero => simp [run,mean_pure]
  | succ j ih =>
    have old := ih (by omega)
    rw [evolve,Nat.cast_succ,add_mul,one_mul,← add_assoc,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right old (exp_pos _).le)
    unfold mean
    rw [sum_mul]
    refine sum_le_sum fun s _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (step_mgf K U Y R c t n hc ctl i j hj s)
      ((run (pureLaw s₀) K (stop Y R U) j).pos s)


variable [Fintype I] (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)

def stopped (j : ℕ) := run (pureLaw s₀) K (stop Y R U) j

omit [Fintype I] in
theorem two_sides (p : Law S) (i : I) (t : ℝ) (ht : 0 ≤ t) :
    StarEdge.mass p.p (fun s => R s ≤ |Y i s|) ≤
    mean p (fun s => exp (t*Y i s - |t| * R s)) +
    mean p (fun s => exp (-t*Y i s - |-t| * R s)) := by
  unfold StarEdge.mass mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  simp only [abs_neg,abs_of_nonneg ht,← mul_add]
  split
  next h =>
    apply le_mul_of_one_le_right (p.pos s)
    rcases le_abs.mp h with e|e
    · exact (Real.one_le_exp_iff.mpr (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left e ht))).trans (le_add_of_nonneg_right (exp_pos _).le)
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [Real.one_le_exp_iff]
    nlinarith
  exact mul_nonneg (p.pos s) (by positivity)

/-- No union bound over time is needed. An exit is absorbing. -/
theorem azuma (c u t : ℝ) (n : ℕ) (hc : 0 < c) (ht : 0 ≤ t)
    (ctl : Control K U Y R c n) (start : ∀ i, |Y i s₀| + u ≤ R s₀) :
    StarEdge.mass (stopped K U Y R s₀ n).p (bad Y R) ≤
    Fintype.card I * (2 * exp (-t*u + n*((t*c)^2/2))) := by
  let p := stopped K U Y R s₀ n
  refine (StarEdge.cover p.pos univ (bad Y R) (fun i s => R s ≤ |Y i s|)
    (fun s ⟨i,hi⟩ => ⟨i,mem_univ _,hi⟩)).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => (two_sides Y R p i t ht).trans ?_
  rw [two_mul]
  refine add_le_add ((mgf K U Y R c t n hc ctl i s₀ n le_rfl).trans ?_)
    ((mgf K U Y R c (-t) n hc ctl i s₀ n le_rfl).trans ?_)
  · rw [Real.exp_le_exp,abs_of_nonneg ht]
    have h := mul_le_mul_of_nonneg_left
      ((add_le_add_left (le_abs_self (Y i s₀)) u).trans (start i)) ht
    linarith
  rw [Real.exp_le_exp,abs_neg,abs_of_nonneg ht,neg_mul,neg_mul t c,neg_sq]
  have h := mul_le_mul_of_nonneg_left
    ((add_le_add_left (neg_le_abs (Y i s₀)) u).trans (start i)) ht
  linarith

def incoming (j : ℕ) :=
  mean (stopped K U Y R s₀ j) fun s =>
    if bad Y R s then 0 else mean (K j s) (fun v => if bad Y R (U j s v) then 1 else 0)

omit [Fintype I] in
theorem first_exit (n : ℕ) :
    StarEdge.mass (stopped K U Y R s₀ n).p (bad Y R) =
    (if bad Y R s₀ then 1 else 0) + ∑ j ∈ range n, incoming K U Y R s₀ j := by
  induction n with
  | zero => simp [mass_mean,stopped,run,mean_pure]
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,← ih,mass_mean,mass_mean]
    unfold incoming stopped
    rw [evolve]
    unfold mean
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases b : bad Y R s <;> simp [stop,b,(K n s).total]

theorem stopped_bound (c u : ℝ) (n : ℕ) (hc : 0 < c) (hu : 0 < u) (hn : 0 < n)
    (ctl : Control K U Y R c n) (start : ∀ i, |Y i s₀| + u ≤ R s₀) :
    ∑ j ∈ range n, incoming K U Y R s₀ j ≤
      Fintype.card I * (2 * exp (-(u^2)/(2*n*c^2))) := by
  have safe : ¬bad Y R s₀ := fun ⟨i,hi⟩ => by linarith [start i]
  have h := azuma K U Y R s₀ c u (u/(n*c^2)) n hc (by positivity) ctl start
  rw [first_exit,if_neg safe,zero_add] at h
  have hn' : 0 < (n : ℝ) := by positivity
  have e : -(u/(n*c^2))*u + n*((u/(n*c^2)*c)^2/2) = -(u^2)/(2*n*c^2) := by
    field_simp
    ring
  rwa [e] at h


omit [Fintype I] [Fintype S] in
/-- Control from the number of points deleted from each test.
    m is the old free size, l the block size, f the old free proportion. -/
theorem normalized (q : Law V) (X D : V → ℝ) (m l f e : ℝ)
    (hm : l < m) (_hl : 0 ≤ l)
    (eq : ∀ v, 0 < q.p v → X v = (m*f-D v)/(m-l)-f)
    (bounds : ∀ v, 0 < q.p v → 0 ≤ D v ∧ D v ≤ l)
    (dr : |mean q D - l*f| ≤ e) :
    |mean q X| ≤ e/(m-l) ∧ ∀ v, 0 < q.p v → |X v - mean q X| ≤ l/(m-l) := by
  have hd := sub_pos.mpr hm
  have eX (v : V) (h : 0 < q.p v) : X v = (l*f-D v)/(m-l) := by
    rw [eq v h]; field_simp; ring
  have avg : mean q X = (l*f-mean q D)/(m-l) := by
    have a : mean q X = mean q (fun v => (l*f-D v)/(m-l)) := by
      refine sum_congr rfl fun v _ => ?_
      rcases (q.pos v).eq_or_lt with h|h
      · simp [← h]
      rw [eX v h]
    rw [a]
    simp only [mean,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,q.total,one_mul]
  rw [avg]
  constructor
  · rw [abs_div,abs_of_pos hd,abs_sub_comm]
    exact div_le_div_of_nonneg_right dr hd.le
  intro v hv
  have low : 0 ≤ mean q D := by
    refine sum_nonneg fun w _ => ?_
    rcases (q.pos w).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (bounds w h).1
  have high : mean q D ≤ l := by
    conv_rhs => rw [← mean_const q l]
    refine sum_le_sum fun w _ => ?_
    rcases (q.pos w).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (bounds w h).2 h.le
  rw [eX v hv,← sub_div,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  obtain ⟨a,b⟩ := bounds v hv
  rw [abs_le]
  constructor <;> linarith

omit [Fintype I] [Fintype S] in
/-- This hypothesis only concerns the good states and the one-block deletion law. -/
theorem from_deletions (c : ℝ) (n : ℕ)
    (step : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i, ∃ (D : V → ℝ) (m l f e : ℝ),
      l < m ∧ 0 ≤ l ∧
      (∀ v, 0 < (K j s).p v → change U (Y i) j s v = (m*f-D v)/(m-l)-f) ∧
      (∀ v, 0 < (K j s).p v → 0 ≤ D v ∧ D v ≤ l) ∧
      |mean (K j s) D - l*f| ≤ e ∧
      (∀ v, 0 < (K j s).p v → e/(m-l) ≤ R (U j s v) - R s) ∧
      l/(m-l) ≤ c) :
    Control K U Y R c n := by
  constructor <;> intro j hj s hs i v hv <;>
    obtain ⟨D,m,l,f,e,hm,hl,eq,b,d,g,z⟩ := step j hj s hs i
  · exact (normalized _ _ _ _ _ _ _ hm hl eq b d).1.trans (g v hv)
  exact ((normalized _ _ _ _ _ _ _ hm hl eq b d).2 v hv).trans z

/-- Number of distinct elements of A hit by the proposed block. -/
def removed (X : ℕ → S → V) (l : ℕ) (A : Finset V) (s : S) : ℝ :=
  ∑ x ∈ A, if StarEdge.hit X l x s then (1 : ℝ) else 0

omit [Fintype V] [Fintype I] in
theorem test_drift (p : Law S) (X : ℕ → S → V) (l : ℕ) (A : Finset V)
    (r a : ℝ) (e : ℕ → ℝ) (hr : 0 ≤ r)
    (cap : StarEdge.Cap p.p X l r) (small : StarEdge.pairs l * r < 1)
    (ok : 0 < StarEdge.mass p.p (fun s => ¬StarEdge.clash X l s))
    (raw : ∀ x ∈ A, ∀ i < l, |StarEdge.mass p.p (fun w => X i w = x) - a| ≤ e i) :
    |mean (reject p (StarEdge.clash X l) ok) (removed X l A) - l*(A.card*a)| ≤
    A.card * (l * (r * (StarEdge.pairs l * r) / (1 - StarEdge.pairs l * r)) +
      ∑ i ∈ range l, e i) := by
  let q := reject p (StarEdge.clash X l) ok
  have eq : mean q (removed X l A) =
      ∑ x ∈ A, StarEdge.accepted p.p (StarEdge.clash X l) (StarEdge.hit X l x) := by
    simp only [mean,removed,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← accepted_law p _ ok,mass_mean]
    rfl
  rw [eq,mul_left_comm (l : ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib,
    ← nsmul_eq_mul A.card,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
    StarEdge.hit_bound p.pos p.total hr cap small x a e (raw x hx))


omit [Fintype V] [Fintype I] [Fintype S] in
theorem removed_range (X : ℕ → S → V) (l : ℕ) (A : Finset V) (s : S) :
    0 ≤ removed X l A s ∧ removed X l A s ≤ l := by
  have sub : A.filter (fun x => StarEdge.hit X l x s) ⊆ (range l).image (fun j => X j s) := by
    intro x hx
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨i,mem_range.mpr hi,e⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_range] at h
  unfold removed
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ⟨by positivity,by exact_mod_cast h⟩

/-- A history of positive-weight choices in the original, unfrozen process. -/
def safeTrace : ℕ → S → Prop
  | 0, s => s = s₀ ∧ ¬bad Y R s
  | j+1, s => ¬bad Y R s ∧ ∃ x v, safeTrace j x ∧ 0 < (K j x).p v ∧ U j x v = s

omit [Fintype I] [Fintype S] [Fintype V] in
theorem positive_term {T : Type} [Fintype T] (f : T → ℝ) (h : 0 < ∑ x, f x) :
    ∃ x, 0 < f x := by
  by_contra! e
  exact (not_lt.mpr (sum_nonpos fun x _ => e x)) h

omit [Fintype I] in
theorem recover (n : ℕ) (s : S) (good : ¬bad Y R s)
    (pos : 0 < (stopped K U Y R s₀ n).p s) : safeTrace K U Y R s₀ n s := by
  induction n generalizing s with
  | zero =>
    simp [stopped,run,pureLaw] at pos
    by_cases e : s₀ = s
    · exact ⟨e.symm,good⟩
    simp [e] at pos
  | succ j ih =>
    let q := stopped K U Y R s₀ j
    change 0 < ∑ x, q.p x * ∑ v, (K j x).p v *
      (if stop Y R U j x v = s then 1 else 0) at pos
    obtain ⟨x,hx⟩ := positive_term _ pos
    have px : 0 < q.p x := (q.pos x).lt_of_ne fun e => by rw [← e,zero_mul] at hx; exact lt_irrefl _ hx
    obtain ⟨v,hv⟩ := positive_term _ (pos_of_mul_pos_right hx px.le)
    by_cases eq : stop Y R U j x v = s
    · have gx : ¬bad Y R x := by
        intro b
        simp [stop,b] at eq
        exact good (eq ▸ b)
      simp only [if_pos eq,mul_one] at hv
      exact ⟨good,x,v,ih _ gx px,hv,by simpa [stop,gx] using eq⟩
    simp [eq] at hv

theorem safe_exists (c u : ℝ) (n : ℕ) (hc : 0 < c) (hu : 0 < u) (hn : 0 < n)
    (ctl : Control K U Y R c n) (start : ∀ i, |Y i s₀| + u ≤ R s₀)
    (small : (Fintype.card I : ℝ) * (2 * exp (-(u^2)/(2*n*c^2))) < 1) :
    ∃ s, safeTrace K U Y R s₀ n s := by
  let p := stopped K U Y R s₀ n
  have h : StarEdge.mass p.p (bad Y R) < 1 := by
    have safe : ¬bad Y R s₀ := fun ⟨i,hi⟩ => by linarith [start i]
    unfold p
    rw [first_exit,if_neg safe,zero_add]
    exact (stopped_bound K U Y R s₀ c u n hc hu hn ctl start).trans_lt small
  have eq := StarEdge.split_mass p.p (bad Y R) (fun _ => True)
  simp only [true_and,show StarEdge.mass p.p (fun _ => True) = 1 by
    simp [StarEdge.mass,p.total]] at eq
  have pos : 0 < StarEdge.mass p.p (fun x => ¬bad Y R x) := by linarith
  unfold StarEdge.mass at pos
  obtain ⟨x,hx⟩ := positive_term _ pos
  by_cases b : bad Y R x
  · simp [b] at hx
  exact ⟨x,recover K U Y R s₀ n x b (by simpa [b] using hx)⟩

/-- The barrier can be chosen in advance by a deterministic recursion. -/
theorem barrier (r a b : ℕ → ℝ) (hr : 0 ≤ r 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (step : ∀ j, r (j+1) ≤ (1+b j)*r j + a j) (n : ℕ) :
    r n ≤ exp (∑ j ∈ range n, b j) * (r 0 + ∑ j ∈ range n, a j) := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ,exp_add,← add_assoc (r 0),mul_add]
    have h := sum_nonneg (s := range j) fun i _ => hb i
    have k := sum_nonneg (s := range j) fun i _ => ha i
    apply (step j).trans
    apply add_le_add
    · calc
        _ ≤ (1+b j)*(exp (∑ i ∈ range j, b i)*(r 0+∑ i ∈ range j, a i)) :=
          mul_le_mul_of_nonneg_left ih (by linarith [hb j])
        _ ≤ exp (b j)*(exp (∑ i ∈ range j, b i)*(r 0+∑ i ∈ range j, a i)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (b j)]) (by positivity)
        _ = _ := by ring
    exact le_mul_of_one_le_left (ha j) (by rw [← exp_add,Real.one_le_exp_iff]; exact add_nonneg h (hb j))

end
end StarStop



namespace StarCut
open Finset
open scoped Classical
variable (p : ℕ → ℕ)

inductive Below : ℕ → ℕ → Prop
| self (i : ℕ) : Below i i
| down {i j : ℕ} (lt : p j < j) (h : Below i (p j)) : Below i j

variable {p}
theorem prior {x y : ℕ} (h : Below p x y) : x ≤ y := by
  induction h with
  | self => exact le_rfl
  | down lt _ ih => exact ih.trans lt.le

def Closed (p : ℕ → ℕ) (S : Finset ℕ) :=
  0 ∈ S ∧ ∀ x ∈ S, x ≠ 0 → p x ∈ S ∧ p x < x

noncomputable def cone (p : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  S.filter (Below p x)

noncomputable def children (p : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  S.filter (fun y => p y = x ∧ x < y)

theorem first {S : Finset ℕ} (cl : Closed p S) {x y : ℕ}
    (h : Below p x y) (hy : y ∈ S) :
    y = x ∨ ∃ z ∈ children p S x, Below p z y := by
  induction h with
  | self => exact Or.inl rfl
  | @down j lt _ ih =>
    right
    rcases ih (cl.2 j hy (by omega)).1 with e|⟨z,hz,b⟩
    · exact ⟨j,mem_filter.mpr ⟨hy,e,by omega⟩,.self _⟩
    exact ⟨z,hz,.down lt b⟩

theorem allRoot {S : Finset ℕ} (cl : Closed p S) (y : ℕ) (hy : y ∈ S) :
    Below p 0 y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases b : y = 0
    · subst y; exact .self _
    obtain ⟨u,t⟩ := cl.2 y hy b
    exact .down t (ih _ t u)

theorem bound {S : Finset ℕ} (cl : Closed p S) {x d K : ℕ}
    (deg : (children p S x).card ≤ d)
    (light : ∀ z ∈ children p S x, (cone p S z).card < K) :
    (cone p S x).card ≤ 1+d*K := by
  have sub : cone p S x ⊆ insert x ((children p S x).biUnion (cone p S)) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    rcases first cl b a with e|⟨z,hz,h⟩
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨a,h⟩⟩))
  have s := sum_le_sum (s := children p S x) fun z hz => (light z hz).le
  rw [sum_const,smul_eq_mul] at s
  have b := (card_biUnion_le.trans s).trans (Nat.mul_le_mul_right K deg)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

/-- A derivation is read from the initial block to the last appended block.
The second index counts only noninitial blocks. -/
inductive Schedule (p : ℕ → ℕ) (d K : ℕ) : Finset ℕ → ℕ → Prop
| start {S} (cl : Closed p S) (small : S.card ≤ 1+d*K) : Schedule p d K S 0
| push {S B q x} (prev : Schedule p d K S q)
    (dis : Disjoint S B) (lo : K ≤ B.card) (hi : B.card ≤ 1+d*K)
    (r : x ∈ B) (out : p x ∈ S) (lt : p x < x)
    (inside : ∀ y ∈ B, y ≠ x → p y ∈ B ∧ p y < y) :
    Schedule p d K (S ∪ B) (q+1)

theorem splitTree (S : Finset ℕ) (cl : Closed p S) (d K : ℕ)
    (deg : ∀ i, (children p S i).card ≤ d) :
    ∃ q, Schedule p d K S q ∧ q*K < S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let H := S.filter fun i => 0 < i ∧ K ≤ (cone p S i).card
    by_cases ex : H.Nonempty
    · let x := H.max' ex
      obtain ⟨hx,nz,big⟩ := mem_filter.mp (show x ∈ H from max'_mem _ _)
      let B := cone p S x
      have root : x ∈ B := mem_filter.mpr ⟨hx,.self _⟩
      have sub : B ⊆ S := filter_subset _ _
      have light : ∀ z ∈ children p S x, (cone p S z).card < K := by
        intro z hz
        obtain ⟨u,_,l⟩ := mem_filter.mp hz
        by_contra! h
        exact (not_le.mpr l) (le_max' H z (mem_filter.mpr ⟨u,by omega,h⟩))
      have small := bound cl (deg x) light
      have rest : Closed p (S \ B) := by
        constructor
        · exact mem_sdiff.mpr ⟨cl.1,fun h => (not_le.mpr nz) (prior (mem_filter.mp h).2)⟩
        intro y hy y0
        obtain ⟨s,n⟩ := mem_sdiff.mp hy
        obtain ⟨a,b⟩ := cl.2 y s y0
        exact ⟨mem_sdiff.mpr ⟨a,fun h => n (mem_filter.mpr
          ⟨s,.down b (mem_filter.mp h).2⟩)⟩,b⟩
      obtain ⟨q,sched,nb⟩ := ih (S \ B)
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 root⟩ rest (fun i =>
          (card_le_card (show children p (S \ B) i ⊆ children p S i from
            fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,
              (mem_filter.mp h).2⟩)).trans (deg i))
      obtain ⟨hp,l⟩ := cl.2 x hx nz.ne'
      have out : p x ∈ S \ B :=
        mem_sdiff.mpr ⟨hp,fun h => (not_le.mpr l) (prior (mem_filter.mp h).2)⟩
      have inside : ∀ y ∈ B, y ≠ x → p y ∈ B ∧ p y < y := by
        intro y hy ne
        obtain ⟨a,b⟩ := mem_filter.mp hy
        cases b with
        | self => exact (ne rfl).elim
        | down lt h => exact ⟨mem_filter.mpr ⟨(cl.2 _ a (by omega)).1,h⟩,lt⟩
      have t := Schedule.push sched sdiff_disjoint (B := B) big small root out l inside
      rw [sdiff_union_of_subset sub] at t
      rw [card_sdiff_of_subset sub] at nb
      refine ⟨q+1,t,?_⟩
      change K ≤ B.card at big
      rw [Nat.add_mul,one_mul]; omega
    have light : ∀ z ∈ children p S 0, (cone p S z).card < K := by
      intro z hz
      obtain ⟨u,_,l⟩ := mem_filter.mp hz
      exact lt_of_not_ge fun h => ex ⟨z,mem_filter.mpr ⟨u,l,h⟩⟩
    have eq : cone p S 0 = S := filter_true_of_mem (allRoot cl)
    have b := bound cl (deg 0) light
    rw [eq] at b
    exact ⟨0,.start cl b,by simpa using card_pos.mpr (show S.Nonempty from ⟨0,cl.1⟩)⟩

theorem shallow {S : Finset ℕ} {r d : ℕ} (f : ℕ → ℕ)
    (step : ∀ i ∈ S, i ≠ r → p i ∈ S ∧ p i < i ∧ f i = f (p i)+1)
    (deg : ∀ i, (children p S i).card ≤ d) (R : ℕ) :
    (S.filter fun i => f i < R).card ≤ (d+1)^R := by
  induction R with
  | zero => simp
  | succ R ih =>
    let A := S.filter fun i => f i < R
    have sub : (S.filter fun i => f i < R+1) ⊆ insert r (A.biUnion (children p S)) := by
      intro i h
      obtain ⟨a,b⟩ := mem_filter.mp h
      by_cases e : i = r
      · exact mem_insert.mpr (.inl e)
      obtain ⟨s,t,u⟩ := step i a e
      exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨p i,mem_filter.mpr ⟨s,by omega⟩,
        mem_filter.mpr ⟨a,rfl,t⟩⟩))
    have b := card_biUnion_le.trans (sum_le_sum (s := A) fun i _ => deg i)
    rw [sum_const,smul_eq_mul] at b
    have v := b.trans (Nat.mul_le_mul_right d ih)
    have u : 0 < (d+1)^R := by positivity
    rw [pow_succ,Nat.mul_add,Nat.mul_one]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
end StarCut


/- 
Finite block sampling for Erdős 743, bounded degree, R2.H1.R1.H1.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
V labels the free vertices during one block. No asymptotic packing asserted.
-/
namespace StarLocal
open Finset StarWalk StarStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
abbrev size (V : Type) [Fintype V] : ℝ := Fintype.card V

structure Window (V : Type) [Fintype V] where
  N : V → Finset V
  sym : ∀ x y, y ∈ N x ↔ x ∈ N y
  β : ℝ
  D : ℝ
  θ : ℝ
  k : ℕ
  pos : 0 < size V
  db : 0 < β
  low : β ≤ D - θ
  spread : ∀ x, |((N x).card : ℝ) - D * size V| ≤ θ * size V
  co : ∀ x y, k ≤ (N x ∩ N y).card

namespace Window
variable (w : Window V)
def r := 1 / (w.β * size V)
def δ := (w.k : ℝ) * w.β / size V

theorem deg (x : V) : w.β * size V ≤ ((w.N x).card : ℝ) := by
  have h := (abs_le.mp (w.spread x)).1
  linarith [mul_le_mul_of_nonneg_right w.low w.pos.le]

theorem live (x : V) : (w.N x).Nonempty := by
  apply card_pos.mp
  exact_mod_cast (mul_pos w.db w.pos).trans_le (w.deg x)

theorem volume :
    w.β * size V ^ 2 ≤ vol w.N ∧ vol w.N ≤ size V ^ 2 ∧
    |vol w.N - w.D * size V ^ 2| ≤ w.θ * size V ^ 2 := by
  have a := sum_le_sum (s := univ) fun x _ => w.deg x
  have b := sum_le_sum (s := univ) fun x _ =>
    (show ((w.N x).card : ℝ) ≤ size V by exact_mod_cast card_le_univ _)
  have c := (abs_sum_le_sum_abs (fun x => ((w.N x).card : ℝ) - w.D * size V) univ).trans
    (sum_le_sum fun x _ => w.spread x)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at a b c
  change |vol w.N - size V * (w.D * size V)| ≤ size V * (w.θ * size V) at c
  rw [show size V * (w.D * size V) = w.D * size V ^ 2 by ring,
      show size V * (w.θ * size V) = w.θ * size V ^ 2 by ring] at c
  exact ⟨by unfold vol size; linarith, by unfold vol size; linarith,c⟩

theorem vpos : 0 < vol w.N :=
  (mul_pos w.db (pow_pos w.pos 2)).trans_le w.volume.1

def π := degreeLaw w.N w.vpos
def P := walk w.N w.live
theorem capπ (x : V) : w.π.p x ≤ w.r := by
  have hm := w.pos
  have hb := w.db
  change ((w.N x).card : ℝ) / vol w.N ≤ 1 / (w.β * size V)
  rw [div_le_div_iff₀ w.vpos (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right
    (show ((w.N x).card : ℝ) ≤ size V by exact_mod_cast card_le_univ _)
    (by positivity)).trans (by linarith [w.volume.1])

theorem flat (x : V) : |w.π.p x - 1 / size V| ≤ 2 * w.θ * w.r := by
  have hm := w.pos
  have hb := w.db
  have hθ : 0 ≤ w.θ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (w.spread x)) hm
  have d := abs_le.mp (w.spread x)
  have e := abs_le.mp w.volume.2.2
  change |((w.N x).card : ℝ) / vol w.N - 1 / size V| ≤ 2*w.θ*(1/(w.β*size V))
  have hv := w.vpos
  rw [show ((w.N x).card : ℝ)/vol w.N - 1/size V = (((w.N x).card : ℝ)*size V - vol w.N)/(vol w.N*size V) by field_simp,abs_div,abs_of_pos (mul_pos hv hm),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*w.θ*size V^2 := by
      rw [abs_le]; constructor <;>
        linarith [mul_le_mul_of_nonneg_right d.1 hm.le,mul_le_mul_of_nonneg_right d.2 hm.le]
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left w.volume.1 hθ]

theorem minor (x : V) : w.δ * w.π.p x ≤ w.k * ((1/size V)*(1/size V)) := by
  have hm := w.pos
  have hb := w.db
  unfold δ
  refine (mul_le_mul_of_nonneg_left (w.capπ x) (by positivity)).trans_eq ?_
  unfold r
  field_simp

theorem common (x y : V) :
    ∃ B : Finset V, w.k ≤ B.card ∧ ∀ z ∈ B, 1/size V ≤ (w.P x).p z ∧
      1/size V ≤ (w.P z).p y := by
  have lb (u v : V) (h : v ∈ w.N u) : 1/size V ≤ (w.P u).p v := by
    simp only [P,walk,uniform,if_pos h]
    exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr (w.live u))
      (by exact_mod_cast card_le_univ _)
  refine ⟨_,w.co x y,fun z hz => ?_⟩
  exact ⟨lb x z (mem_inter.mp hz).1,lb z y ((w.sym y z).mp (mem_inter.mp hz).2)⟩

theorem seed (ρ : Law V) (h : ∀ x, ρ.p x ≤ w.r) (x : V) :
    |ρ.p x - w.π.p x| ≤ (1/w.β^2)*w.π.p x := by
  have hm := w.pos
  have hb := w.db
  have hv := w.vpos
  calc
    _ ≤ w.r := by rw [abs_le]; constructor <;> linarith [h x,w.capπ x,ρ.pos x,w.π.pos x]
    _ ≤ _ := by
      change 1/(w.β*size V) ≤ 1/w.β^2 * (((w.N x).card : ℝ)/vol w.N)
      field_simp
      nlinarith [w.volume.2.1,mul_le_mul_of_nonneg_right (w.deg x) hm.le]

theorem external (A : Finset V) (ha : w.β * size V ≤ (A.card : ℝ)) :
    ∃ h : A.Nonempty, ∀ x, (uniform A h).p x ≤ w.r := by
  have h := mul_pos w.db w.pos
  refine ⟨card_pos.mp (by exact_mod_cast h.trans_le ha),fun x => ?_⟩
  simp only [uniform,r]
  split
  · exact one_div_le_one_div_of_le h ha
  · exact (one_div_pos.mpr h).le

structure Order (L : ℕ) where
  par : ℕ → ℕ
  depth : ℕ → ℕ
  zero : depth 0 = 0
  prior : ∀ i, 0 < i → i < L → par i < i
  inc : ∀ i, 0 < i → i < L → depth i = depth (par i) + 1

variable (o : Order L) (v : V) (ρ : Law V)
def raw := paths v (kernel (L := L) v o.par ρ w.P) L
def rel (B : ℝ) (i : ℕ) := (1-w.δ)^(o.depth i / 2) * B

theorem decay (B : ℝ) (rootNear : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x)
    (i : ℕ) (hi : i < L) (y : V) :
    |(marginal v (w.raw o v ρ) i).p y - w.π.p y| ≤ w.rel o B i * w.π.p y := by
  have st := stationary w.N w.live w.vpos w.sym
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    by_cases h0 : i = 0
    · subst i
      unfold raw
      rw [root v o.par ρ w.P hi,rel,o.zero]
      simpa using rootNear y
    have h := o.prior i (by omega) hi
    have d := o.inc i (by omega) hi
    by_cases hp : o.par i = 0
    · have z : w.rel o B i = B := by simp [rel,d,hp,o.zero]
      rw [z]
      unfold raw
      rw [propagation v o.par ρ w.P i hi h y]
      have c := column (marginal v (w.raw o v ρ) (o.par i)) w.π
        (fun x => (w.P x).p y) (w.π.p y) 0 B (st y)
        (fun x => by simpa using (w.P x).pos y) (by
          intro x
          simpa only [hp,rel,o.zero,Nat.zero_div,pow_zero,one_mul] using ih _ h (h.trans hi) x)
      simpa only [sub_zero,one_mul,raw] using c
    have g := o.prior (o.par i) (by omega) (h.trans hi)
    have dd : o.depth i / 2 = o.depth (o.par (o.par i)) / 2 + 1 := by
      rw [d,o.inc _ (by omega) (h.trans hi)]; omega
    have eq : w.rel o B i = (1-w.δ)*w.rel o B (o.par (o.par i)) := by
      unfold rel; rw [dd,pow_succ]; ring
    rw [eq]
    exact grandchild v o.par ρ w.π w.P i hi h g w.k (1/size V) w.δ _
      (one_div_pos.mpr w.pos).le w.common st w.minor
      (ih _ (g.trans h) (g.trans (h.trans hi))) y
end Window
end
end StarLocal

namespace StarLocal
open Finset StarWalk StarStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}

theorem witness (p : Law V) (E : V → Prop) (x : V) (hx : 0 < p.p x) (ex : E x) :
    0 < StarEdge.mass p.p E := by
  unfold StarEdge.mass
  exact sum_pos' (fun i _ => by split <;> simp [p.pos]) ⟨x,mem_univ _,by simpa [ex]⟩

def used (a : Tape L V) := univ.image a

omit [Fintype V] in
theorem used_iff (v : V) (a : Tape L V) (x : V) :
    x ∈ used a ↔ StarEdge.hit (read v) L x a := by
  simp only [used,mem_image,mem_univ,true_and,StarEdge.hit]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,i.isLt,by simp [StarWalk.read]⟩
  rintro ⟨i,hi,h⟩
  exact ⟨⟨i,hi⟩,by simpa [StarWalk.read,hi] using h⟩

omit [Fintype V] in
theorem distinct (v : V) (a : Tape L V) (hc : ¬StarEdge.clash (read v) L a) :
    Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hc ⟨j,j.isLt,i,h,by simpa [StarWalk.read] using e.symm⟩).elim
  · exact Fin.ext h
  exact (hc ⟨i,i.isLt,j,h,by simpa [StarWalk.read] using e⟩).elim

def after (A : Finset V) (a : Tape L V) :=
  ((A \ used a).card : ℝ) / ((univ \ used a).card : ℝ) - A.card / size V

theorem deletion (v : V) (A : Finset V) (a : Tape L V) (inj : Function.Injective a) :
    ((univ \ used a).card : ℝ) = size V - L ∧
    ((A \ used a).card : ℝ) = A.card - removed (read v) L A a := by
  have he (S : Finset V) : ((S \ used a).card : ℝ) = S.card - ((S ∩ used a).card : ℝ) := by
    rw [show S \ used a = S \ (S ∩ used a) by ext; simp,
        card_sdiff_of_subset inter_subset_left,Nat.cast_sub (card_le_card inter_subset_left)]
  rw [he,he,univ_inter,removed,sum_boole,
      show A.filter (fun x => StarEdge.hit (read v) L x a) = A ∩ used a by
        ext; simp [used_iff v]]
  simp [used,card_image_of_injective _ inj,size]

namespace Window
variable (w : Window V) (o : Order L) (v : V) (ρ : Law V)

theorem delta_le (x : V) : w.δ ≤ 1 := by
  have m := w.pos
  have b : w.β ≤ 1 := by
    apply le_of_mul_le_mul_right _ m
    rw [one_mul]
    exact (w.deg x).trans (by exact_mod_cast card_le_univ _)
  rw [δ,div_le_iff₀ m,one_mul]
  exact (mul_le_of_le_one_right (by positivity) b).trans
    (by exact_mod_cast (w.co x x).trans (card_le_univ _))

def err (B : ℝ) (i : ℕ) := (w.rel o B i + 2*w.θ)*w.r

theorem atoms (B : ℝ) (hb : 0 ≤ B)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x) (i : ℕ) (hi : i < L) (y : V) :
    |StarEdge.mass (w.raw o v ρ).p (fun a => read v i a = y) - 1/size V| ≤
      w.err o B i := by
  have h : 0 ≤ w.rel o B i := mul_nonneg (pow_nonneg (sub_nonneg.mpr (w.delta_le y)) _) hb
  rw [err,add_mul]
  exact (abs_sub_le _ (w.π.p y) _).trans (add_le_add
    ((w.decay o v ρ B near i hi y).trans
    (mul_le_mul_of_nonneg_left (w.capπ y) h)) (w.flat y))

theorem limit (rootCap : ∀ x, ρ.p x ≤ w.r) :
    StarEdge.Cap (w.raw o v ρ).p (read v) L w.r :=
  tree_cap v o.par ρ w.N w.live w.r rootCap
    (fun x => one_div_le_one_div_of_le (mul_pos w.db w.pos) (w.deg x))

variable (rootCap : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L * w.r < 1)
def sample (rootCap : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L * w.r < 1) :=
  reject (w.raw o v ρ) (StarEdge.clash (read v) L)
    (feasible _ v w.r (one_div_pos.mpr (mul_pos w.db w.pos)).le
      (w.limit o v ρ rootCap) small)

include rootCap small
theorem support (a : Tape L V) (ha : 0 < (w.sample o v ρ rootCap small).p a) :
    Function.Injective a ∧
    (∀ h : 0 < L, 0 < ρ.p (a ⟨0,h⟩)) ∧
    ∀ i < L, 0 < i → read v i a ∈ w.N (read v (o.par i) a) := by
  have good : ¬StarEdge.clash (read v) L a := by
    by_contra h
    simp [sample,reject,h] at ha
  have pos : 0 < (w.raw o v ρ).p a := by
    by_contra! h
    have eq := le_antisymm h ((w.raw o v ρ).pos _)
    simp [sample,reject,eq] at ha
  refine ⟨distinct v a good,?_,?_⟩
  · intro h
    have z : 0 < (marginal v (w.raw o v ρ) 0).p (a ⟨0,h⟩) :=
      witness _ _ a pos (by simp [StarWalk.read,h])
    unfold raw at z
    rw [root v o.par ρ w.P h] at z
    exact z
  intro i hi hp
  have z := witness (w.raw o v ρ)
    (fun b => read v (o.par i) b = read v (o.par i) a ∧ read v i b = read v i a)
    a pos ⟨rfl,rfl⟩
  unfold raw at z
  rw [joint v o.par ρ w.P i hi (o.prior i hp hi)] at z
  by_contra h
  simp [P,walk,uniform,h] at z

def bill (B : ℝ) := (L : ℝ)*(w.r*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r)) +
  ∑ i ∈ range L, w.err o B i

theorem block (B : ℝ) (hb : 0 ≤ B)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x) (hl : (L : ℝ) < size V) (A : Finset V) :
    let q := w.sample o v ρ rootCap small
    |mean q (after (L := L) A)| ≤ A.card*w.bill o B/(size V-L) ∧
    ∀ a, 0 < q.p a → |after A a - mean q (after A)| ≤ L/(size V-L) := by
  have dr := test_drift (w.raw o v ρ) (read v) L A w.r (1/size V) (w.err o B)
    (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rootCap) small
    (feasible _ _ _ (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rootCap) small)
    (fun x _ i hi => w.atoms o v ρ B hb near i hi x)
  refine normalized _ _ (removed (read v) L A) _ _ (A.card/size V) _
    hl (by positivity) ?_ (fun a _ => removed_range _ _ _ _) ?_
  · intro a ha
    obtain ⟨u,t⟩ := deletion v A a (w.support o v ρ rootCap small a ha).1
    unfold after
    rw [u,t,mul_div_cancel₀ _ w.pos.ne']
  simpa only [mul_one_div,bill,sample] using dr

theorem retention (B : ℝ) (hb : 0 ≤ B)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x) (x y : V) (ne : x ≠ y) :
    |StarEdge.mass (w.sample o v ρ rootCap small).p
      (fun a => x ∉ used a ∧ y ∉ used a) - ((size V-L)/size V)^2| ≤
      2*w.bill o B + max ((L : ℝ)^2*w.r^2/(1-StarEdge.pairs L*w.r))
      ((L*(1/size V))^2) := by
  unfold sample
  simp only [accepted_law,used_iff v]
  exact StarEdge.untouched (w.raw o v ρ).pos (w.raw o v ρ).total
    (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rootCap) small x y ne
    _ w.pos _ (fun i h => w.atoms o v ρ B hb near i h x)
    (fun i h => w.atoms o v ρ B hb near i h y)
end Window
end
end StarLocal

namespace StarHost
open StarLocal StarWalk StarStop Finset
open scoped Classical
noncomputable section
local instance (priority := 2100) freeEq {V : Type} : DecidableEq V := fun x y => Classical.propDecidable (x = y)
variable {H S I : Type}

def part (W A : Finset H) := W.attach.filter (fun x => x.val ∈ A)

theorem count (W A : Finset H) : (part W A).card = (W ∩ A).card := by
  unfold part
  rw [filter_attach (fun x => x ∈ A) W,card_map,card_attach]
  congr 1

def frac (W A : Finset H) := ((W ∩ A).card : ℝ) / W.card

def test (J : H → Finset H) : H ⊕ (H × H) → Finset H
| .inl x => J x
| .inr (x,y) => J x ∩ J y

def dev (W : S → Finset H) (T : I → Finset H) (ref : I → ℝ)
    (i : I) (s : S) := frac (W s) (T i) - ref i

def nearGraph (W : Finset H) (J : H → Finset H) (x : W) := part W (J x.val)

theorem adj (W : Finset H) (J : H → Finset H) (x y : W) :
    y ∈ nearGraph W J x ↔ y.val ∈ J x.val := by simp [nearGraph,part]

theorem tests (W : Finset H) (J : H → Finset H)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (ref : H ⊕ (H × H) → ℝ) (D β u B : ℝ) (k : ℕ)
    (pos : 0 < (W.card : ℝ)) (db : 0 < β) (low : β ≤ D-(u+B))
    (base : ∀ x, |ref (.inl x) - D| ≤ u)
    (code : ∀ x y, (k : ℝ) ≤ (ref (.inr (x,y))-B)*W.card)
    (ok : ∀ i, |frac W (test J i) - ref i| ≤ B) :
    (∃ w : Window W, w.N = nearGraph W J ∧ w.D = D ∧ w.θ = u+B ∧
      w.β = β ∧ w.k = k) ∧
    ∀ a : H, β * size W ≤ ((part W (J a)).card : ℝ) := by
  have m : size W = (W.card : ℝ) := by simp [size]
  have e (x : H) : |((part W (J x)).card : ℝ) - D*size W| ≤ (u+B)*size W := by
    have h := (abs_sub_le (frac W (J x)) (ref (.inl x)) D).trans
      (add_le_add (ok (.inl x)) (base x))
    have a := mul_le_mul_of_nonneg_right h pos.le
    rw [count,m]
    unfold frac at a
    rw [show ((W ∩ J x).card : ℝ) - D*W.card =
       (((W ∩ J x).card : ℝ) / W.card - D)*W.card by
          rw [sub_mul,div_mul_cancel₀ _ pos.ne'],abs_mul,abs_of_pos pos,add_comm u]
    exact a
  refine ⟨⟨⟨nearGraph W J,?_,β,D,u+B,k,m.symm ▸ pos,db,low,fun x => e x.val,?_⟩,
    rfl,rfl,rfl,rfl,rfl⟩,fun a => ?_⟩
  · intro x y
    rw [adj,adj,sym]
  · intro x y
    have he : nearGraph W J x ∩ nearGraph W J y = part W (J x.val ∩ J y.val) := by
      ext; simp [nearGraph,part]
    have cf := congrArg Finset.card he
    rw [count] at cf
    refine le_trans ?_ (le_of_eq cf.symm)
    have h := (abs_le.mp (ok (.inr (x.val,y.val)))).1
    change -B ≤ frac W (J x.val ∩ J y.val) - _ at h
    have h' : ref (.inr (x.val,y.val)) - B ≤ frac W (J x.val ∩ J y.val) := by linarith
    exact_mod_cast (code x.val y.val).trans ((le_div_iff₀ pos).mp h')
  have a' := (abs_le.mp (e a)).1
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ size W by rw [m]; exact pos.le)]

variable {L : ℕ}
def erase (W : Finset H) (a : Tape L W) :=
  (univ \ used a).image (fun x : W => x.val)

theorem erase_eq (W : Finset H) (a : Tape L W) :
    erase W a = W \ (used a).image (fun x : W => x.val) := by
  unfold erase
  rw [image_sdiff _ _ Subtype.val_injective]
  congr 1
  ext x
  exact ⟨fun h => by obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact y.property,
    fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩

theorem update (W A : Finset H) (a : Tape L W) :
    frac (erase W a) A - frac W A = after (part W A) a := by
  have eq : erase W a ∩ A =
      (part W A \ used a).image (fun x : W => x.val) := by
    ext x
    simp only [erase,mem_inter,mem_image,mem_sdiff,mem_univ,true_and,part,
      mem_filter,mem_attach]
    constructor
    · rintro ⟨⟨y,u,rfl⟩,v⟩
      exact ⟨y,⟨v,u⟩,rfl⟩
    rintro ⟨y,⟨v,u⟩,rfl⟩
    exact ⟨⟨y,u,rfl⟩,v⟩
  simp only [frac,eq,after,card_image_of_injective _ Subtype.val_injective,
    count,size,Fintype.card_coe]
  rw [erase,card_image_of_injective _ Subtype.val_injective]

theorem extend {A : Type} (f : A → H) (hf : Function.Injective f) (W : Finset H)
    (free : ∀ x, f x ∉ W) (a : Tape L W) (ha : Function.Injective a) :
    Function.Injective (Sum.elim f (fun i => (a i).val)) ∧
    ∀ x, Sum.elim f (fun i => (a i).val) x ∉ erase W a := by
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (hf h)
    · exact (free x ((show f x = (a y).val from h).symm ▸ (a y).property)).elim
    · exact (free y ((show (a x).val = f y from h) ▸ (a x).property)).elim
    · exact congrArg Sum.inr (ha (Subtype.ext h))
  rintro (x|x) h <;> rw [erase_eq] at h
  · exact free x (mem_sdiff.mp h).1
  exact (mem_sdiff.mp h).2 (mem_image.mpr
    ⟨a x,mem_image.mpr ⟨x,mem_univ _,rfl⟩,rfl⟩)

theorem link (J : H → Finset H) (W : Finset H) (x : H) (h : (part W (J x)).Nonempty)
    (y : W) (hy : 0 < (uniform _ h).p y) : y.val ∈ J x := by
  by_contra no
  simp [uniform,part,no] at hy
end
end StarHost

namespace StarRun
open StarHost StarLocal StarWalk StarStop Finset
open scoped Classical
noncomputable section
variable {S V H I : Type} [Fintype S] [Fintype V]

def push (p : Law V) (f : V → S) : Law S where
  p s := StarEdge.mass p.p (fun v => f v = s)
  pos _ := StarEdge.nonneg p.pos _
  total := by
    unfold StarEdge.mass
    rw [sum_comm]
    simp [p.total]

theorem pushmean (p : Law V) (f : V → S) (g : S → ℝ) :
    mean (push p f) g = mean p (fun v => g (f v)) := by
  simp only [mean,push,StarEdge.mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem preimage (p : Law V) (f : V → S) (s : S) (hs : 0 < (push p f).p s) :
    ∃ v, 0 < p.p v ∧ f v = s := by
  obtain ⟨v,h⟩ := positive_term _ (show 0 < ∑ v, if f v = s then p.p v else 0 from hs)
  split at h
  · exact ⟨v,h,by assumption⟩
  exact False.elim (by linarith)

/-- Free-set labels and tape sizes can depend on the entire prefix. -/
structure Move (W : S → Finset H) (s : S) where
  L : ℕ
  o : Window.Order L
  w : Window (W s)
  v : W s
  ρ : Law (W s)
  cap : ∀ x, ρ.p x ≤ w.r
  small : StarEdge.pairs L * w.r < 1
  spare : (L : ℝ) < size (W s)
  B : ℝ
  bpos : 0 ≤ B
  start : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x
  next : Tape L (W s) → S
  free : ∀ a, 0 < (w.sample o v ρ cap small).p a → W (next a) = erase (W s) a

namespace Move
variable {W : S → Finset H} {s : S} (m : Move W s)
def q := m.w.sample m.o m.v m.ρ m.cap m.small
def step := push m.q m.next
def toll := size (W s)*m.w.bill m.o m.B / (size (W s)-m.L)
def noise := (m.L : ℝ)/(size (W s)-m.L)

theorem drift (A : Finset H) (a : ℝ) :
    let g := fun t => (frac (W t) A-a) - (frac (W s) A-a)
    |mean m.step g| ≤ m.toll ∧
    ∀ t, 0 < m.step.p t → |g t - mean m.step g| ≤ m.noise := by
  intro g
  have eq (x) (hx : 0 < m.q.p x) : g (m.next x) = after (part (W s) A) x := by
    unfold g
    rw [m.free x hx,sub_sub_sub_cancel_right,update]
  have me : mean m.step g = mean m.q (after (part (W s) A)) := by
    rw [step,pushmean]
    apply sum_congr rfl
    intro x _
    rcases (m.q.pos x).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact congrArg (m.q.p x * ·) (eq x h)
  have z := m.w.block m.o m.v m.ρ m.cap m.small m.B m.bpos m.start m.spare (part (W s) A)
  rw [me]
  constructor
  · have p := sub_pos.mpr m.spare
    have cost : 0 ≤ m.w.bill m.o m.B := by
      have e := (m.w.block m.o m.v m.ρ m.cap m.small m.B m.bpos m.start m.spare univ).1
      have t := (abs_nonneg _).trans e
      rw [le_div_iff₀ p,zero_mul,card_univ] at t
      exact nonneg_of_mul_nonneg_right t m.w.pos
    exact z.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_univ _) cost) p.le)
  intro t ht
  obtain ⟨x,hx,rfl⟩ := preimage m.q m.next t ht
  rw [eq x hx]
  exact z.2 x hx
end Move

variable (W : S → Finset H) (T : I → Finset H) (ref : I → ℝ) (R : S → ℝ)
  (M : ℕ → (s : S) → Option (Move W s))

def process (j : ℕ) (s : S) : Law S :=
  match M j s with
  | none => pureLaw s
  | some m => m.step

def put (_ : ℕ) (_ t : S) := t

/-- Incompatible clocks or invalid prefixes can use none. The only claim
about such a state is that its artificial transition is a self-loop. -/
theorem control (c : ℝ) (n : ℕ) (hc : 0 ≤ c)
    (budget : ∀ j < n, ∀ s, ¬bad (dev W T ref) R s → ∀ m, M j s = some m →
      m.noise ≤ c ∧ ∀ x, 0 < m.q.p x → m.toll ≤ R (m.next x)-R s) :
    Control (process W M) put (dev W T ref) R c n := by
  have aux (j) (hj : j < n) (s) (hs : ¬bad (dev W T ref) R s) (i : I) (t : S)
      (ht : 0 < (process W M j s).p t) :
      |mean (process W M j s) (change put (dev W T ref i) j s)| ≤ R t - R s ∧
      |change put (dev W T ref i) j s t -
        mean (process W M j s) (change put (dev W T ref i) j s)| ≤ c := by
    cases h : M j s with
    | none =>
      have e : s = t := by
        by_contra ne
        simp [process,h,pureLaw,ne] at ht
      subst t
      simp [process,h,mean_pure,change,put,hc]
    | some m =>
      simp only [process,h] at ht ⊢
      obtain ⟨a,b⟩ := budget j hj s hs m h
      obtain ⟨x,hx,rfl⟩ := preimage m.q m.next t ht
      exact ⟨(m.drift (T i) (ref i)).1.trans (b x hx),
        ((m.drift (T i) (ref i)).2 _ ht).trans a⟩
  exact ⟨fun j hj s hs i t ht => (aux j hj s hs i t ht).1,
    fun j hj s hs i t ht => (aux j hj s hs i t ht).2⟩
end
end StarRun

namespace StarPairs
open StarWalk StarStop Finset
open scoped Classical
noncomputable section
variable {S V I : Type} [Fintype S] [Fintype V]
  (K : ℕ → S → Law V) (U : ℕ → S → V → S)
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S) (keep : S → Prop)

def alive := univ.filter (fun s => keep s ∧ ¬bad Y R s)

def stay (j : ℕ) (s : S) := StarEdge.mass (K j s).p (fun v => keep (U j s v))

def loss (j : ℕ) := ∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s *
  StarEdge.mass (K j s).p (fun v => keep (U j s v) ∧ bad Y R (U j s v))

def liveMass (j : ℕ) := ∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s

theorem total (j : ℕ) : liveMass K U Y R s₀ keep j ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
    (stopped K U Y R s₀ j).pos s).trans_eq (stopped K U Y R s₀ j).total

theorem start (h : keep s₀) (g : ¬bad Y R s₀) : liveMass K U Y R s₀ keep 0 = 1 := by
  simp [liveMass,alive,stopped,run,pureLaw,h,g]

theorem losses (j : ℕ) :
    0 ≤ loss K U Y R s₀ keep j ∧ loss K U Y R s₀ keep j ≤ incoming K U Y R s₀ j := by
  let p := stopped K U Y R s₀ j
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (p.pos _) (StarEdge.nonneg (K j s).pos _)
  rw [loss,alive,sum_filter]
  apply sum_le_sum
  intro s _
  by_cases b : bad Y R s
  · simp [b]
  simp only [b,if_false,not_false_eq_true,and_true]
  rw [← mass_mean]
  split
  · exact mul_le_mul_of_nonneg_left (StarEdge.mono (K j s).pos (fun _ h => h.2)) (p.pos s)
  exact mul_nonneg (p.pos _) (StarEdge.nonneg (K j s).pos _)

theorem recurrence (j : ℕ)
    (closed : ∀ s v, 0 < (K j s).p v → keep (U j s v) → keep s) :
    liveMass K U Y R s₀ keep (j+1) =
      (∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s * stay K U keep j s) -
       loss K U Y R s₀ keep j := by
  have eq : liveMass K U Y R s₀ keep (j+1) =
      StarEdge.mass (stopped K U Y R s₀ (j+1)).p (fun s => keep s ∧ ¬bad Y R s) := by
    rw [liveMass,alive,sum_filter]; unfold StarEdge.mass; apply sum_congr rfl; intro s _; by_cases z : keep s ∧ ¬bad Y R s <;> simp [z]
  rw [eq,mass_mean,stopped,evolve,loss,← sum_sub_distrib,alive,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases b : bad Y R s
  · simp [stop,b,mean_const]
  simp only [stop,b,if_false,not_false_eq_true,and_true]
  have mm : mean (K j s) (fun v => if keep (U j s v) ∧ ¬bad Y R (U j s v) then (1:ℝ) else 0) =
      StarEdge.mass (K j s).p (fun v => keep (U j s v) ∧ ¬bad Y R (U j s v)) := by
    simp only [mean,StarEdge.mass]; apply sum_congr rfl; intro v _
    by_cases z : keep (U j s v) ∧ ¬bad Y R (U j s v) <;> simp [z]
  rw [mm]
  by_cases h : keep s
  · rw [if_pos h,← mul_sub,stay,← StarEdge.split_mass (K j s).p
        (fun v => bad Y R (U j s v)) (fun v => keep (U j s v)),add_sub_cancel_right]
    rfl
  rw [if_neg h]
  apply mul_eq_zero_of_right
  unfold StarEdge.mass
  apply sum_eq_zero
  intro v _
  split
  · rename_i e
    exact le_antisymm (le_of_not_gt fun hp => h (closed s v hp e.1)) ((K j s).pos _)
  rfl

theorem profile (n : ℕ) (m err : ℕ → ℝ)
    (h : keep s₀) (g : ¬bad Y R s₀)
    (closed : ∀ j < n, ∀ s v, 0 < (K j s).p v → keep (U j s v) → keep s)
    (pos : ∀ j ≤ n, 0 < m j) (dec : ∀ j < n, m (j+1) ≤ m j)
    (ep : ∀ j < n, 0 ≤ err j)
    (ret : ∀ j < n, ∀ s ∈ alive Y R keep, |stay K U keep j s - (m (j+1)/m j)^2| ≤ err j) :
    |liveMass K U Y R s₀ keep n - (m n / m 0)^2| ≤
      (∑ j ∈ range n, err j) + ∑ j ∈ range n, incoming K U Y R s₀ j := by
  rw [← sum_add_distrib]
  apply StarEdge.survival n _ m _ (start K U Y R s₀ keep h g) pos dec
  intro j hj
  rw [recurrence K U Y R s₀ keep j (closed j hj)]
  have a := (StarEdge.weighted _ _ _ _ _ (fun s _ => (stopped K U Y R s₀ j).pos s)
    (ret j hj)).trans (mul_le_of_le_one_left (ep j hj) (total K U Y R s₀ keep j))
  have b := losses K U Y R s₀ keep j
  unfold liveMass
  rw [abs_le] at a ⊢
  constructor <;> linarith

theorem finiteTail [Fintype I] (n : ℕ) (u α C : ℝ) (hn : 0 < n)
    (hu : 0 < u) (ha : 0 < α) (hc : 0 < C)
    (ctl : Control K U Y R (C/(α*n)) n)
    (initial : ∀ i, |Y i s₀| + u ≤ R s₀) :
    ∑ j ∈ range n, incoming K U Y R s₀ j ≤
      2*Fintype.card I * Real.exp (-(u^2*α^2*n/(2*C^2))) := by
  have a := stopped_bound K U Y R s₀ _ u n (by positivity) hu hn ctl initial
  rw [show -(u^2)/(2*(n : ℝ)*(C/(α*n))^2) = -(u^2*α^2*n/(2*C^2)) by
    field_simp] at a
  linarith

theorem polynomial (n q : ℝ) (c : ℝ) (hn : 1 ≤ n) (hq : q ≤ n+n^2) (hc : 0 < c) :
    2*q*Real.exp (-(c*n)) ≤ 96/(c^4*n^2) := by
  have hp : 0 < n := by linarith
  have a := Real.pow_div_factorial_le_exp (c*n) (by positivity) 4
  norm_num [Nat.factorial] at a
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2*(2*n^2)*(c^4*n^2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hn hp.le]) (by positivity)
    _ ≤ _ := by linarith
end
end StarPairs

namespace StarMasks
open Finset StarWalk
open scoped Classical
noncomputable section
variable {H : Type} [Fintype H] [Fintype (Equiv.Perm H)]

omit [Fintype H] [Fintype (Equiv.Perm H)] in
theorem transport {x y a b : H} (h : x ≠ y) (k : a ≠ b) :
    ∃ τ : Equiv.Perm H, τ a = x ∧ τ b = y := by
  let e := Equiv.swap a x
  have u : e a = x := Equiv.swap_apply_left _ _
  have v : x ≠ e b := by rw [← u]; exact e.injective.ne k
  exact ⟨e.trans (Equiv.swap (e b) y),
    by simp only [Equiv.trans_apply,u,Equiv.swap_apply_of_ne_of_ne v h],
    Equiv.swap_apply_left _ _⟩

def permLaw (H : Type) [Fintype (Equiv.Perm H)] : Law (Equiv.Perm H) :=
  uniform univ ⟨1,mem_univ _⟩

def inclusion (A B : Finset H) (x y : H) :=
  StarEdge.mass (permLaw H).p (fun σ => σ x ∈ A ∧ σ y ∈ B)

omit [Fintype H] in
theorem exchange (A B : Finset H) {x y a b : H} (h : x ≠ y) (k : a ≠ b) :
    inclusion A B x y = inclusion A B a b := by
  obtain ⟨τ,u,v⟩ := transport h k
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  rw [show (Equiv.mulRight τ) σ = σ * τ from rfl]
  simp [Equiv.Perm.mul_apply,u,v,permLaw,uniform]

omit [Fintype (Equiv.Perm H)] in
theorem offDiag (f : H → H → ℝ) :
    (∑ a, ∑ b ∈ univ.erase a, f a b) = (∑ a, ∑ b, f a b) - ∑ a, f a a := by
  simp only [sum_erase_eq_sub (mem_univ _),sum_sub_distrib]

omit [Fintype (Equiv.Perm H)] in
theorem cells (A B : Finset H) (σ : Equiv.Perm H) :
    (∑ a, ∑ b ∈ univ.erase a, if σ a ∈ A ∧ σ b ∈ B then (1:ℝ) else 0) =
       A.card*(B.card : ℝ) - (A ∩ B).card := by
  rw [offDiag (fun a b => if σ a ∈ A ∧ σ b ∈ B then (1:ℝ) else 0)]
  have d : (∑ a, if σ a ∈ A ∧ σ a ∈ B then (1:ℝ) else 0) = ((A ∩ B).card : ℝ) := by
    rw [Equiv.sum_comp σ (fun x => if x ∈ A ∧ x ∈ B then (1:ℝ) else 0),sum_boole]
    congr 2; ext; simp
  rw [d,Equiv.sum_comp σ (fun x => ∑ b, if x ∈ A ∧ σ b ∈ B then (1:ℝ) else 0)]
  have row (x : H) : (∑ b, if x ∈ A ∧ σ b ∈ B then (1:ℝ) else 0) =
      if x ∈ A then (B.card : ℝ) else 0 := by
    rw [Equiv.sum_comp σ (fun y => if x ∈ A ∧ y ∈ B then (1:ℝ) else 0)]
    by_cases h : x ∈ A <;> simp [h]
  simp only [row,← sum_filter,show univ.filter (fun x => x ∈ A) = A by ext; simp,
    sum_const,nsmul_eq_mul]

/-- Two masks from the SAME shuffle, with arbitrary sizes and overlap. -/
theorem jointCells (A B : Finset H) (x y : H) (h : x ≠ y) :
    inclusion A B x y =
    (A.card*(B.card : ℝ) - (A ∩ B).card) /
      ((Fintype.card H : ℝ) * (Fintype.card H - (1:ℝ))) := by
  have hn : 1 < Fintype.card H := Fintype.one_lt_card_iff.mpr ⟨x,y,h⟩
  have hz : (1:ℝ) < Fintype.card H := by exact_mod_cast hn
  let p := permLaw H
  let F := fun (a b : H) (σ : Equiv.Perm H) => if σ a ∈ A ∧ σ b ∈ B then (1:ℝ) else 0
  have val (a b : H) : inclusion A B a b = ∑ σ, p.p σ * F a b σ := by
    unfold inclusion
    rw [mass_mean]
    apply sum_congr rfl
    intro σ _
    by_cases e : σ a ∈ A ∧ σ b ∈ B <;> simp [p,F,e]
  have lhs : (∑ a, ∑ b ∈ univ.erase a, inclusion A B a b) =
      (Fintype.card H : ℝ)*(Fintype.card H - (1:ℝ)) * inclusion A B x y := by
    have r (a : H) : (∑ b ∈ univ.erase a, inclusion A B a b) =
        (Fintype.card H - (1:ℝ))*inclusion A B x y := by
      rw [sum_congr rfl (g := fun _ => inclusion A B x y)
        (fun b hb => exchange A B (mem_erase.mp hb).1.symm h),
        sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
        Nat.cast_sub hn.le,Nat.cast_one]
    simp only [r,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  rw [eq_div_iff (by have : 0 < (Fintype.card H : ℝ) := by linarith
                     exact (mul_pos this (sub_pos.mpr hz)).ne'),mul_comm,← lhs]
  simp only [val]
  have sw (a : H) : (∑ b ∈ univ.erase a, ∑ σ, p.p σ * F a b σ) =
      ∑ σ, ∑ b ∈ univ.erase a, p.p σ * F a b σ := sum_comm
  simp only [sw]
  rw [sum_comm]
  simp only [← mul_sum,F,cells,← sum_mul,p.total,one_mul]

theorem pair (A : Finset H) (x y : H) (h : x ≠ y) :
    inclusion A A x y =
    ((A.card : ℝ)*(A.card - (1:ℝ))) /
      ((Fintype.card H : ℝ) * (Fintype.card H - (1:ℝ))) := by
  rw [jointCells A A x y h,inter_self]; ring
end
end StarMasks

namespace StarBudget
open StarLocal StarRun StarWalk Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (w : Window V) (o : Window.Order L)

theorem levels (v : V) (B : ℝ) (hb : 0 ≤ B) (R : ℕ) :
    (∑ i ∈ range L, w.rel o B i) ≤
      ((range L).filter fun i => o.depth i < R).card*B +
      L*((1-w.δ)^(R/2)*B) := by
  have a := sub_nonneg.mpr (w.delta_le v)
  have b : 1-w.δ ≤ 1 := by
    have : 0 ≤ w.δ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) w.db.le) w.pos.le
    linarith
  calc
    _ ≤ ∑ i ∈ range L, ((if o.depth i < R then B else 0) + (1-w.δ)^(R/2)*B) := by
      apply sum_le_sum
      intro i _
      by_cases h : o.depth i < R
      · rw [if_pos h]
        exact (mul_le_of_le_one_left hb (pow_le_one₀ a b)).trans
          (le_add_of_nonneg_right (mul_nonneg (pow_nonneg a _) hb))
      rw [if_neg h,zero_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a b (by omega)) hb
    _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,
      nsmul_eq_mul,nsmul_eq_mul]

theorem expansion (B : ℝ) :
    size V*w.bill o B =
      (L*(StarEdge.pairs L*w.r/(1-StarEdge.pairs L*w.r)) +
      (∑ i ∈ range L, w.rel o B i) + 2*L*w.θ)/w.β := by
  have hm := w.pos
  have hb := w.db
  have eq : size V*w.r = 1/w.β := by unfold Window.r; field_simp
  unfold Window.bill Window.err
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  generalize StarEdge.pairs L*w.r = z
  rw [show size V * (L * (w.r*z/(1-z)) +
      ((∑ i ∈ range L, w.rel o B i) + L*(2*w.θ))*w.r) =
        size V*w.r*(L*(z/(1-z)) + (∑ i ∈ range L, w.rel o B i) + 2*L*w.θ) by ring,eq]
  ring

variable {S H : Type} {W : S → Finset H} {s : S} (m : Move W s)

/-- Separates the shallow part, the collision charge and the barrier slope.
Only the last term depends on the current deviation b. -/
theorem charge (u b : ℝ) (shape : m.w.θ = u+b) (R : ℕ) :
    m.toll ≤
    (m.L*(StarEdge.pairs m.L*m.w.r/(1-StarEdge.pairs m.L*m.w.r) +
       (1-m.w.δ)^(R/2)*m.B + 2*u) +
       ((range m.L).filter fun i => m.o.depth i < R).card*m.B) /
      (m.w.β*(size (W s)-m.L)) + (2*m.L/(m.w.β*(size (W s)-m.L)))*b := by
  rw [Move.toll,expansion,shape]
  have a := levels m.w m.o m.v m.B m.bpos R
  have hm := m.w.db
  have hp := sub_pos.mpr m.spare
  generalize StarEdge.pairs m.L*m.w.r/(1-StarEdge.pairs m.L*m.w.r) = z
  field_simp
  linarith

def curve (b₀ : ℝ) (a b : ℕ → ℝ) : ℕ → ℝ
| 0 => b₀
| j+1 => (1+b j)*curve b₀ a b j + a j

theorem certify (b₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) (limit : ℝ)
    (h₀ : 0 ≤ b₀) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (slack : Real.exp (∑ j ∈ range n, b j) * (b₀ + ∑ j ∈ range n, a j) < limit) :
    (∀ j ≤ n, curve b₀ a b j < limit) ∧
    (∀ j, curve b₀ a b (j+1)-curve b₀ a b j = a j + b j*curve b₀ a b j) := by
  constructor
  · intro j hj
    refine lt_of_le_of_lt (StarStop.barrier (curve b₀ a b) a b h₀ ha hb
      (fun _ => le_rfl) j) (lt_of_le_of_lt ?_ slack)
    have t := range_mono hj
    exact mul_le_mul (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg t (fun i _ _ => hb i)))
      (add_le_add (le_refl _) (sum_le_sum_of_subset_of_nonneg t (fun i _ _ => ha i)))
      (add_nonneg h₀ (sum_nonneg fun i _ => ha i)) (Real.exp_pos _).le
  intro j
  rw [curve]
  ring

theorem directed (v : V) (ρ : Law V) (B : ℝ)
    (near : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x)
    (rc : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L*w.r < 1)
    (hd : 0 < w.D) (x y : V) (ne : x ≠ y) (edge : y ∈ w.N x)
    (i : ℕ) (hi : i < L) (hp : 0 < i) :
    |StarEdge.mass (w.sample o v ρ rc small).p
      (fun a => read v (o.par i) a = x ∧ read v i a = y) - 1/(w.D * size V^2)| ≤
    w.r^2*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r) +
    (w.rel o B (o.par i) + w.θ/w.D)/vol w.N := by
  have l := o.prior i hp hi
  have h := w.decay o v ρ B near _ (l.trans hi) x
  have z : |vol w.N-w.D*size V^2| ≤ w.θ/w.D*(w.D*size V^2) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']; exact w.volume.2.2
  have hv := w.pos
  have f := StarEdge.raw_edge _ _ _ _ _ _ _ w.vpos (mul_pos hd (pow_pos hv 2))
    (flow w.N w.live w.vpos x y edge) ((w.P x).pos y) h z
  rw [Window.sample,accepted_law]
  have c := StarEdge.edge_after_rejection (w.raw o v ρ).pos (w.raw o v ρ).total
    (one_div_pos.mpr (mul_pos w.db w.pos)).le (w.limit o v ρ rc) small
    (o.par i) i (l.trans hi) hi l.ne x y ne
  refine (abs_sub_le _ _ _).trans (add_le_add c ?_)
  unfold Window.raw
  rw [joint v o.par ρ w.P i hi l]
  exact f
end
end StarBudget

namespace StarTree
open StarLocal StarWalk Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (o : Window.Order L) (v x y : V)

def arc (i : ℕ) (a : Tape L V) := read v (o.par i) a = x ∧ read v i a = y

def present (i : ℕ) (a : Tape L V) := arc o v x y i a ∨ arc o v y x i a
def indices (L : ℕ) := (range L).erase 0

omit [Fintype V] in
theorem unique (a : Tape L V) (ha : Function.Injective a) (i j : ℕ)
    (hi : i ∈ indices L) (hj : j ∈ indices L)
    (e : present o v x y i a) (f : present o v x y j a) : i = j := by
  have u := mem_range.mp (mem_erase.mp hi).2
  have t := mem_range.mp (mem_erase.mp hj).2
  have p := o.prior i (Nat.pos_of_ne_zero (mem_erase.mp hi).1) u
  have q := o.prior j (Nat.pos_of_ne_zero (mem_erase.mp hj).1) t
  have eq (b c : ℕ) (h : b < L) (k : c < L) (r : read v b a = read v c a) : b = c :=
    congrArg Fin.val (ha (show a ⟨b,h⟩ = a ⟨c,k⟩ by simpa [StarWalk.read,h,k] using r))
  rcases e with e|e <;> rcases f with f|f
  · exact eq i j u t (e.2.trans f.2.symm)
  · have := eq i _ u (q.trans t) (e.2.trans f.1.symm)
    have := eq j _ t (p.trans u) (f.2.trans e.1.symm)
    omega
  · have := eq i _ u (q.trans t) (e.2.trans f.1.symm)
    have := eq j _ t (p.trans u) (f.2.trans e.1.symm)
    omega
  exact eq i j u t (e.2.trans f.2.symm)

theorem exclusive (q : Law (Tape L V)) (ne : x ≠ y)
    (inj : ∀ a, 0 < q.p a → Function.Injective a) :
    StarEdge.mass q.p (fun a => ∃ i ∈ indices L, present o v x y i a) =
    ∑ i ∈ indices L, (StarEdge.mass q.p (arc o v x y i) + StarEdge.mass q.p (arc o v y x i)) := by
  unfold StarEdge.mass
  simp only [← sum_add_distrib]
  rw [sum_comm (s := indices L)]
  apply sum_congr rfl
  intro a _
  rcases (q.pos a).eq_or_lt with h|h
  · simp [← h]
  by_cases ex : ∃ i ∈ indices L, present o v x y i a
  · rw [if_pos ex]
    obtain ⟨i,hi,hit⟩ := ex
    rw [sum_eq_single_of_mem i hi]
    · rcases hit with e|e
      · have no : ¬arc o v y x i a := fun f => ne (e.1.symm.trans f.1)
        simp [e,no]
      have no : ¬arc o v x y i a := fun f => ne (f.1.symm.trans e.1)
      simp [e,no]
    intro j hj hjne
    have no : ¬present o v x y j a := fun f => hjne (unique o v x y a (inj a h) j i hj hi f hit)
    simp [not_or.mp no |>.1,not_or.mp no |>.2]
  rw [if_neg ex]
  symm
  apply sum_eq_zero
  intro i hi
  have no : ¬present o v x y i a := fun f => ex ⟨i,hi,f⟩
  simp [not_or.mp no |>.1,not_or.mp no |>.2]

/-- One complete ordered tree in a fixed mask, subject to the birthday bound. -/
theorem oneTree (w : Window V) (ne : x ≠ y) (edge : y ∈ w.N x)
    (hd : 0 < w.D) (small : StarEdge.pairs L*w.r < 1) (hl : 0 < L) :
    let q := w.sample o v w.π w.capπ small
    let e := w.r^2*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r) +
      (w.θ/w.D)/vol w.N
    (∀ a, 0 < q.p a → Function.Injective a ∧
      ∀ i ∈ indices L, read v i a ∈ w.N (read v (o.par i) a)) ∧
    |StarEdge.mass q.p (fun a => ∃ i ∈ indices L, present o v x y i a) -
      2*((L-1 : ℕ) : ℝ)/(w.D*size V^2)| ≤ 2*((L-1 : ℕ) : ℝ)*e := by
  intro q e
  have supp := w.support o v w.π w.capπ small
  have d (u z : V) (h : u ≠ z) (t : z ∈ w.N u) (i : ℕ) (hi : i ∈ indices L) :
      |StarEdge.mass q.p (arc o v u z i) - 1/(w.D * size V^2)| ≤ e := by
    have a := StarBudget.directed w o v w.π 0 (by simp) w.capπ small hd u z h t i
      (mem_range.mp (mem_erase.mp hi).2) (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
    rw [Window.rel,mul_zero,zero_add] at a
    exact a
  refine ⟨fun a ha => ⟨(supp a ha).1,fun i hi => (supp a ha).2.2 i
      (mem_range.mp (mem_erase.mp hi).2) (Nat.pos_of_ne_zero (mem_erase.mp hi).1)⟩,?_⟩
  rw [exclusive o v x y q ne (fun a ha => (supp a ha).1)]
  have r := StarEdge.tree_total (indices L) _ _ (fun _ => e) w.D (size V) 0
    (d x y ne edge) (d y x ne.symm ((w.sym x y).mp edge)) le_rfl
  have n : (indices L).card = L-1 := by rw [indices,card_erase_of_mem (mem_range.mpr hl),card_range]
  rw [sub_zero,add_zero,sum_const,nsmul_eq_mul,n,← mul_assoc] at r
  exact r
end
end StarTree


namespace StarState
open StarRun StarLocal StarHost StarWalk Finset
open scoped Classical
noncomputable section
variable {H : Type} {n L : ℕ}

/-- The schedule specifies which labels are already embedded at each time. -/
abbrev State (n : ℕ) (H : Type) := Fin (n+1) × Finset H × (Fin n → H)
def pool (s : State n H) := s.2.1
def place (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s)) (u : Fin n) : H :=
  if h : ∃ i, b i = u then (a h.choose).val else s.2.2 u

def grow (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n) (a : Tape L (pool s)) :
    State n H := (⟨s.1.val+1,by omega⟩,erase (pool s) a,place s b a)

variable (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s))
theorem newLabel (i : Fin L) : place s b a (b i) = (a i).val := by
  have e : ∃ j, b j = b i := ⟨i,rfl⟩
  rw [place,dif_pos e,b.injective e.choose_spec]

theorem oldLabel (u : Fin n) (h : u ∉ univ.image b) :
    place s b a u = s.2.2 u := by
  simp only [mem_image,mem_univ,true_and] at h
  rw [place,dif_neg h]

theorem preserve (D : Finset (Fin n)) (old : Set.InjOn s.2.2 ↑D)
    (free : ∀ i ∈ D, s.2.2 i ∉ pool s)
    (fresh : Disjoint D (univ.image b)) (good : Function.Injective a) :
    Set.InjOn (place s b a) ↑(D ∪ univ.image b) ∧
    ∀ i ∈ D ∪ univ.image b, place s b a i ∉ erase (pool s) a := by
  have prev (i) (h : i ∈ D) := oldLabel s b a i (disjoint_left.mp fresh h)
  constructor
  · intro i hi j hj e
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · rw [prev _ u,prev _ v] at e
      exact old u v e
    · obtain ⟨y,_,rfl⟩ := mem_image.mp v
      rw [prev _ u,newLabel] at e
      exact (free _ u (e.symm ▸ (a y).property)).elim
    · obtain ⟨x,_,rfl⟩ := mem_image.mp u
      rw [prev _ v,newLabel] at e
      exact (free _ v (e ▸ (a x).property)).elim
    obtain ⟨x,_,rfl⟩ := mem_image.mp u
    obtain ⟨y,_,rfl⟩ := mem_image.mp v
    rw [newLabel,newLabel] at e
    exact congrArg b (good (Subtype.ext e))
  intro i hi h
  rw [erase_eq] at h
  rcases mem_union.mp hi with u|u
  · rw [prev _ u] at h
    exact free _ u (mem_sdiff.mp h).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  rw [newLabel] at h
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨a x, by
    rw [used_iff (a x)]
    exact ⟨x,x.isLt,by simp [StarWalk.read]⟩,rfl⟩)

def beginLaw (s : State n H) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n))
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ)) :
    Law (pool s) :=
  match external with
  | none => w.π
  | some i => uniform (part (pool s) (J (s.2.2 i)))
      (w.external _ (ok (s.2.2 i))).choose

def make (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n)
    (o : Window.Order L) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (small : StarEdge.pairs L*w.r < 1) (spare : (L : ℝ) < size (pool s)) :
    Move pool s where
  L := L
  o := o
  w := w
  v := v
  ρ := beginLaw s J w external ok
  cap := by
    cases external with
    | none => exact w.capπ
    | some i => exact (w.external _ (ok (s.2.2 i))).choose_spec
  small := small
  spare := spare
  B := if external = none then 0 else 1/w.β^2
  bpos := by split <;> positivity
  start := by
    cases external with
    | none => simp [beginLaw]
    | some i =>
      simp only [reduceCtorEq,if_false]
      exact w.seed _ (w.external _ (ok (s.2.2 i))).choose_spec
  next := grow s t b
  free := fun _ _ => rfl

theorem realizes (t : s.1.val < n) (o : Window.Order L) (J : H → Finset H)
    (w : Window (pool s)) (host : w.N = nearGraph (pool s) J)
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (small : StarEdge.pairs L*w.r < 1) (spare : (L : ℝ) < size (pool s))
    (ha : 0 < (make s t b o J w external v ok small spare).q.p a) :
    Function.Injective a ∧
    (∀ i : Fin L, ∀ h : 0 < i.val,
      place s b a (b i) ∈ J (place s b a (b ⟨o.par i,(o.prior _ h i.isLt).trans i.isLt⟩))) ∧
    (∀ j, external = some j → ∀ h : 0 < L, place s b a (b ⟨0,h⟩) ∈ J (s.2.2 j)) := by
  let m := make s t b o J w external v ok small spare
  have z := w.support o v (beginLaw s J w external ok) m.cap small a ha
  refine ⟨z.1,?_,?_⟩
  · intro i h
    have e := z.2.2 i i.isLt h
    rw [host,adj] at e
    rw [newLabel,newLabel]
    simpa [StarWalk.read,(o.prior _ h i.isLt).trans i.isLt] using e
  intro j hj l
  subst external
  rw [newLabel]
  exact link J (pool s) (s.2.2 j) (w.external _ (ok (s.2.2 j))).choose (a ⟨0,l⟩) (z.2.1 l)
end
end StarState

namespace StarBridge
open StarRun StarLocal StarHost StarWalk StarStop StarPairs Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S} (m : Move W s)

theorem shrinks (t : S) (h : 0 < m.step.p t) : W t ⊆ W s := by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  rw [m.free a ha,erase_eq]
  exact sdiff_subset

omit [Fintype S] in
theorem avoids (x : W s) (a : Tape m.L (W s)) (ha : 0 < m.q.p a) :
    x.val ∈ W (m.next a) ↔ x ∉ used a := by
  rw [m.free a ha,erase_eq,mem_sdiff,and_iff_right x.property]
  apply not_congr
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    have id : u = x := Subtype.ext e
    exact id ▸ hu
  intro h
  exact mem_image.mpr ⟨x,h,rfl⟩

theorem stays (x y : W s) (ne : x ≠ y) :
    |StarEdge.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) -
      ((size (W s)-m.L)/size (W s))^2| ≤
      2*m.w.bill m.o m.B + max ((m.L : ℝ)^2*m.w.r^2/(1-StarEdge.pairs m.L*m.w.r))
      ((m.L*(1/size (W s)))^2) := by
  have eq : StarEdge.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) =
      StarEdge.mass m.q.p (fun a => x ∉ used a ∧ y ∉ used a) := by
    rw [mass_mean,mass_mean,Move.step,pushmean]
    apply sum_congr rfl
    intro a _
    rcases (m.q.pos a).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    simp only [avoids m x a h,avoids m y a h]
    by_cases z : x ∉ used a ∧ y ∉ used a <;> simp [z]
  rw [eq]
  exact m.w.retention m.o m.v m.ρ m.cap m.small m.B m.bpos m.start x y ne

variable {I V : Type} [Fintype V] (K : ℕ → S → Law V) (U : ℕ → S → V → S)
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S) (keep : S → Prop)

def support (j : ℕ) := (alive Y R keep).filter fun a => 0 < (stopped K U Y R s₀ j).p a

theorem restrictSum (j : ℕ) (g : S → ℝ) :
    (∑ a ∈ alive Y R keep, (stopped K U Y R s₀ j).p a * g a) =
      ∑ a ∈ support K U Y R s₀ keep j, (stopped K U Y R s₀ j).p a * g a := by
  symm
  apply sum_subset (filter_subset _ _)
  intro a h hn
  have e := le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨h,hp⟩)))
    ((stopped K U Y R s₀ j).pos a)
  rw [e,zero_mul]

theorem supportSum (j : ℕ) : liveMass K U Y R s₀ keep j =
    ∑ a ∈ support K U Y R s₀ keep j, (stopped K U Y R s₀ j).p a := by
  simpa only [mul_one,liveMass] using restrictSum K U Y R s₀ keep j (fun _ => 1)

/-- A variable-alphabet version of mask_estimate. Both estimates are needed
only at positive-weight states. P can be computed on a different tape at each state. -/
theorem masked (n : ℕ) (m err : ℕ → ℝ) (P : S → ℝ) (D E : ℝ)
    (h : keep s₀) (g : ¬bad Y R s₀)
    (closed : ∀ j < n, ∀ u v, 0 < (K j u).p v → keep (U j u v) → keep u)
    (pos : ∀ j ≤ n, 0 < m j) (dec : ∀ j < n, m (j+1) ≤ m j)
    (ep : ∀ j < n, 0 ≤ err j)
    (ret : ∀ j < n, ∀ u ∈ support K U Y R s₀ keep j,
      |stay K U keep j u - (m (j+1)/m j)^2| ≤ err j)
    (hd : 0 < D) (he : 0 ≤ E)
    (atEdge : ∀ u ∈ support K U Y R s₀ keep n, |P u - 1/(D*m n^2)| ≤ E) :
    |(∑ u ∈ support K U Y R s₀ keep n, (stopped K U Y R s₀ n).p u * P u) -
      1/(D*m 0^2)| ≤ E +
      ((∑ j ∈ range n, err j) + ∑ j ∈ range n, incoming K U Y R s₀ j)/(D*m n^2) := by
  have b (j) : (∑ u ∈ support K U Y R s₀ keep j, (stopped K U Y R s₀ j).p u) ≤ 1 :=
    (supportSum K U Y R s₀ keep j).symm.le.trans (StarPairs.total K U Y R s₀ keep j)
  refine StarEdge.cancel _ _ P (m n) (m 0) D E _ (pos n le_rfl) (pos _ (Nat.zero_le _))
    hd (fun u _ => (stopped K U Y R s₀ n).pos u) (b n) ?_ atEdge he
  rw [← supportSum,← sum_add_distrib]
  apply StarEdge.survival n _ m _ (StarPairs.start K U Y R s₀ keep h g) pos dec
  intro j hj
  rw [recurrence K U Y R s₀ keep j (closed j hj),restrictSum,supportSum]
  have a := (StarEdge.weighted _ _ _ _ _ (fun u _ => (stopped K U Y R s₀ j).pos u)
    (ret j hj)).trans (mul_le_of_le_one_left (ep j hj) (b j))
  have z := losses K U Y R s₀ keep j
  rw [abs_le] at a ⊢
  constructor <;> linarith
end
end StarBridge
/- Rafael Jerônimo de Lima e Silva with Codex. Adapted from CAP03, CAP04 and CAP09. -/
noncomputable section
namespace StarFive
open Finset SimpleGraph
open scoped Classical
variable {k n m d K q : ℕ} {p : ℕ → ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
def Linked (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) :=
  ∀ H : SimpleGraph (Fin k), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) →
  ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y

lemma link_step {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} {x y : Fin k}
    (lk : Linked G S) (hx : x ∈ S) (xy : G.Adj x y) : Linked G (insert y S) := by
  intro H h
  have old := lk H fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  have conn : ∀ z ∈ insert y S, H.Reachable x z := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact (h x (mem_insert_of_mem hx) _ (mem_insert_self _ _) xy).reachable
    · exact old x hx z hz
  exact fun i hi j hj => (conn i hi).symm.trans (conn j hj)

lemma unique_old {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} {x y : Fin k}
    (tree : G.IsTree) (lk : Linked G S) (hx : x ∈ S) (hy : y ∉ S) (xy : G.Adj x y)
    (z : Fin k) (hz : z ∈ S) (zy : G.Adj z y) : z = x := by
  by_contra ne
  let H := G.deleteEdges {s(x,y)}
  have o : H.Reachable x z := by
    refine lk H ?_ x hx z hz
    intro i hi j hj ij
    refine deleteEdges_adj.mpr ⟨ij,?_⟩
    rintro (e : s(i,j) = s(x,y))
    rcases Sym2.eq_iff.mp e with ⟨_,rfl⟩|⟨rfl,_⟩ <;> contradiction
  have u : H.Adj z y := by
    refine deleteEdges_adj.mpr ⟨zy,?_⟩
    rintro (e : s(z,y) = s(x,y))
    rcases Sym2.eq_iff.mp e with ⟨h,_⟩|⟨h,_⟩
    · exact ne h
    · exact zy.ne h
  have bridge : ¬ H.Reachable x y := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic xy
  exact bridge (o.trans u.reachable)

lemma within {G : SimpleGraph (Fin k)} {S B : Finset (Fin k)}
    (link : Linked G B) (ne : S.Nonempty) (sub : S ⊆ B) (neq : S ≠ B) :
    ∃ x ∈ S, ∃ y ∈ B \ S, G.Adj x y := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ B ⊆ S from fun h => neq (Subset.antisymm sub h))
  let H : SimpleGraph (Fin k) :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ B ∧ v ∈ B
      symm := ⟨fun _ _ a => ⟨a.1.symm,a.2.2,a.2.1⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  have reach : H.Reachable x y := link H (fun _ hu _ hv e => ⟨e,hu,hv⟩) x (sub hx) y hy
  by_contra ho
  have shut (u v : Fin k) (e : H.Adj u v) (h : u ∈ S) : v ∈ S := by
    by_contra hv
    exact ho ⟨u,h,v,mem_sdiff.mpr ⟨e.2.2,hv⟩,e.1⟩
  have step {u v : Fin k} (w : H.Walk u v) : u ∈ S → v ∈ S := by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun hu => ih (shut _ _ a hu)
  exact ny (step reach.some hx)
structure Listing (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (m : ℕ)
    (f : ℕ → Fin k) (p : ℕ → ℕ) : Prop where
  sub : (range m).image f ⊆ B
  conn : Linked G ((range m).image f)
  inj : Set.InjOn f ↑(range m)
  parent : ∀ j < m, 0 < j → p j < j ∧ ∀ i < j, G.Adj (f i) (f j) ↔ i = p j

theorem listCore (t : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (hm : 0 < m) (le : m ≤ B.card) : ∃ f p, Listing G B m f p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      obtain ⟨x,hx⟩ := ne
      refine ⟨fun _ => x,fun _ => 0,?_,?_,?_,?_⟩
      · simpa using hx
      · simp [Linked]
      · intro i hi j hj _
        simp only [mem_coe,mem_range] at hi hj
        omega
      · intro j hj h; omega
    obtain ⟨f,p,u⟩ := ih (by omega) (by omega)
    let S := (range m).image f
    have sz : S.card = m := (card_image_of_injOn u.inj).trans (card_range m)
    obtain ⟨x,hx,y,hy,e⟩ := within lk
      (show S.Nonempty from card_pos.mp (by omega)) u.sub (by intro eq; rw [eq] at sz; omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨yb,ys⟩ := mem_sdiff.mp hy
    let g := Function.update f m y
    have old (i) (hi : i < m) : g i = f i := Function.update_of_ne hi.ne _ _
    have new : g m = y := Function.update_self _ _ _
    have eq : (range (m+1)).image g = insert y S := by
      rw [range_add_one,image_insert,new]
      exact congrArg (insert y) (image_congr fun i hi => old i (mem_range.mp hi))
    refine ⟨g,Function.update p m a,?_,?_,?_,?_⟩
    · rw [eq]; exact insert_subset yb u.sub
    · rw [eq]; exact link_step u.conn (mem_image_of_mem _ ha) e
    · apply injOn_of_card_image_eq
      rw [eq,card_insert_of_notMem ys,sz,card_range]
    intro j hj pos
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [Function.update_self,new]
      refine ⟨mem_range.mp ha,fun i hi => ?_⟩
      rw [old _ hi]
      exact ⟨fun adj => u.inj (mem_range.mpr hi) ha
        (unique_old t u.conn (mem_image_of_mem _ ha) ys e _ (mem_image_of_mem _ (mem_range.mpr hi)) adj),
        fun b => b.symm ▸ e⟩
    rw [Function.update_of_ne lt.ne,old _ lt]
    obtain ⟨b,c⟩ := u.parent j lt pos
    refine ⟨b,fun i hi => ?_⟩
    rw [old _ (hi.trans lt)]
    exact c i hi

theorem Listing.degree {f : ℕ → Fin k} (u : Listing G B m f p) (deg : G.maxDegree ≤ d)
    (i : ℕ) : (StarCut.children p (range m) i).card ≤ d := by
  let C := StarCut.children p (range m) i
  have sub : C.image f ⊆ G.neighborFinset (f i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,c⟩ := mem_filter.mp hj
    exact (G.mem_neighborFinset _ _).mpr (((u.parent j (mem_range.mp a) (by omega)).2 i c).mpr b.symm)
  have h := card_le_card sub
  rw [card_image_of_injOn (u.inj.mono (show (↑C : Set ℕ) ⊆ ↑(range m) from
    fun _ hj => (mem_filter.mp hj).1)),card_neighborFinset_eq_degree] at h
  exact h.trans ((G.degree_le_maxDegree _).trans deg)

def height (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : p i < i then height p (p i) + 1 else 0
termination_by i

structure Piece (p : ℕ → ℕ) (D V : Finset ℕ) (r : ℕ) : Prop where
  root : r ∈ V
  dis : Disjoint D V
  ext : r ≠ 0 → p r ∈ D ∧ p r < r
  inner : ∀ i ∈ V, i ≠ r → p i ∈ V ∧ p i < i

variable {D V S : Finset ℕ} {r : ℕ}

def idx (V : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < V.card then (V.orderIsoOfFin rfl ⟨i,h⟩).val else 0

def rankIn (V : Finset ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ V then ((V.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0

theorem idx_mem (i : ℕ) (hi : i < V.card) : idx V i ∈ V := by
  rw [idx,dif_pos hi]
  exact Subtype.property _

theorem rank_mem {x : ℕ} (hx : x ∈ V) : rankIn V x < V.card := by
  rw [rankIn,dif_pos hx]
  exact Fin.isLt _

theorem undo {x : ℕ} (hx : x ∈ V) : idx V (rankIn V x) = x := by
  rw [idx,dif_pos (rank_mem hx)]
  simp [rankIn,hx]

theorem sorted {i j : ℕ} (hi : i < V.card) (hj : j < V.card) :
    idx V i < idx V j ↔ i < j := by
  rw [idx,dif_pos hi,idx,dif_pos hj]
  exact (V.orderIsoOfFin rfl).lt_iff_lt

theorem Piece.first (b : Piece p D V r) : idx V 0 = r := by
  have a := card_pos.mpr (show V.Nonempty from ⟨r,b.root⟩)
  by_contra ne
  obtain ⟨c,e⟩ := b.inner _ (idx_mem 0 a) ne
  have z := (sorted (rank_mem c) a).mp (by rw [undo c]; exact e)
  omega

def localPar (p : ℕ → ℕ) (V : Finset ℕ) (i : ℕ) := rankIn V (p (idx V i))

theorem Piece.parent (b : Piece p D V r) (i : ℕ) (pos : 0 < i) (hi : i < V.card) :
    localPar p V i < i ∧ idx V (localPar p V i) = p (idx V i) := by
  have ne := (sorted (pos.trans hi) hi).mpr pos
  rw [b.first] at ne
  obtain ⟨a,c⟩ := b.inner _ (idx_mem _ hi) ne.ne'
  exact ⟨(sorted (rank_mem a) hi).mp (by rw [undo a]; exact c),undo a⟩

def Piece.order (b : Piece p D V r) : StarLocal.Window.Order V.card where
  par := localPar p V
  depth := height (localPar p V)
  zero := by rw [height]; simp
  prior := fun i a c => (b.parent i a c).1
  inc := fun i a c => by rw [height,dif_pos (b.parent i a c).1]

theorem idx_inj (V : Finset ℕ) : Set.InjOn (idx V) ↑(range V.card) := by
  intro i hi j hj e
  have a := mem_range.mp hi
  have c := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun h => ((sorted c a).mpr h).ne e.symm)
    (le_of_not_gt fun h => ((sorted a c).mpr h).ne e)

theorem Piece.shallow (b : Piece p D V r) (sub : V ⊆ S)
    (deg : ∀ i, (StarCut.children p S i).card ≤ d) (R : ℕ) :
    ((range V.card).filter fun i => b.order.depth i < R).card ≤ (d+1)^R := by
  apply StarCut.shallow (r := 0) (p := localPar p V) b.order.depth
  · intro i hi ne
    have a := mem_range.mp hi
    have c := b.order.prior i (by omega) a
    exact ⟨mem_range.mpr (c.trans a),c,b.order.inc i (by omega) a⟩
  intro i
  let C := StarCut.children (localPar p V) (range V.card) i
  have incl : C.image (idx V) ⊆ StarCut.children p S (idx V i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v,w⟩ := mem_filter.mp hj
    have a := mem_range.mp u
    refine mem_filter.mpr ⟨sub (idx_mem j a),?_,(sorted (w.trans a) a).mpr w⟩
    rw [← (b.parent j (by omega) a).2,v]
  have z := (card_le_card incl).trans (deg _)
  rw [card_image_of_injOn ((idx_inj V).mono (show (↑C : Set ℕ) ⊆ ↑(range V.card) from
    fun _ hj => (mem_filter.mp hj).1))] at z
  exact z

structure Calendar (p : ℕ → ℕ) (d K : ℕ) (S : Finset ℕ) (m : ℕ) where
  past : ℕ → Finset ℕ
  block : ℕ → Finset ℕ
  root : ℕ → ℕ
  start : past 0 = ∅
  finish : past m = S
  advance : ∀ j < m, past (j+1) = past j ∪ block j
  valid : ∀ j < m, Piece p (past j) (block j) (root j)
  first : ∀ j < m, root j = 0 ↔ j = 0
  low : ∀ j < m, 0 < j → K ≤ (block j).card
  high : ∀ j < m, (block j).card ≤ 1+d*K

theorem calendar (h : StarCut.Schedule p d K S q) :
    Nonempty (Calendar p d K S (q+1)) := by
  induction h with
  | @start S cl hi =>
    refine ⟨⟨fun j => if j = 0 then ∅ else S,fun _ => S,fun _ => 0,
      rfl,rfl,?_,?_,?_,?_,fun _ _ => hi⟩⟩
    · intro j hj; obtain rfl : j = 0 := by omega
      simp
    · intro j hj; obtain rfl : j = 0 := by omega
      exact ⟨cl.1,disjoint_empty_left _,fun e => (e rfl).elim,cl.2⟩
    · intro j hj; omega
    · intro j hj pos; omega
  | @push S V q x prev dis lo hi r out lt inner ih =>
    obtain ⟨a⟩ := ih
    let D := fun j => if j ≤ q+1 then a.past j else S ∪ V
    let W := fun j => if j < q+1 then a.block j else V
    let y := fun j => if j < q+1 then a.root j else x
    refine ⟨⟨D,W,y,by simp [D,a.start],by simp [D],?_,?_,?_,?_,?_⟩⟩
    · intro j hj
      by_cases h : j < q+1
      · simp only [D,W,if_pos h,if_pos (show j ≤ q+1 by omega),
          if_pos (show j+1 ≤ q+1 by omega),a.advance j h]
      obtain rfl : j = q+1 := by omega
      simp [D,W,a.finish]
    · intro j hj
      by_cases h : j < q+1
      · simpa only [D,W,y,if_pos h,if_pos h.le] using a.valid j h
      obtain rfl : j = q+1 := by omega
      simp only [D,W,y,le_refl,if_true,lt_self_iff_false,if_false,a.finish]
      exact ⟨r,dis,fun _ => ⟨out,lt⟩,inner⟩
    · intro j hj
      unfold y
      split
      · exact a.first j (by omega)
      omega
    · intro j hj pos
      unfold W
      split
      · exact a.low j (by omega) pos
      exact lo
    · intro j hj
      unfold W
      split
      · exact a.high j (by omega)
      exact hi

namespace Calendar
variable (a : Calendar p d K S m)

theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ m) : a.past i ⊆ a.past j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [a.advance j (by omega)]
    exact (ih (by omega)).trans subset_union_left

theorem bound {i : ℕ} (hi : i ≤ m) : a.past i ⊆ S :=
  (a.mono hi le_rfl).trans (le_of_eq a.finish)

theorem enters {j : ℕ} (hj : j < m) : a.block j ⊆ a.past (j+1) := by
  rw [a.advance j hj]
  exact subset_union_right

theorem once {i j x : ℕ} (hi : i < m) (hj : j < m)
    (xi : x ∈ a.block i) (xj : x ∈ a.block j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (disjoint_left.mp (a.valid j hj).dis (a.mono l hj.le (a.enters hi xi)) xj).elim
  · exact l
  exact (disjoint_left.mp (a.valid i hi).dis (a.mono l hi.le (a.enters hj xj)) xi).elim

theorem moment (x : ℕ) (hx : x ∈ S) : ∃! j, j < m ∧ x ∈ a.block j := by
  have ex (i) (hi : i ≤ m) (h : x ∈ a.past i) : ∃ j < i, x ∈ a.block j := by
    induction i with
    | zero => simp [a.start] at h
    | succ i ih =>
      rw [a.advance i hi] at h
      rcases mem_union.mp h with b|b
      · obtain ⟨j,hj,e⟩ := ih (by omega) b
        exact ⟨j,by omega,e⟩
      exact ⟨i,by omega,b⟩
  obtain ⟨j,hj,e⟩ := ex m le_rfl (by rw [a.finish]; exact hx)
  exact ⟨j,⟨hj,e⟩,fun _ h => a.once h.1 hj h.2 e⟩

theorem volume (i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range i, (a.block j).card = (a.past i).card := by
  induction i with
  | zero => simp [a.start]
  | succ i ih =>
    rw [sum_range_succ,ih (by omega),a.advance i hi,card_union_of_disjoint (a.valid i hi).dis]

theorem squares : ∑ j ∈ range m, (a.block j).card ^ 2 ≤ (1+d*K)*S.card := by
  calc
    _ ≤ ∑ j ∈ range m, (1+d*K)*(a.block j).card := by
      apply sum_le_sum
      intro j hj
      rw [sq]
      exact Nat.mul_le_mul_right _ (a.high _ (mem_range.mp hj))
    _ = _ := by rw [← mul_sum,a.volume m le_rfl,a.finish]

include a in
theorem steps : m ≤ S.card := by
  have z := a.volume m le_rfl
  rw [a.finish] at z
  rw [← z]
  simpa using sum_le_sum (s := range m) (f := fun _ => 1)
    (g := fun j => (a.block j).card) fun j hj =>
      card_pos.mpr (show (a.block j).Nonempty from ⟨_,(a.valid j (mem_range.mp hj)).root⟩)

end Calendar
theorem program (t : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (deg : G.maxDegree ≤ d) (K : ℕ) :
    ∃ f p q, Listing G B B.card f p ∧ (range B.card).image f = B ∧
      Nonempty (Calendar p d K (range B.card) (q+1)) ∧ q*K < B.card := by
  have pos := card_pos.mpr ne
  obtain ⟨f,p,u⟩ := listCore t lk ne pos le_rfl
  have cl : StarCut.Closed p (range B.card) := by
    refine ⟨mem_range.mpr pos,fun i hi ni => ?_⟩
    have a := mem_range.mp hi
    have b := (u.parent i a (by omega)).1
    exact ⟨mem_range.mpr (b.trans a),b⟩
  obtain ⟨q,r,s⟩ := StarCut.splitTree _ cl d K (u.degree deg)
  rw [card_range] at s
  exact ⟨f,p,q,u,eq_of_subset_of_card_le u.sub
    (by rw [card_image_of_injOn u.inj,card_range]),calendar r,s⟩

theorem whole (t : G.IsTree) (deg : G.maxDegree ≤ d) (K : ℕ) :
    ∃ f p q, Listing G univ k f p ∧ (range k).image f = univ ∧
      Nonempty (Calendar p d K (range k) (q+1)) ∧ q*K < k := by
  have lk : Linked G univ := by
    intro H h x _ y _
    exact (t.connected.preconnected x y).mono (show G ≤ H from
      fun i j e => h i (mem_univ _) j (mem_univ _) e)
  obtain ⟨x⟩ := t.connected.nonempty
  simpa using program t lk ⟨x, mem_univ _⟩ deg K
end StarFive

namespace StarFive
open Finset SimpleGraph
open scoped Classical
variable {k d : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

/-- Each deleted component attaches to its own anchor in B. Anchors may coincide. -/
theorem anchored (t : G.IsTree) (deg : G.maxDegree ≤ d) (K : ℕ)
    (anchor : Fin k → Fin k) (inside : ∀ x, anchor x ∈ B)
    (fixed : ∀ x ∈ B, anchor x = x)
    (attach : ∀ x ∉ B, ∀ y, G.Adj x y → anchor x = anchor y) :
    ∃ f p q, Listing G B B.card f p ∧ (range B.card).image f = B ∧
      Nonempty (Calendar p d K (range B.card) (q+1)) ∧ q*K < B.card := by
  obtain ⟨z⟩ := t.connected.nonempty
  refine program t ?_ ⟨_,inside z⟩ deg K
  intro H h x hx y hy
  have walk {a b} (w : G.Walk a b) : H.Reachable (anchor a) (anchor b) := by
    induction w with
    | nil => exact .rfl
    | @cons i j _ e _ ih =>
      by_cases u : i ∈ B
      · by_cases v : j ∈ B
        · exact (show H.Adj (anchor i) (anchor j) by
            rw [fixed i u,fixed j v]; exact h i u j v e).reachable.trans ih
        rw [← attach j v i e.symm]
        exact ih
      rw [attach i u j e]
      exact ih
  simpa only [fixed x hx,fixed y hy] using walk (t.connected.preconnected x y).some
end StarFive
end
/- STAR-P05. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace StarFive
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- No pair regularity assumption. Includes the diagonal. -/
theorem initial (G : SimpleGraph (Fin n)) (p η : ℝ)
    (hp : p ≤ 1/10) (hη : 0 < η) (small : η ≤ 1/1000)
    (deg : ∀ v, |(G.degree v : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (x y : Fin n) :
    (4/5 : ℝ)*n ≤ ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) := by
  have low (v : Fin n) : (9/10 : ℝ)*n ≤ ((G.neighborFinset v).card : ℝ) := by
    rw [card_neighborFinset_eq_degree]
    have h : 9/10 ≤ 1-p+3/2*η-η^2 := by nlinarith
    linarith [(abs_le.mp (deg v)).1, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  have s := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  have u := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
  rw [Fintype.card_fin] at u
  have z : ((G.neighborFinset x).card : ℝ) + (G.neighborFinset y).card ≤
      n + ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) := by
    exact_mod_cast (show (G.neighborFinset x).card + (G.neighborFinset y).card ≤
      n + (G.neighborFinset x ∩ G.neighborFinset y).card by omega)
  linarith [low x,low y]

/-- One-sided transfer. C is normalized by the original host order. -/
theorem transfer (C C' x r b e : ℝ) (hx : 0 ≤ x) (half : 2*x ≤ 1)
    (cap : r^2 ≤ 1) (hb : 0 ≤ b) (old : 4/5*r^2-b ≤ C)
    (loss : C - C' ≤ 2*x*C + e) :
    4/5*(r*(1-x))^2 - (b+e+x^2) ≤ C' := by
  have a := mul_le_mul_of_nonneg_left old (sub_nonneg.mpr half)
  have z := mul_le_mul_of_nonneg_left cap (sq_nonneg x)
  linarith [mul_nonneg hx hb, sq_nonneg x]

/-- The error does not gain a factor exponential in the number of trees. -/
theorem trajectory (m : ℕ) (C x r e : ℕ → ℝ)
    (start : 4/5 ≤ C 0) (one : r 0 = 1)
    (rate : ∀ i < m, 0 ≤ x i ∧ 2*x i ≤ 1)
    (upd : ∀ i < m, r (i+1) = r i*(1-x i))
    (err : ∀ i < m, 0 ≤ e i)
    (loss : ∀ i < m, C i - C (i+1) ≤ 2*x i*C i + e i) :
    ∀ j ≤ m, 0 ≤ r j ∧ r j ≤ 1 ∧
      4/5*(r j)^2 - ∑ i ∈ range j, (e i + (x i)^2) ≤ C j := by
  intro j
  induction j with
  | zero => intro _; simpa [one] using start
  | succ j ih =>
    intro h
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨u,v⟩ := rate j h
    rw [upd j h,sum_range_succ,← add_assoc]
    refine ⟨mul_nonneg a (by linarith), ?_, transfer _ _ _ _ _ _ u v (by nlinarith) ?_ c (loss j h)⟩
    · nlinarith
    exact sum_nonneg fun i hi => add_nonneg (err i ((mem_range.mp hi).trans h)) (sq_nonneg _)

theorem compensated (m : ℕ) (C x r e M : ℕ → ℝ) (b : ℝ)
    (start : 4/5 ≤ C 0) (one : r 0 = 1)
    (rate : ∀ i < m, 0 ≤ x i ∧ 2*x i ≤ 1)
    (upd : ∀ i < m, r (i+1) = r i*(1-x i))
    (err : ∀ i < m, 0 ≤ e i)
    (noise : ∀ i ≤ m, |M i| ≤ b)
    (loss : ∀ i < m, C i - C (i+1) ≤ 2*x i*C i + e i + (M (i+1) - M i)) :
    ∀ j ≤ m, 4/5*(r j)^2 - ∑ i ∈ range j, (e i + (x i)^2) - 2*b ≤ C j := by
  let F := fun i => C i + M i + b
  have good (i) (hi : i ≤ m) : C i ≤ F i := by
    unfold F
    linarith [(abs_le.mp (noise i hi)).1]
  have step (i) (hi : i < m) : F i - F (i+1) ≤ 2*x i*F i + e i := by
    have a := mul_le_mul_of_nonneg_left (good i hi.le) (rate i hi).1
    unfold F at *
    linarith [loss i hi]
  intro j hj
  have h := (trajectory m F x r e (start.trans (good 0 (Nat.zero_le _))) one rate upd err step j hj).2.2
  unfold F at h
  linarith [(abs_le.mp (noise j hj)).2]


/-- Exact row loss charged only on the old intersection. -/
theorem pairLoss {V : Type} [DecidableEq V] (A B X Y : Finset V) :
    (A ∩ B).card ≤ ((A \ X) ∩ (B \ Y)).card +
      ((A ∩ B) ∩ X).card + ((A ∩ B) ∩ Y).card := by
  have sub : A ∩ B ⊆ (((A \ X) ∩ (B \ Y)) ∪ ((A ∩ B) ∩ X)) ∪ ((A ∩ B) ∩ Y) := by
    intro z hz
    by_cases y : z ∈ Y
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,y⟩)
    apply mem_union_left
    by_cases x : z ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,x⟩)
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,x⟩,mem_sdiff.mpr ⟨b,y⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
end
end StarFive
