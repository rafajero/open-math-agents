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



/-!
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



/-!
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


/-!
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

