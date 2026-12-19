import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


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

