-- OEIS A000166. A limitation of bounded square tests for derangements.
-- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
-- Partial result. See barrierX at the end. For each B there is a single
-- parameter in the negative Jacobi branch passing every modulus up to B.
-- The shift 13 still yields a prime witness. No assertion is made for
-- parameters surviving both shift-13 tests, or for the conjecture as a whole.
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Eval

namespace A000166

theorem recurrence_mod (q j : ℕ) :
    (numDerangements (j + 1) : ZMod q) =
      ((j : ZMod q) + 1) * (numDerangements j : ZMod q) - (-1 : ZMod q) ^ j := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (numDerangements_succ j)
  push_cast at h
  exact h

/-- Um deslocamento múltiplo de q altera o resíduo apenas pelo sinal. -/
theorem transfer (q d : ℕ) (hq : q ∣ d) (s : ℕ) :
    (numDerangements (d + s) : ZMod q) =
      (-1 : ZMod q) ^ d * (numDerangements s : ZMod q) := by
  have hd : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).2 hq
  induction s with
  | zero =>
    simp only [Nat.add_zero, numDerangements_zero, Nat.cast_one, mul_one]
    cases d with
    | zero => simp
    | succ j =>
      rw [recurrence_mod q j, pow_succ]
      rw [Nat.cast_succ] at hd
      rw [hd]
      ring
  | succ s ih =>
    rw [← Nat.add_assoc, recurrence_mod q (d + s), recurrence_mod q s, ih]
    rw [Nat.cast_add, hd, zero_add, pow_add]
    ring

end A000166

/- L01 and L02 from A000166Aligned, 141f0c13, Rafael Jerônimo de Lima e Silva with Codex. -/
namespace A000166.Window

def JacobiAt (n q : ℕ) : Prop :=
  ∃ r : ℕ, Odd r ∧ 2 * r < n ∧ q.Prime ∧ q ∣ n - r ∧
    jacobiSym (-(numDerangements r : ℤ)) q = -1

def EulerAt (n q : ℕ) : Prop :=
  ∃ s t : ℕ, 2 * s < n ∧ q.Prime ∧ 2 * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

theorem lift_value (n s q : ℕ) (hs : s ≤ n) (hd : q ∣ n - s) :
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) =
      (numDerangements n : ZMod q) := by
  have h := transfer q (n - s) hd s
  rw [Nat.sub_add_cancel hs] at h
  push_cast
  exact h.symm

theorem euler_iff (n q : ℕ) (hp : q.Prime) (ho : Odd q) (hq : q < n) :
    EulerAt n q ↔ ¬ IsSquare (numDerangements n : ZMod q) := by
  let : Fact q.Prime := ⟨hp⟩
  have hodd := Nat.odd_iff.mp ho
  constructor
  · rintro ⟨s,t,hs,_,ht,hd,hnz,htest⟩ hsq
    rw [lift_value n s q (by omega) hd, show t = q / 2 by omega] at htest
    have hz : (numDerangements n : ZMod q) ≠ 0 := by
      rw [← lift_value n s q (by omega) hd]
      push_cast
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (fun h => hnz ((ZMod.natCast_eq_zero_iff _ _).mp h))
    exact htest ((ZMod.euler_criterion q hz).mp hsq)
  · intro h
    have hz : (numDerangements n : ZMod q) ≠ 0 := fun e => h (e.symm ▸ IsSquare.zero)
    let s := n % q
    have hs : 2 * s < n := by
      have hr := Nat.mod_lt n hp.pos
      have hk := Nat.mod_add_div n q
      have h1 : 1 ≤ n / q := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 := Nat.mul_le_mul_left q h1
      dsimp [s]; omega
    have hd : q ∣ n - s := Nat.dvd_sub_mod _
    refine ⟨s,q / 2,hs,hp,by omega,hd,?_,?_⟩
    · intro hbad
      apply hz
      rw [← lift_value n s q (by omega) hd]
      push_cast
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hbad, mul_zero]
    · rw [lift_value n s q (by omega) hd]
      exact fun e => h ((ZMod.euler_criterion q hz).mpr e)

theorem odd_index (n q : ℕ) (he : Even n) (ho : Odd q) (hq : q < n)
    (h : 3 * q ≤ n ∨ n < 2 * q) : ∃ r, Odd r ∧ 2 * r < n ∧ q ∣ n - r := by
  have he' := Nat.even_iff.mp he
  have ho' := Nat.odd_iff.mp ho
  by_cases small : n < 4 * q
  · rcases h with h|h
    · exact ⟨n - 3 * q, Nat.odd_iff.mpr (by omega), by omega,
        by rw [Nat.sub_sub_self h]; exact dvd_mul_left _ _⟩
    · exact ⟨n - q, Nat.odd_iff.mpr (by omega), by omega,
        by rw [Nat.sub_sub_self hq.le]⟩
  let u := n % (2 * q)
  have hu : u < 2 * q := Nat.mod_lt _ (by omega)
  have hu' : u % 2 = 0 := (Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)).trans he'
  have hd : q ∣ n - u := dvd_trans (dvd_mul_left q 2) (Nat.dvd_sub_mod _)
  by_cases low : u < q
  · exact ⟨u + q, Nat.odd_iff.mpr (by omega), by omega,
      by rw [← Nat.sub_sub]; exact Nat.dvd_sub hd (dvd_refl _)⟩
  · exact ⟨u - q, Nat.odd_iff.mpr (by omega), by omega,
      by rw [show n - (u - q) = n - u + q by omega]; exact dvd_add hd (dvd_refl _)⟩

theorem jacobi_iff (n q : ℕ) (he : Even n) (hp : q.Prime) (ho : Odd q) (hq : q < n) :
    JacobiAt n q ↔ EulerAt n q ∧ (3 * q ≤ n ∨ n < 2 * q) := by
  let : Fact q.Prime := ⟨hp⟩
  rw [euler_iff n q hp ho hq]
  have key (r : ℕ) (hr : Odd r) (hs : 2 * r < n) (hd : q ∣ n - r) :
      (jacobiSym (-(numDerangements r : ℤ)) q = -1) ↔
        ¬ IsSquare (numDerangements n : ZMod q) := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, ← lift_value n r q (by omega) hd]
    have hn : Odd (n - r) := Nat.odd_iff.mpr (by
      have := Nat.odd_iff.mp hr
      have := Nat.even_iff.mp he
      omega)
    rw [hn.neg_one_pow, neg_one_mul]
  constructor
  · rintro ⟨r,hr,hs,_,hd,hj⟩
    refine ⟨(key r hr hs hd).mp hj, ?_⟩
    obtain ⟨m,hm⟩ := hd
    have := Nat.odd_iff.mp hr
    have := Nat.even_iff.mp he
    by_cases hm3 : 3 ≤ m
    · have ht := Nat.mul_le_mul_left q hm3
      omega
    · interval_cases m <;> omega
  · rintro ⟨h,hwin⟩
    obtain ⟨r,hr,hs,hd⟩ := odd_index n q he ho hq hwin
    exact ⟨r,hr,hs,hp,hd,(key r hr hs hd).mpr h⟩

end A000166.Window

namespace A000166.Quad.R35
open Window

def Witness (n q : ℕ) : Prop :=
  q.Prime ∧ Odd q ∧ q < n ∧ JacobiAt n q ∧ EulerAt n q ∧
    (3*q ≤ n ∨ n < 2*q) ∧ ¬ IsSquare (numDerangements n : ZMod q)

theorem extractOdd (n d m : ℕ) (he : Even n) (ho : Odd d) (hs : 2*d < n)
    (hd : m ∣ n-d) (hj : jacobiSym ((-1:ℤ)^d * (numDerangements d : ℤ)) m = -1) :
    ∃ q : ℕ, q ∣ m ∧ q ∣ n-d ∧ Witness n q := by
  obtain ⟨q,hp,hq,hj'⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hq' := hq.trans hd
  have he' := Nat.even_iff.mp he
  have ho' := Nat.odd_iff.mp ho
  have hodd : Odd q := by
    apply Nat.odd_iff.mpr
    by_contra hn
    have h2 : 2 ∣ q := by omega
    have := h2.trans hq'
    omega
  have hlt : q < n := by
    have := Nat.le_of_dvd (by omega : 0 < n-d) hq'
    omega
  rw [ho.neg_one_pow,neg_one_mul] at hj'
  have hJ : JacobiAt n q := ⟨d,ho,hs,hp,hq',hj'⟩
  obtain ⟨hE,hw⟩ := (jacobi_iff n q he hp hodd hlt).mp hJ
  exact ⟨q,hq,hq',hp,hodd,hlt,hJ,hE,hw,(euler_iff n q hp hodd hlt).mp hE⟩

end A000166.Quad.R35

namespace A000166.Quad.R35
def P : ℕ := 1468457


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem primeP : P.Prime := by
  have tab : ∀ i j : Fin 35, 2 ≤ 35*i.val+j.val → ¬35*i.val+j.val ∣ P := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  intro m hm h
  have hs : Nat.sqrt P < 1225 := by decide +kernel
  have ht := tab ⟨m/35,by omega⟩ ⟨m%35,by omega⟩
  dsimp only at ht
  rw [Nat.div_add_mod] at ht
  exact ht hm


def signP (x : ℕ) := jacobiSym (3*(x:ℤ)-10) P

end A000166.Quad.R35

namespace A000166.Quad.R27

def HasRoot (k N m : ℕ) : Prop := ∃ y : ℕ, y^k ≡ N [MOD m]

theorem linearize (k y h q : ℕ) (hh : q ∣ h*h) :
    (y+h)^(k+1) ≡ y^(k+1) + (k+1)*y^k*h [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hh
  rw [Nat.cast_mul] at hz
  push_cast
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),ih]
    have hx := congrArg (fun v : ZMod q => ((k:ZMod q)+1)*(y:ZMod q)^k*v) hz
    simp only [mul_zero] at hx
    rw [← add_zero ((y:ZMod q)^(k+1+1)+_),← hx]
    push_cast
    ring

theorem solveUnit (p a c : ℕ) (hp : p.Prime) (ha : ¬p ∣ a) :
    ∃ t : ℕ, a*t ≡ c [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp ha
  refine ⟨((a:ZMod p)⁻¹*c).val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem liftStep (p k N y r : ℕ) (hp : p.Prime) (hr : 0 < r)
    (hk : ¬p ∣ k+1) (hu : ¬p ∣ N) (hy : y^(k+1) ≡ N [MOD p^r]) :
    HasRoot (k+1) N (p^(r+1)) := by
  have hd : p ∣ p^r := dvd_pow_self _ (by omega)
  have hy' : ¬ p ∣ y := by
    intro h
    have h1 : p ∣ y^(k+1) := h.trans (dvd_pow_self _ (by omega))
    exact hu (Nat.modEq_zero_iff_dvd.mp ((hy.symm.of_dvd hd).trans
      (Nat.modEq_zero_iff_dvd.mpr h1)))
  have ha : ¬p ∣ (k+1)*y^k := fun h =>
    (hp.dvd_mul.mp h).elim hk (fun ht => hy' (hp.dvd_of_dvd_pow ht))
  let T := N + p^(r+1)*y^(k+1)
  have hT : T ≡ N [MOD p^(r+1)] := by
    simp [T,Nat.ModEq,Nat.add_mod]
  have ht : y^(k+1) ≤ T := by
    have h := Nat.le_mul_of_pos_left (y^(k+1)) (pow_pos hp.pos (r+1))
    dsimp [T]
    omega
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' ht).mp
    (hy.trans (hT.symm.of_dvd (pow_dvd_pow p (Nat.le_succ r))))
  obtain ⟨t,ht'⟩ := solveUnit p _ c hp ha
  refine ⟨y+p^r*t,?_⟩
  have h2 : p^(r+1) ∣ (p^r*t)*(p^r*t) := by
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_right _ _) (hd.trans (dvd_mul_right _ _))
  refine (linearize k y _ _ h2).trans (Nat.ModEq.trans ?_ hT)
  have h3 := (ht'.mul_left' (p^r)).add_left (y^(k+1))
  rw [show p^r*c=T-y^(k+1) by exact hc.symm,Nat.add_sub_of_le ht,← pow_succ] at h3
  rw [show (k+1)*y^k*(p^r*t) = p^r*((k+1)*y^k*t) by ring]
  exact h3

theorem liftAll (p k N : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k)
    (hu : ¬ p ∣ N) (h : HasRoot k N p) (r : ℕ) : HasRoot k N (p^r) := by
  cases k with
  | zero => exact False.elim (hk (dvd_zero _))
  | succ k =>
    induction r with
    | zero => exact ⟨0,by rw [pow_zero]; exact Nat.modEq_one⟩
    | succ r ih =>
      by_cases hr : r=0
      · simpa only [hr,zero_add,pow_one] using h
      obtain ⟨y,hy⟩ := ih
      exact liftStep p k N y r hp (by omega) hk hu hy

theorem combine (N k m n : ℕ) (hc : m.Coprime n)
    (hm : HasRoot k N m) (hn : HasRoot k N n) : HasRoot k N (m*n) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz,hw⟩ := Nat.chineseRemainder hc x y
  exact ⟨z,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨(hz.pow k).trans hx,(hw.pow k).trans hy⟩⟩

end A000166.Quad.R27

namespace A000166.Quad.R39
open R27 R35

def Large (u : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 37 ≤ p

def EligibleO (u : ℕ) := u%2=1 ∧ 10000 < 3*u^2+1 ∧ ¬3 ∣ u ∧ ¬11 ∣ u ∧ ¬23 ∣ u ∧ ¬29 ∣ u ∧ ¬31 ∣ u

theorem primeRoots (k N M : ℕ) (hM : 0 < M) :
    HasRoot k N M ↔ ∀ p : ℕ, p.Prime → p ∣ M → HasRoot k N (p^M.factorization p) := by
  constructor
  · rintro ⟨z,hz⟩ p _ _
    exact ⟨z,hz.of_dvd (Nat.ordProj_dvd M p)⟩
  intro h
  have aux (s : Finset ℕ) (hs : s ⊆ M.primeFactors) :
      HasRoot k N (∏ p ∈ s, p^M.factorization p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by rw [Finset.prod_empty]; exact Nat.modEq_one⟩
    | @insert p s hn ih =>
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self _ _))
      have ht : s ⊆ M.primeFactors := Finset.Subset.trans (Finset.subset_insert p s) hs
      rw [Finset.prod_insert hn]
      refine combine _ _ _ _ (Nat.Coprime.prod_right ?_) (h p hp hd) (ih ht)
      intro q hq
      have hne : p ≠ q := by rintro rfl; contradiction
      exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (ht hq))).mpr hne).pow _ _
  exact (Nat.prod_primeFactors_pow_factorization hM.ne').symm ▸ aux _ (Finset.Subset.refl _)

theorem prescribeX (B : ℕ) :
    ∃ u : ℕ, 1 < u ∧ u ≡ 3 [MOD P] ∧
    (∀ q : ℕ, q ≤ B → P.Coprime q → u ≡ 1 [MOD q]) ∧
    (∀ q : ℕ, q.Prime → q ∣ u → B < q) := by
  let s := (Finset.range (B+1)).filter fun q => P.Coprime q
  have hc : P.Coprime (∏ i ∈ s, i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu,ht⟩ := Nat.chineseRemainder hc 3 1
  have hl : 1 < u := by
    change u % 1468457 = 3 % 1468457 at hu
    have := Nat.mod_le u 1468457
    omega
  have hs : ∀ q : ℕ, q ≤ B → P.Coprime q → u ≡ 1 [MOD q] := by
    intro q hq hn
    exact ht.of_dvd (Finset.dvd_prod_of_mem (fun i : ℕ => i) (s := s)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩))
  refine ⟨u,hl,hu,hs,?_⟩
  intro q hp hd
  by_contra! hq
  by_cases hn : q = P
  · subst q
    exact (by decide : ¬P ∣ 3) ((hu.dvd_iff (dvd_refl _)).mp hd)
  · exact hp.not_dvd_one (((hs q hq ((Nat.coprime_primes primeP hp).mpr (Ne.symm hn))).dvd_iff (dvd_refl _)).mp hd)

theorem negativeX (u : ℕ) (hu : u ≡ 3 [MOD P]) : signP (u^2) = -1 := by
  have h : signP (u^2) = jacobiSym 17 P := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu.pow 2)
    push_cast at hh ⊢
    rw [hh]
    ring
  rw [h,jacobiSym.mod_right 17 (by decide : Odd P)]
  decide +kernel

theorem transportX (u r q : ℕ) (hr : r ≤ u) (ho : Odd u) (hor : Odd r)
    (he : u ≡ r [MOD q]) :
    (numDerangements (3*u^2+1) : ZMod q) = (numDerangements (3*r^2+1) : ZMod q) := by
  have le := Nat.pow_le_pow_left hr 2
  have hd := (Nat.modEq_iff_dvd' (by omega : 3*r^2+1 ≤ 3*u^2+1)).mp
    (((he.symm.pow 2).mul_left 3).add_right 1)
  have ev : Even (3*u^2+1-(3*r^2+1)) := by
    have := Nat.odd_iff.mp (ho.pow (n:=2))
    have := Nat.odd_iff.mp (hor.pow (n:=2))
    rw [Nat.even_iff]
    omega
  have h := transfer _ _ hd (3*r^2+1)
  rwa [Nat.sub_add_cancel (by omega),ev.neg_one_pow,one_mul] at h

theorem rootsX (u M : ℕ) (hu : 3 ≤ u) (ho : Odd u) (hp : u ≡ 3 [MOD P])
    (hM : 0 < M) (hc : ∀ m : ℕ, m ≤ M → P.Coprime m → u ≡ 1 [MOD m]) :
    HasRoot 2 (numDerangements (3*u^2+1)) M := by
  apply (primeRoots _ _ _ hM).mpr
  intro p hpr _
  by_cases h : p = P
  · subst p
    have h28 : numDerangements (3*u^2+1) ≡ numDerangements 28 [MOD P] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (transportX u 3 P hu ho (by decide) hp)
    have hunit : ¬P ∣ numDerangements (3*u^2+1) :=
      fun hd => (by decide +kernel : ¬P ∣ numDerangements 28) ((h28.dvd_iff (dvd_refl _)).mp hd)
    exact liftAll P 2 _ primeP (by decide) hunit
      ⟨296879,(by decide +kernel : 296879^2 ≡ numDerangements 28 [MOD P]).trans h28.symm⟩ _
  · have hco := ((Nat.coprime_primes primeP hpr).mpr (Ne.symm h)).pow_right (M.factorization p)
    have hle := Nat.le_of_dvd hM (Nat.ordProj_dvd M p)
    have he := transportX u 1 _ (by omega) ho (by decide) (hc _ hle hco)
    exact ⟨3,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [he,show numDerangements (3*1^2+1) = 3^2 by decide])⟩

theorem escapeX (u : ℕ) (hu : 3 ≤ u) (ho : Odd u) (he : u ≡ 1 [MOD 9163171728]) :
    ∃ q : ℕ, q ∣ u-2 ∧ q ∣ 3*u^2+1-13 ∧ Witness (3*u^2+1) q := by
  have hn : Even (3*u^2+1) := (Odd.mul (by decide : Odd 3) (ho.pow (n:=2))).add_odd (by decide)
  have hx := Nat.pow_le_pow_left hu 2
  have hd : 3*u^2+1-13=3*((u-2)*(u+2)) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ u by omega)
    rw [Nat.add_sub_cancel_left]
    exact Nat.sub_eq_of_eq_add (by ring)
  refine extractOdd _ 13 _ hn (by decide) (by omega) ?_ ?_
  · rw [hd]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · have hm : Odd (u-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
    have hr : (u-2)%9163171728=9163171727 := by
      change u%9163171728 = 1%9163171728 at he
      omega
    rw [show (-1:ℤ)^13 * (numDerangements 13 : ℤ) = -2290792932 by decide +kernel,
        jacobiSym.mod_right _ hm,show 4*(-2290792932:ℤ).natAbs=9163171728 by decide,hr]
    norm_num

theorem barrierX (B : ℕ) :
    ∃ u : ℕ, B < u ∧ EligibleO u ∧ Large u ∧ signP (u^2) = -1 ∧
      (∀ p : ℕ, p.Prime → p ∣ u → B < p) ∧
      (∃ z : ℕ, ∀ m : ℕ, 0 < m → m ≤ B → z^2 ≡ numDerangements (3*u^2+1) [MOD m]) ∧
      (∀ q : ℕ, Witness (3*u^2+1) q → B < q) ∧
      (∃ q : ℕ, q ∣ u-2 ∧ q ∣ 3*u^2+1-13 ∧ Witness (3*u^2+1) q) := by
  let M := B.factorial
  obtain ⟨u,hu,hp,hc,hs⟩ := prescribeX (M+B+9163171728)
  have hmp := Nat.minFac_prime (show u ≠ 1 by omega)
  have hml := hs _ hmp (Nat.minFac_dvd u)
  have hle := Nat.le_of_dvd (show 0 < u by omega) (Nat.minFac_dvd u)
  have nd : ∀ p : ℕ, p.Prime → p ≤ 31 → ¬p ∣ u := by
    intro p hpr hl hd
    have := hs p hpr hd
    omega
  have ho : Odd u := Nat.odd_iff.mpr (by
    have := nd 2 (by decide) (by decide)
    omega)
  have hsign := negativeX u hp
  have hsquare := Nat.pow_le_pow_left (show 100 ≤ u by omega) 2
  have hell : EligibleO u := ⟨Nat.odd_iff.mp ho,by omega,nd 3 (by decide) (by decide),
    nd 11 (by decide) (by decide),nd 23 (by decide) (by decide),
    nd 29 (by decide) (by decide),nd 31 (by decide) (by decide)⟩
  obtain ⟨z,hz⟩ := rootsX u M (by omega) ho hp (Nat.factorial_pos _)
    (fun m hm => hc m (by omega))
  have sim : ∀ m : ℕ, 0 < m → m ≤ B → z^2 ≡ numDerangements (3*u^2+1) [MOD m] :=
    fun _ hm hl => hz.of_dvd (Nat.dvd_factorial hm hl)
  refine ⟨u,by omega,hell,⟨_,hmp,Nat.minFac_dvd u,by omega⟩,hsign,
    fun p hpr hd => by have := hs p hpr hd; omega,⟨z,sim⟩,?_,
    escapeX _ (by omega) ho (hc _ (by omega) (by decide))⟩
  intro q hw
  by_contra! hq
  apply hw.2.2.2.2.2.2
  refine ⟨(z:ZMod q),?_⟩
  rw [← pow_two,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
  exact (sim q hw.1.pos hq).symm

end A000166.Quad.R39
