import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Trading polynomial tail decay for degree capacity
@rafajero with Codex, GCL-P03. Adapted from TreePacking743.Budget.tilt
by @wcwishson, Apache-2.0, commit 62297f5fbb3c5dc5ceb7901820208242c5dc50d2.
This is the analytic inequality. Applications must still check every union bound.
-/
namespace TailBudget743
open Real

theorem tilt {n ε C D : ℝ} (q : ℕ) (hn : 1 < n)
    (he : 0 < ε) (hu : ε ≤ 1) (hc : 1 ≤ C) (hd : 0 ≤ D)
    (size : 4 * q * C * D * log n ≤ ε^2 * n) :
    ∃ s : ℝ, 0 ≤ s ∧ s * D ≤ 1 ∧
      exp (s^2 * (D * (C*n)) - s*(ε*n)) ≤ 1/n^q := by
  have hn' : 0 < n := by linarith
  have hp := log_pos hn
  let s := 2 * q * log n / (ε*n)
  have hs : 0 ≤ s := by unfold s; positivity
  have base : s*(ε*n) = 2*q*log n := div_mul_cancel₀ _ (by positivity)
  have cap : s*D*C ≤ ε/2 := by
    unfold s
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ε*n)]
    linarith only [size]
  have low : s*D ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg hs hd)
    linarith only [this,cap,hu]
  refine ⟨s,hs,low,?_⟩
  rw [← exp_log (by positivity : 0 < n^q),one_div,← exp_neg,exp_le_exp,log_pow]
  linarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg hs hn'.le),base]

theorem reserve {n ε C D : ℝ} (hn : 1 < n)
    (he : 0 < ε) (hu : ε ≤ 1) (hc : 1 ≤ C) (hd : 39 ≤ D)
    (size : 160 * C * D * log n ≤ ε^2 * n) :
    ∃ s : ℝ, 0 ≤ s ∧ s * (D+1) ≤ 1 ∧
      exp (s^2 * ((D+1) * (C*n)) - s*(ε*n)) ≤ 1/n^39 := by
  apply tilt 39 hn he hu hc (by linarith)
  have room := mul_le_mul_of_nonneg_right (show 156*(D+1) ≤ 160*D by linarith)
    (mul_nonneg (show 0 ≤ C by linarith) (log_pos hn).le)
  norm_num
  linarith only [size,room]
end TailBudget743

/-
GCL-P03: reproducible source of the full application, as a unified diff.
Based on the Apache-2.0 formalization by @wcwishson. Keep its original credits.
Source URL, to be saved as Candidate.lean:
https://github.com/wcwishson/open-math-agents/raw/62297f5fbb3c5dc5ceb7901820208242c5dc50d2/proofs/Erdos743.erdos_743.variants.almost_linear_degree.lean
Source SHA-256 34f72257db844015ecdb42d1311b59f1043cf53651cc3c184da1bf6cf3dc273e
Extract everything between BEGIN-DIFF and END-DIFF (exclusive), keeping whitespace.
patch -o All03.lean Candidate.lean < Delta03.patch
Result SHA-256 22ef91338e2b2e4964419cc2f078639f26998e2c0f4852689b32f3c27caf511f
Compile with Lean and Mathlib 4.33.1 plus FormalConjectures.ErdosProblems.743.
Inspect Boost743.enlarged, Boost743.plusOne and GCL743P03.
The degree budget changes from 160 to 156 while the parameter-selection
denominator stays 160. The proof gives an existential witness, not a
statement about every admissible witness of the original theorem.
BEGIN-DIFF
--- Candidate.lean
+++ All03.lean
@@ -31439,4 +31439,21 @@
 end
 
+
+-- Adapted by @rafajero with Codex. Original proof by @wcwishson:
+-- https://github.com/wcwishson/open-math-agents/blob/62297f5fbb3c5dc5ceb7901820208242c5dc50d2/proofs/Erdos743.erdos_743.variants.almost_linear_degree.lean
+-- Tail exponent 39, analytic cost 156, original selection denominator 160.
+namespace Boost743
+open Filter
+open scoped Classical
+noncomputable def factor (n k : ℕ) : ℝ := if k ≤ n/2 then 1 else 40/39
+theorem pos (n k) : 0 < factor n k := by unfold factor; split <;> norm_num
+theorem le (n k) : factor n k ≤ 40/39 := by unfold factor; split <;> norm_num
+theorem small {n k} (h : k ≤ n/2) : factor n k = 1 := if_pos h
+def Statement : Prop :=
+  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
+    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
+      ((T k).maxDegree : ℝ) ≤ factor n k * (c*n/Real.log n)) →
+    Erdos743.IsPacking n (Set.Icc 2 n) T
+end Boost743
 -- OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2
 -- Source: https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.lean (via LTS Wiki)
@@ -31905,5 +31922,5 @@
   ∀ d > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
   ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
-    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
+    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ Boost743.factor n k * (c * n / Real.log n)) →
     J ⊆ Icc 3 (n / 2) →
     J.card = n/8000000 →
@@ -32022,5 +32039,5 @@
   ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k))
     (J : Finset ℕ), (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
-      ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
+      ((T k).maxDegree:ℝ) ≤ Boost743.factor n k * (c*n/Real.log n)) →
     J ⊆ Icc 3 (n/2) → J.card = n/8000000 →
     (∀ k ∈ J, n/8000000 ≤ (univ.filter (fun x => (T k).degree x = 1)).card) →
@@ -32140,5 +32157,5 @@
   ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
   ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
-  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
+  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ Boost743.factor n k * (c*n/Real.log n)) →
   J ⊆ Icc 3 (n/2) → J.card = n/8000000 →
   (∀ k ∈ J, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
@@ -32234,5 +32251,5 @@
   ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
   ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
-  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
+  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ Boost743.factor n k * (c*n/Real.log n)) →
   J ⊆ Icc 3 (n/2) → J.card = n/8000000 →
   (∀ k ∈ J, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
@@ -36542,5 +36559,5 @@
   cost : 1 ≤ C
   unit : 1 ≤ D
-  size : 160 * C * D * log n ≤ ε^2 * n
+  size : 156 * C * D * log n ≤ ε^2 * n
 namespace Budget
 variable {n ε C D : ℝ} (B : Budget n ε C D)
@@ -36549,5 +36566,5 @@
 theorem tilt :
     ∃ s : ℝ, 0 ≤ s ∧ s * D ≤ 1 ∧
-      exp (s^2 * (D * (C*n)) - s*(ε*n)) ≤ 1/n^40 := by
+      exp (s^2 * (D * (C*n)) - s*(ε*n)) ≤ 1/n^39 := by
   have hn := B.large
   have hn' : 0 < n := by linarith
@@ -36556,9 +36573,9 @@
   have hd : 0 < D := by linarith [B.unit]
   have hp := log_pos hn
-  let s := 80 * log n / (ε*n)
+  let s := 78 * log n / (ε*n)
   have hs : 0 ≤ s := by unfold s; positivity
-  have base : s*(ε*n) = 80*log n := div_mul_cancel₀ _ (by positivity)
+  have base : s*(ε*n) = 78*log n := div_mul_cancel₀ _ (by positivity)
   have cap : s*D*C ≤ ε/2 := by
-    rw [show s = _ from (rfl : s = 80*log n / (ε*n)),
+    rw [show s = _ from (rfl : s = 78*log n / (ε*n)),
       div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ε*n)]
     linarith only [B.size]
@@ -36567,5 +36584,5 @@
     linarith only [this,cap,B.small]
   refine ⟨s,hs,low,?_⟩
-  rw [← exp_log (by positivity : 0 < n^40),one_div,← exp_neg,exp_le_exp,log_pow]
+  rw [← exp_log (by positivity : 0 < n^39),one_div,← exp_neg,exp_le_exp,log_pow]
   norm_num
   linarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg hs hn'.le),base]
@@ -36580,5 +36597,5 @@
   size := by
     apply le_trans _ B.size
-    exact mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr : 160*C' ≤ 160*C) hd
+    exact mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr : 156*C' ≤ 156*C) hd
       (by linarith) (by linarith [B.cost])) (log_pos B.large).le
 end Budget
@@ -36590,5 +36607,5 @@
     (hl : l ≤ m) (b : Budget n ε C D) (r : ∀ i < l, R i ≤ D)
     (total : ∑ i ∈ range l, M i ≤ C * n) :
-    (K.run w m).pr (fun z => ε*n < |K.err X l z|) ≤ 2 / n^40 := by
+    (K.run w m).pr (fun z => ε*n < |K.err X l z|) ≤ 2 / n^39 := by
   have hd := b.unit
   obtain ⟨s,hs,sc,cap⟩ := b.tilt
@@ -36673,5 +36690,5 @@
     (hl : l ≤ m) (b : Budget n ε C D) (r : ∀ i < l, R i ≤ D)
     (total : ∑ i ∈ range l, M i ≤ C * n) :
-    (K.run w m).Likely (2 / n^40) (fun z => |K.err X l z| ≤ ε*n) := by
+    (K.run w m).Likely (2 / n^39) (fun z => |K.err X l z| ≤ ε*n) := by
   simpa only [Law.Likely,not_le] using h.poly w hl b r total
 
@@ -37818,5 +37835,5 @@
 
 theorem quiet (le : l ≤ m) (T : Finset (Fin n)) :
-    (X.path m).Likely (2/n^40 + 2/n^40) (X.Quiet ε l T) := by
+    (X.path m).Likely (2/n^39 + 2/n^39) (X.Quiet ε l T) := by
   let z := fun _ : ℕ => X.start
   have a : X.process.Bounded (observe T) (fun _ => 1) (fun _ => 1) l :=
@@ -37839,5 +37856,5 @@
 
 theorem calm : (X.path m).Likely (1/(n:ℝ)^25) (X.Calm ε m) := by
-  let ρ := 2/(n:ℝ)^40 + 2/n^40
+  let ρ := 2/(n:ℝ)^39 + 2/n^39
   have per (l : ℕ) (le : l ≤ m) :
       (X.path m).Likely (n*ρ + n*(n*ρ))
@@ -37861,5 +37878,5 @@
   dsimp [ρ]
   field_simp
-  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 12
+  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 11
   have u := mul_le_mul_of_nonneg_right h3 hn.le
   linarith only [u,h2]
@@ -38960,7 +38977,7 @@
   have sc : (S.card:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast small
   apply (mul_le_mul sc (mul_le_mul_of_nonneg_right hm
-    (by positivity : 0 ≤ 2/(n:ℝ)^40 + 2/n^40)) (by positivity) (by positivity)).trans
+    (by positivity : 0 ≤ 2/(n:ℝ)^39 + 2/n^39)) (by positivity) (by positivity)).trans
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 7]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 6]
 
 theorem light (stable : ∀ j ≤ m, X.Stable p K (ceiling ξ ε K*n) j w)
@@ -39011,5 +39028,5 @@
       X.WeightTest m ε W w ∧ A w) := by
   let z := fun _ : ℕ => X.start
-  have per (y : Fin n) : (X.path m).Likely (2/(n:ℝ)^40)
+  have per (y : Fin n) : (X.path m).Likely (2/(n:ℝ)^39)
       (fun w => |X.process.err (Kernel.scaled W (observe (X.N y))) m w| ≤ ε*n) := by
     have a := X.process.scaled_bounded (X := observe (X.N y)) z hw
@@ -39021,6 +39038,6 @@
   rw [Fintype.card_fin]
   field_simp
-  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hi 13
-  linarith only [g,mul_le_mul_of_nonneg_right hi (pow_nonneg hn.le 13)]
+  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hi 12
+  linarith only [g,mul_le_mul_of_nonneg_right hi (pow_nonneg hn.le 12)]
 
 theorem sample (large : 3 ≤ (n:ℝ)) (d : Diet X.G X.U p (ξ*n)) (count : 1 ≤ ε*n)
@@ -41429,5 +41446,5 @@
 
 theorem quiet (k : Known r Z) (endle : l ≤ B.m) (R : Finset (Fin n)) :
-    (B.run D K ε).Likely (2/(n:ℝ)^40) (B.Quiet D K ε r l R Z) := by
+    (B.run D K ε).Likely (2/(n:ℝ)^39) (B.Quiet D K ε r l R Z) := by
   have total : ∑ _i ∈ range l, 4000*K^4 ≤ 4000*K^4*n := by
     rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
@@ -41596,7 +41613,7 @@
       (by rw [Fintype.card_fin]; omega : Fintype.card (Fin n) ≤ 2*n)
   apply (mul_le_mul rows (mul_le_mul_of_nonneg_right card
-    (by positivity : 0 ≤ 2/(n:ℝ)^40)) (by positivity) (by positivity)).trans
+    (by positivity : 0 ≤ 2/(n:ℝ)^39)) (by positivity) (by positivity)).trans
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 11]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 10]
 end Admissible
 end Book
@@ -41664,5 +41681,5 @@
   have := a.nn
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 18]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 17]
 
 theorem loads (ok : B.Balanced D K ε w) (reg : B.Regular K ε w) (x y : Fin n) :
@@ -41736,5 +41753,5 @@
     (B.run D K ε).Likely (1/(n:ℝ)^20) (B.Watched D K ε) := by
   have per (i j l : ℕ) (le : l ≤ B.m) (x : Fin n) :
-      (B.run D K ε).Likely (2/(n:ℝ)^40 + 2/(n:ℝ)^40) (B.Watch D K ε i j l x) :=
+      (B.run D K ε).Likely (2/(n:ℝ)^39 + 2/(n:ℝ)^39) (B.Watch D K ε i j l x) :=
     (a.quiet (colors_known i j) le {x}).and (a.quiet (weights_known i) le_rfl {x})
   let R := range B.m
@@ -41756,8 +41773,8 @@
     exact_mod_cast (show B.m+1 ≤ 2*n by omega)
   rw [Fintype.card_fin]
-  apply le_trans _ (show (n:ℝ)*(n*(2*n*(n*(2/n^40+2/n^40)))) ≤ 1/n^20 from ?_)
+  apply le_trans _ (show (n:ℝ)*(n*(2*n*(n*(2/n^39+2/n^39)))) ≤ 1/n^20 from ?_)
   · gcongr
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 16]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 15]
 
 theorem good : ∃ w, B.Good D K ε w := by
@@ -42234,5 +42251,5 @@
     (he : 0 < ε) (he1 : ε ≤ 1) :
     ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop,
-      let D := c*n/log n
+      let D := (40/39)*(c*n/log n)
       4 ≤ ε*n ∧ D ≤ ε*n ∧ RowBudget n ⌊ε*n⌋₊ D ε ∧ Budget n ε C (R*D) := by
   have cp := zero_lt_one.trans_le hc
@@ -42243,10 +42260,10 @@
   filter_upwards [eventual_degree pos,grow.eventually (eventually_ge_atTop 4)] with n log high
   change 4 ≤ ε*n at high
-  let D := c*n/Real.log n
+  let D := (40/39)*(c*n/Real.log n)
   have hn : (4:ℝ) ≤ n := high.trans (mul_le_of_le_one_left (by positivity) he1)
   have ln := zero_lt_one.trans_le log.1
-  have unit : 1 ≤ D := log.2
-  have step : 160*C*(R*D)*Real.log n ≤ ε^2*n := by
-    rw [show 160*C*(R*D)*Real.log n = c*(160*C*R)*n by unfold D; field_simp]
+  have unit : 1 ≤ D := by unfold D; linarith only [log.2]
+  have step : 156*C*(R*D)*Real.log n ≤ ε^2*n := by
+    rw [show 156*C*(R*D)*Real.log n = c*(160*C*R)*n by unfold D; field_simp; norm_num]
     exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)
   have main : Budget n ε C (R*D) :=
@@ -42254,5 +42271,5 @@
   have row := main.reduce hc le_rfl
     (le_mul_of_one_le_left (zero_le_one.trans unit) hr) unit
-  have bound : 160*D ≤ ε^2*n := by
+  have bound : 156*D ≤ ε^2*n := by
     apply le_trans _ row.size
     rw [mul_one]
@@ -42266,5 +42283,5 @@
   have b : ε*n/2 ≤ (⌊ε*n⌋₊:ℝ) := by linarith only [round,high]
   exact ⟨high,en,⟨by linarith only [hn],row,bpos,Nat.floor_le (by positivity),
-    by linarith only [unit,bound,mul_le_mul_of_nonneg_left b he.le]⟩,main⟩
+    by change D ≤ ε*↑⌊ε*n⌋₊; linarith only [unit,bound,mul_le_mul_of_nonneg_left b he.le]⟩,main⟩
 end TreePacking743
 namespace TreePacking743.Book
@@ -42391,5 +42408,5 @@
     ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop,
     ∀ B : Book n, B.m ≤ n →
-      (∀ i < B.m, (B.job i).Eligible (c*n/log n)) →
+      (∀ i < B.m, (B.job i).Eligible ((40/39)*(c*n/log n))) →
       (∀ i < B.m, α*n ≤ (n:ℝ)-(B.job i).steps) → d ≤ B.density B.m →
       ∃ w, B.Packed (δ*n) w := by
@@ -43166,5 +43183,5 @@
 theorem likely (s : X.Setup m b p K ξ ε D) (ht : Timed e m D) (size : Fintype.card A ≤ n)
     (g : Predictable e W) (T : Finset (Fin n)) :
-    (X.path m).Likely (2/(n:ℝ)^40)
+    (X.path m).Likely (2/(n:ℝ)^39)
       (fun z => |X.process.err (hits e W T) m z| ≤ ε*n) := by
   apply (bounded g X T m).likely _ le_rfl s.budget (fun i _ => ht.size i)
@@ -43237,5 +43254,5 @@
   have := s.large
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 13]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 12]
 end TreePacking743.Timed
 namespace TreePacking743.Timed
@@ -44119,8 +44136,8 @@
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast len) hc
   have good (x) := (bound x).likely z le_rfl budget (fun _ _ => le_rfl) total
-  have low : (Fintype.card (Fin n):ℝ) * (2/(n:ℝ)^40) < 1 := by
+  have low : (Fintype.card (Fin n):ℝ) * (2/(n:ℝ)^39) < 1 := by
     rw [Fintype.card_fin]
     field_simp
-    have e := pow_le_pow_right₀ budget.large.le (by decide : 1 ≤ (39:ℕ))
+    have e := pow_le_pow_right₀ budget.large.le (by decide : 1 ≤ (38:ℕ))
     rw [pow_one] at e
     linarith only [e,large]
@@ -44245,5 +44262,5 @@
 theorem nearly_spanning {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
     ∃ η α c₀ : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ 1 ∧ 0 < α ∧ α ≤ η ∧ 0 < c₀ ∧
-      ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop, NearPack n a α η (c*n/log n) := by
+      ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop, NearPack n a α η ((40/39)*(c*n/log n)) := by
   obtain ⟨K,γ,ε,s⟩ := Reserve.scale_exists ha
   let C := 2+4*K
@@ -44269,7 +44286,7 @@
     apply (mul_le_mul_of_nonneg_right count cp.le).trans
     exact le_of_eq (by unfold α; field_simp)
-  have budget : Budget n η C (c*n/log n) := by simpa using hb.2.2.2
+  have budget : Budget n η C ((40/39)*(c*n/log n)) := by simpa using hb.2.2.2
   have ready (i : I) (H : SimpleGraph (Fin n)) (ok : Four H p (ε*n)) :
-      ∃ μ, Near.Trial (Near.realizes (T i)) H (c*n/log n) C μ := by
+      ∃ μ, Near.Trial (Near.realizes (T i)) H ((40/39)*(c*n/log n)) C μ := by
     obtain ⟨size,big,ht,deg⟩ := trees i
     exact Near.sample ht (by simpa using size : Fintype.card (Fin (k i)) ≤ n)
@@ -44630,5 +44647,5 @@
   ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
   ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
-    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c*n/log n) →
+    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ (40/39)*(c*n/log n)) →
     J ⊆ Icc 3 (n/2) → J.card = n/8000000 →
     let S := Set.Icc 2 n
@@ -44715,10 +44732,10 @@
   have hlog : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
   have cap (x : ℝ) (hx : min c d ≤ x) (k : S) :
-      ((T k).maxDegree : ℝ) ≤ x*n/log n :=
-    (hT k k.prop).2.trans (div_le_div_of_nonneg_right
-      (mul_le_mul_of_nonneg_right hx (by positivity)) hlog)
+      ((T k).maxDegree : ℝ) ≤ Boost743.factor n k * (x*n/log n) :=
+    (hT k k.prop).2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
+      (mul_le_mul_of_nonneg_right hx (by positivity)) hlog) (Boost743.pos n k).le)
   obtain ⟨C, par, hpar, hsize⟩ := prune hn12 (floor_bound hν.2.le n) T J htree hJ hleaf
   obtain ⟨f,H,A,dis,free,fresh,deg,codeg,parent,one,two,row,incoming⟩ :=
-    hn T J (fun k hk => ⟨htree k hk, cap c (min_le_left ..) ⟨k,hk⟩⟩) hJ hcard C par hpar hsize
+    hn T J (fun k hk => ⟨htree k hk, (cap c (min_le_left ..) ⟨k,hk⟩).trans (mul_le_mul_of_nonneg_right (Boost743.le n k) (div_nonneg (by positivity) hlog))⟩) hJ hcard C par hpar hsize
   obtain ⟨b,M,t,hM,ht,tail,hb',paths,slack⟩ := hb
   obtain ⟨small,sq,s0,s1,s2⟩ := bounds n (by omega)
@@ -44752,5 +44769,11 @@
   · intro u k
     have hw := leaf_weight_le (T k) (C k) (par k) (f k) (htree _ k.prop) (hpar k) u
-    exact (Nat.cast_le.mpr hw).trans (cap d (min_le_right ..) k)
+    by_cases hj : k.val ∈ J
+    · have h := cap d (min_le_right ..) k
+      rw [Boost743.small (Finset.mem_Icc.mp (hJ hj)).2, one_mul] at h
+      exact (Nat.cast_le.mpr hw).trans h
+    · change (w u k : ℝ) ≤ _
+      rw [zero k hj, Nat.cast_zero]
+      exact div_nonneg (by positivity) hlog
   · intro u k hk
     have h : |((H.neighborFinset u ∩ A k).card:ℝ) - μ*p*n| ≤ ε^2*n :=
@@ -45140,5 +45163,5 @@
     let p := 2*leafRate*ν
     ∃ c η α : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
-      let D := c*n/log n
+      let D := (40/39)*(c*n/log n)
       CoreScales n p δ η α D ⌊α*n⌋₊ ⌊ν*n⌋₊ ∧
       OpenPack n (p/2) (α/2) η D ∧ NearPack n (p/2) α η D := by
@@ -45568,5 +45591,5 @@
   obtain ⟨s,first,near⟩ := hn
   intro T J trees group size S p m C par adj count
-  let X : Pruning n (c*n/log n) ⌊α*n⌋₊ ⌊ν*n⌋₊ :=
+  let X : Pruning n ((40/39)*(c*n/log n)) ⌊α*n⌋₊ ⌊ν*n⌋₊ :=
     ⟨T,J,C,par,trees,group,size,adj,count,s.short⟩
   obtain ⟨G,H,P,g,old,thin,record,removed⟩ := X.place s first near
@@ -45631,8 +45654,8 @@
     exact_mod_cast (show B.m+1 ≤ 2*n by omega)
   rw [Fintype.card_fin]
-  apply le_trans _ (show (n:ℝ)*(n*(2*n*(n*(n*(2/n^40))))) ≤ 1/n^20 from ?_)
+  apply le_trans _ (show (n:ℝ)*(n*(2*n*(n*(n*(2/n^39))))) ≤ 1/n^20 from ?_)
   · gcongr
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 15]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 14]
 
 theorem price_two (lt : i < B.m) (x y : Fin n) {q : ℝ} (q0 : 0 ≤ q) (qn : q ≤ n) :
@@ -46169,5 +46192,5 @@
 
 theorem sample (sub : S ⊆ range B.m) {X : Reading n} (b : B.Tame D K ε X) :
-    (B.run D K ε).Likely (2/(n:ℝ)^40) (B.Accurate D K ε S X) := by
+    (B.run D K ε).Likely (2/(n:ℝ)^39) (B.Accurate D K ε S X) := by
   let v := B.process D K ε
   let Y : Reading n := fun i z => if i ∈ S then X i z else 0
@@ -46239,5 +46262,5 @@
   have v : (n:ℝ)^0 ≤ (n:ℝ)^6 := pow_le_pow_right₀ a.budget.large.le (by decide)
   have u := mul_le_mul_of_nonneg_left
-    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 12) (pow_nonneg hn.le 6)
+    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 11) (pow_nonneg hn.le 6)
   linarith only [v,u]
 
@@ -46303,5 +46326,5 @@
 def Valid (n : ℕ) (c : ℝ) (T : Family) : Prop :=
   ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
-    ((T k).maxDegree : ℝ) ≤ c * n / Real.log n
+    ((T k).maxDegree : ℝ) ≤ Boost743.factor n k * (c * n / Real.log n)
 
 structure Strip (G : SimpleGraph (Fin k)) (r : ℕ) where
@@ -46371,5 +46394,5 @@
 
 theorem complete (path : Packing) :
-    type_of% @Erdos743.erdos_743.variants.almost_linear_degree := by
+    Boost743.Statement := by
   obtain ⟨a,ha,leaf⟩ := smaller_leaves
   obtain ⟨b,hb,bare⟩ := path
@@ -46379,6 +46402,6 @@
   have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
   have bound {c : ℝ} (le : min a b ≤ c) : Valid n c T :=
-    fun k hk => ⟨(trees k hk).1,(trees k hk).2.trans (div_le_div_of_nonneg_right
-      (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)) hlog)⟩
+    fun k hk => ⟨(trees k hk).1,(trees k hk).2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
+      (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)) hlog) (Boost743.pos n k).le)⟩
   rcases split hn T (fun k hk => (trees k hk).1) with ⟨B,sub,size,rich⟩ | r
   · exact good T B (bound (min_le_left ..)) sub size rich
@@ -46699,5 +46722,5 @@
   have hn := a.nn
   field_simp
-  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 19]
+  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 18]
 omit a in
 
@@ -47120,5 +47143,5 @@
     (b : Budget n ε C D) (r : ∀ i < l, R i ≤ D)
     (total : ∑ i ∈ range l, M i ≤ C * n) (k : ℕ) :
-    (K.run w m).Likely (2 / (n^40)^(k+1))
+    (K.run w m).Likely (2 / (n^39)^(k+1))
       (fun z => |K.err X l z| ≤ (k+1:ℝ)*(ε*n)) := by
   have hd := b.unit
@@ -47298,5 +47321,5 @@
     (B.run D K ε).Likely (1/(n:ℝ)^20) (B.Retained D K ε h) := by
   have t (i : ℕ) (le : i ≤ B.m) (R : Finset (Fin n)) (few : R.card ≤ h) :
-      (B.run D K ε).Likely (2/((n:ℝ)^40)^(h+1))
+      (B.run D K ε).Likely (2/((n:ℝ)^39)^(h+1))
         (fun w => |(B.process D K ε).err (damage R) i w| ≤ (h+1:ℝ)*(ε*n)) := by
     apply ((a.tame_damage v few).initial le).strong _ le a.budget (fun _ _ => le_rfl)
@@ -47319,5 +47342,5 @@
     (by positivity) (by positivity)).trans
   rw [← pow_mul]
-  have cmp : (n:ℝ)^(2*h+22) ≤ (n:ℝ)^(40*(h+1)) :=
+  have cmp : (n:ℝ)^(2*h+22) ≤ (n:ℝ)^(39*(h+1)) :=
     pow_le_pow_right₀ a.budget.large.le (by omega)
   apply le_trans _ (show 2*(n:ℝ)*(n^(2*h)*(2/n^(2*h+22))) ≤ 1/n^20 from ?_)
@@ -47556,5 +47579,5 @@
     ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop,
     ∀ B : Book n, B.m ≤ n →
-      (∀ i < B.m, (B.job i).Eligible (c*n/log n)) →
+      (∀ i < B.m, (B.job i).Eligible ((40/39)*(c*n/log n))) →
       (∀ i < B.m, α*n ≤ (n:ℝ)-(B.job i).steps) → d ≤ B.density B.m →
       B.Opening (n/10000) → ∀ F : Finset (Finset ℕ), F.card ≤ 3 →
@@ -48212,6 +48235,7 @@
   have hi : 1 ≤ η*n := by
     linarith only [high,mul_le_mul_of_nonneg_right ae (Nat.cast_nonneg n)]
-  have deg (k : Rows n) := (valid k k.prop).2
-  have big : 2 ≤ c*n/log n := by
+  have deg (k : Rows n) := (valid k k.prop).2.trans
+    (mul_le_mul_of_nonneg_right (Boost743.le n k) (div_nonneg (by positivity) (zero_le_one.trans lg.1)))
+  have big : 2 ≤ (40/39)*(c*n/log n) := by
     have v := lg.2
     rw [div_mul_eq_mul_div,div_right_comm] at v
@@ -49619,5 +49643,5 @@
 
 theorem of_routes (routes : RoutePaths) :
-    type_of% @Erdos743.erdos_743.variants.almost_linear_degree :=
+    Boost743.Statement :=
   complete (packing_of_routes routes)
 end TreePacking743.Paths
@@ -54224,5 +54248,5 @@
 
 theorem of_connect (go : Connect) :
-    type_of% @Erdos743.erdos_743.variants.almost_linear_degree :=
+    Boost743.Statement :=
   of_routes (route_of_connect go)
 end TreePacking743.Paths
@@ -56219,5 +56243,5 @@
 
 theorem of_assign (go : Assign) :
-    type_of% @Erdos743.erdos_743.variants.almost_linear_degree :=
+    Boost743.Statement :=
   of_connect go.connect
 end TreePacking743.Paths.Fill
@@ -58627,5 +58651,89 @@
 end TreePacking743.Paths.Fill
 
-theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.almost_linear_degree :=
+theorem Boost743.enlarged : Boost743.Statement :=
   TreePacking743.Paths.Fill.of_assign TreePacking743.Paths.Fill.assign
 end
+
+namespace Boost743
+open SimpleGraph Filter Erdos743
+open scoped Classical
+
+/-- A single arbitrary guest of a packing in a complete host can be prescribed in full. -/
+theorem pinOne {n : ℕ} {S : Set ℕ} {F : (k : ℕ) → SimpleGraph (Fin k)}
+    (h : IsPacking n S F) (j : S) (a : Fin j ↪ Fin n) :
+    ∃ f : (k : S) → Fin k → Fin n, f j = a ∧ (∀ k, Function.Injective (f k)) ∧
+      ∀ k l : S, (k : ℕ) < (l : ℕ) →
+        Disjoint ((F k).map (f k)).edgeSet ((F l).map (f l)).edgeSet := by
+  obtain ⟨f,inj,sep⟩ := h
+  obtain ⟨σ,agree⟩ := Equiv.Perm.exists_extending_pair (f j) a (inj j) a.injective
+  refine ⟨fun k => σ.toEmbedding ∘ f k, funext agree,
+    fun k => σ.injective.comp (inj k), fun k l lt => ?_⟩
+  rw [← SimpleGraph.map_map, ← SimpleGraph.map_map, edgeSet_map, edgeSet_map]
+  exact Set.disjoint_image_of_injective σ.toEmbedding.sym2Map.injective (sep k l lt)
+
+/-- A full prescribed embedding of the exceptional tree. All the other
+guests avoid every edge of this tree, including every reserved incidence. -/
+def Pinned (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
+  ∀ (j : Set.Icc 2 n) (a : Fin j.val ↪ Fin n),
+  ∃ f : (k : Set.Icc 2 n) → Fin k.val → Fin n, f j = a ∧
+    (∀ k, Function.Injective (f k)) ∧
+    ∀ k l : Set.Icc 2 n, k.val < l.val →
+      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet
+
+theorem plusOne (h : Statement) :
+    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
+      (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
+        (T k).maxDegree ≤ ⌊c*n/Real.log n⌋₊ + (if n/2 < k then 1 else 0)) →
+      IsPacking n (Set.Icc 2 n) T ∧ Pinned n T := by
+  obtain ⟨c, hc, pack⟩ := h
+  refine ⟨c,hc,?_⟩
+  filter_upwards [pack, TreePacking743.eventual_degree (show 0 < c/39 by positivity)] with n hn lg
+  intro T trees
+  have high : 39 ≤ c*n/Real.log n := by
+    have v := lg.2
+    rw [div_mul_eq_mul_div,div_right_comm] at v
+    linarith only [v]
+  have b := Nat.floor_le (show 0 ≤ c*n/Real.log n by linarith only [high])
+  have result : IsPacking n (Set.Icc 2 n) T := by
+    apply hn
+    intro k hk
+    refine ⟨(trees k hk).1, ?_⟩
+    have m := (trees k hk).2
+    by_cases smallk : k ≤ n/2
+    · rw [if_neg (not_lt.mpr smallk), Nat.add_zero] at m
+      rw [small smallk, one_mul]
+      exact (Nat.cast_le.mpr m).trans b
+    · rw [if_pos (not_le.mp smallk)] at m
+      have v := Nat.cast_le (α := ℝ) |>.mpr m
+      rw [Nat.cast_add,Nat.cast_one] at v
+      rw [factor, if_neg smallk]
+      linarith only [v,b,high]
+  exact ⟨result,pinOne result⟩
+
+theorem topException (h : Statement) :
+    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
+      ∀ x : Fin n, (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
+        ∀ v : Fin k, (T k).degree v ≤ ⌊c*n/Real.log n⌋₊ +
+          (if k = n ∧ v.val = x.val then 1 else 0)) →
+      IsPacking n (Set.Icc 2 n) T ∧ Pinned n T := by
+  obtain ⟨c,hc,p⟩ := plusOne h
+  refine ⟨c,hc,?_⟩
+  filter_upwards [p] with n hn
+  intro T x ht
+  apply hn T
+  intro k hk
+  refine ⟨(ht k hk).1, (T k).maxDegree_le_of_forall_degree_le _ ?_⟩
+  intro v
+  apply ((ht k hk).2 v).trans
+  split_ifs <;> omega
+
+end Boost743
+
+open Filter SimpleGraph
+open scoped Classical
+theorem GCL743P03 : 
+    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
+      ∀ x : Fin n, (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
+        ∀ v : Fin k, (T k).degree v ≤ ⌊c*n/Real.log n⌋₊ +
+          (if k = n ∧ v.val = x.val then 1 else 0)) →
+      Erdos743.IsPacking n (Set.Icc 2 n) T ∧ Boost743.Pinned n T := Boost743.topException Boost743.enlarged
END-DIFF
-/
