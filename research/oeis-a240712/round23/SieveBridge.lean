import ModFive
namespace A240712.Round23
open Round19 Round21 Round22
-- One entry per retained (window, i, j); each inner list contains its bad divisors.
def good (xs : List (List Nat)) := (xs.filter List.isEmpty).length
def charge (cut : Nat) (ds : List Nat) :=
  if ds.any (fun q => decide (q≤cut)) then 1 else ds.length
/-- With increasing divisor lists, the head is the first offending prime. -/
def firstBad (xs : List (List Nat)) := xs.filterMap List.head?
theorem first_partition (xs : List (List Nat)) :
    good xs + (firstBad xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    cases h <;> simp [good,firstBad,List.filterMap,List.head?] at ih ⊢ <;> omega
def debit (cut : Nat) (xs : List (List Nat)) := (xs.map (charge cut)).sum
theorem accounting (cut : Nat) (xs : List (List Nat)) :
    xs.length ≤ good xs + debit cut xs := by
  induction xs with
  | nil => simp [good,debit]
  | cons h t ih =>
    cases h with
    | nil => simpa [good,debit,charge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.succ_le_succ ih
    | cons q qs =>
      have hc : 1 ≤ charge cut (q::qs) := by unfold charge; split <;> simp
      simp [good,debit] at ih ⊢
      omega
theorem charge_le_raw (cut : Nat) (ds : List Nat) : charge cut ds ≤ ds.length := by
  cases ds with
  | nil => simp [charge]
  | cons h t => unfold charge; split <;> simp
-- The score counts cell occurrences with repetitions across adjacent windows.
inductive Chain (P : Nat → Prop) (T : Nat) (r : Fin 5) : Nat → Nat → Nat → Nat → Prop where
  | nil (s : Fin 320) : Chain P T r s s 0 0
  | step {s L W} (x : Fin 5) (u v : Fin 16) (cl : clear r x u v=true)
      (sound : 32≤tag u v → Goal P T)
      (prev : Chain P T r s (src x u v) L W) :
      Chain P T r s (dst x u v) (L+1) (W+tag u v%32)
theorem window_sound {P : Nat → Prop} {x y T : Nat} (u v : Fin 16)
    (eqT : x+y+18=T) (sep : x+18≤y)
    (l : ∀ i, hit u i=true → P (x+6*i)) (r : ∀ j, hit (rev v) j=true → P (y+6*j)) :
    32≤tag u v → Goal P T := by
  subst T
  exact win_goal u v sep l r
theorem failure_walk {P T r s t L W} (ch : Chain P T r s t L W) (h : ¬Goal P T) :
    Walk5 r s t L W := by
  induction ch with
  | nil j => exact Walk5.empty j
  | step x u v cl sound _ ih =>
    have small : tag u v<32 := by
      by_cases high : 32≤tag u v
      · exact (h (sound high)).elim
      · omega
    rw [Nat.mod_eq_of_lt small]
    exact Walk5.step x u v cl small ih
theorem sieve_goal {P T r s L W} (t : Fin 320) (ch : Chain P T r s t L W)
    (xs : List (List Nat)) (cut : Nat) (counted : good xs ≤ W)
    (margin : num r*L+cap r < den r*(xs.length-debit cut xs)) : Goal P T := by
  have h := accounting cut xs
  have hl : xs.length-debit cut xs ≤ W := by omega
  have hm := Nat.mul_le_mul_left (den r) hl
  by_cases g : Goal P T
  · exact g
  · have f := finite5 t (failure_walk ch g)
    omega
#print axioms first_partition
#print axioms accounting
#print axioms charge_le_raw
#print axioms window_sound
#print axioms failure_walk
#print axioms sieve_goal
/-- An earlier equal-ranked start is feasible after a period shift above the exceptional primes. -/
theorem selector_bound {x : Nat} (rank : Nat → Nat)
    (earliest : ∀ y, 6 ≤ y → y < x → rank y ≠ rank x)
    (periodic : 510527 < x → rank (x-510510) = rank x) : x ≤ 510527 := by
  by_cases h : 510527 < x
  · exact (earliest (x-510510) (by omega) (by omega) (periodic h)).elim
  · omega
/-- H is the fixed even reference total. Taking K a positive multiple of H!
gives this hypothesis for all offsets simultaneously. -/
theorem composite_complements {H K d : Nat} (hd : d+2≤H) (hk : 0<K)
    (multiple : H-d ∣ K) :
    ∃ f, 1<f ∧ f<H+2*K-d ∧ f ∣ H+2*K-d := by
  refine ⟨H-d, by omega, by omega, ?_⟩
  rw [show H+2*K-d=(H-d)+(K+K) by omega]
  exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_add multiple multiple)
#print axioms selector_bound
#print axioms composite_complements
end A240712.Round23
