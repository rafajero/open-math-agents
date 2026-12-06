import PairSieve

namespace A240712.Round30
open Round25 Round28 Round29

/-- A label contains the two right partner trial divisors, in partner order. -/
def Credit (S a r s : Nat) := Trial (S-a) r ∧ Trial (S-a+12) s

theorem translated_credit (S a h r s : Nat) :
    Credit (S+h) (a+h) r s ↔ Credit S a r s := by
  simp only [Credit,show S+h-(a+h)=S-a by omega]

theorem translated_pool {y S a h} (ha : a ∈ pool y S)
    (dest : Lower PrimeD 6 (a+h)) : a+h ∈ pool y (S+h) := by
  classical
  simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq] at ha ⊢
  obtain ⟨bound,_,right,b,c⟩ := ha
  rw [show S+h-(a+h)=S-a by omega]
  exact ⟨by omega,dest,right,b,c⟩

theorem transfer_injective {S a S' a' : Nat} (l : a≤S) (r : a'≤S')
    (dest : Nat) (le : S≤dest) (le' : S'≤dest) :
    a+(dest-S)=a'+(dest-S') ↔ S-a=S'-a' := by omega

theorem forced_midpoint {P : Nat → Prop} (h0 : ¬P 0) {n x b}
    (hr : Residual P n) (left : Endpoint P 6 x) (mid : P (b+6)) (sum : x+(b+6)=2*n) :
    ¬P b ∧ ¬P (b+12) := by
  have ban (r : Endpoint P 6 (b+6)) : False :=
    ((exact_cover P h0 6 _).mp ⟨x,b+6,left,r,sum⟩).elim hr.2.1 hr.2.2.2.1
  exact ⟨fun hb => ban ⟨mid,.inr (by simpa using hb)⟩,
         fun hb => ban ⟨mid,.inl hb⟩⟩

/-- The three shared base sums work automatically. The outer sums use one extra left prime. -/
theorem five_midpoints {P : Nat → Prop} (h0 : ¬P 0) {n a b}
    (hr : Residual P n) (hs : Residual P (n+3)) (left : Lower P 6 a) (mid : P (b+6))
    (line : (a+b+18=2*n ∧ P (a+12)) ∨ a+b+12=2*n ∨ a+b+6=2*n ∨ a+b=2*n ∨
            (a+b=2*n+6 ∧ 6≤a ∧ P (a-6))) : ¬P b ∧ ¬P (b+12) := by
  have l : Endpoint P 6 a := ⟨left.1,.inl left.2⟩
  have u : Endpoint P 6 (a+6) := ⟨left.2,.inr (by simpa using left.1)⟩
  rcases line with ⟨e,q⟩|e|e|e|⟨e,ge,q⟩
  · have v : Endpoint P 6 (a+12) := ⟨q,.inr (by simpa using left.2)⟩
    exact forced_midpoint h0 hr v mid (by omega)
  · exact forced_midpoint h0 hr u mid (by omega)
  · exact forced_midpoint h0 hr l mid (by omega)
  · exact forced_midpoint h0 hs l mid (by omega)
  · have v : Endpoint P 6 (a-6) := ⟨q,.inl ((show a=a-6+6 by omega) ▸ left.1)⟩
    exact forced_midpoint h0 hs v mid (by omega)

noncomputable def Hit (S a : Nat) := (flags S a).1 && (flags S a).2

theorem factor_hit {S a r s} (c : Credit S a r s) : Hit S a=true := by
  classical
  simp [Hit,flags,show ∃ r, Trial (S-a) r from ⟨r,c.1⟩,
        show ∃ s, Trial (S-a+12) s from ⟨s,c.2⟩]

theorem composite_hit {S a} (le : 2≤S-a) (bad : ¬PrimeD (S-a) ∧ ¬PrimeD (S-a+12)) :
    Hit S a=true := by
  classical
  have one : ∃ r, Trial (S-a) r := Classical.byContradiction fun t => bad.1 ((trial_prime le).mpr t)
  have two : ∃ s, Trial (S-a+12) s := Classical.byContradiction fun t =>
    bad.2 ((trial_prime (by omega)).mpr t)
  simp [Hit,flags,one,two]

private theorem count_le (xs : List Nat) (f g : Nat → Bool)
    (sound : ∀ a ∈ xs, f a=true → g a=true) : xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun b mem => sound b (List.mem_cons_of_mem _ mem))
    have h := sound a (by simp)
    cases e : f a <;> cases k : g a <;> simp_all <;> omega

/-- Union of certified destinations, counted at most once per row even with multiple sources. -/
theorem union_lower (xs : List Nat) (S : Nat) (transferred midpoint : Nat → Bool)
    (ht : ∀ a ∈ xs, transferred a=true → Hit S a=true)
    (hm : ∀ a ∈ xs, midpoint a=true → Hit S a=true) :
    xs.countP (fun a => transferred a || midpoint a) ≤ xs.countP (Hit S) := by
  apply count_le
  intro a mem flag
  cases t : transferred a
  · exact hm a mem (by simpa [t] using flag)
  · exact ht a mem t

/-- A restricted, possibly n-dependent list suffices; N,U,V all refer to that same list. -/
theorem catalogue_base {y S : Nat} (xs : List Nat) (sub : ∀ a ∈ xs, a ∈ pool y S)
    (mark : Nat → Bool) (valid : ∀ a ∈ xs, mark a=true → Hit S a=true)
    (gain : xs.countP (fun a => (flags S a).1) + xs.countP (fun a => (flags S a).2) <
            xs.length + xs.countP mark) : Base PrimeD S := by
  classical
  have bound := count_le xs mark (Hit S) valid
  have eq := inventory (xs.map (flags S))
  simp only [List.countP_map,List.length_map,Function.comp_def] at eq
  unfold Hit at bound
  have pos : 0 < xs.countP (fun a => (!(flags S a).1 && !(flags S a).2)) := by omega
  obtain ⟨a,ma,good⟩ := List.countP_pos_iff.mp pos
  have mem := sub a ma
  simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq] at mem
  obtain ⟨size,left,lo,_,_⟩ := mem
  simp [flags] at good
  exact ⟨a,S-a,left,⟨(trial_prime lo).mpr (by simpa using good.1),
    (trial_prime (by omega : 2≤S-a+12)).mpr (by simpa using good.2)⟩,by omega⟩

def MidOK (n S a : Nat) : Prop :=
  PrimeD (S-a+6) ∧ ((S+18=2*n ∧ PrimeD (a+12)) ∨ S+12=2*n ∨ S+6=2*n ∨ S=2*n ∨
                     (S=2*n+6 ∧ 6≤a ∧ PrimeD (a-6)))

theorem midpoint_certificate {n S a y} (hr : Residual PrimeD n) (hs : Residual PrimeD (n+3))
    (row : a ∈ pool y S) (ok : MidOK n S a) : Hit S a=true := by
  classical
  simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq] at row
  obtain ⟨le,left,right,_,_⟩ := row
  obtain ⟨mid,align⟩ := ok
  have h0 : ¬PrimeD 0 := fun h => by have := h.1;omega
  apply composite_hit right
  apply five_midpoints h0 hr hs left mid
  rwa [show a+(S-a)=S by omega]

theorem residual_base_surplus {n y S : Nat} (hr : Residual PrimeD n) (hs : Residual PrimeD (n+3))
    (xs : List Nat) (sub : ∀ a ∈ xs, a ∈ pool y S) (known : Nat → Bool)
    (valid : ∀ a ∈ xs, known a=true → Hit S a=true)
    (gain : xs.countP (fun a => (flags S a).1) + xs.countP (fun a => (flags S a).2) <
      xs.length + xs.countP (fun a => known a || @decide (MidOK n S a) (Classical.propDecidable _))) :
    Base PrimeD S := by
  classical
  apply catalogue_base xs sub (fun a => known a || decide (MidOK n S a)) _ gain
  intro a mem ok
  cases h : known a
  · exact midpoint_certificate hr hs (sub a mem) (by simpa [h] using ok)
  · exact valid a mem h

private theorem prime_five : PrimeD 5 := by
  refine ⟨by decide,?_⟩
  intro d lo hi
  have h : d=2 ∨ d=3 ∨ d=4 := by omega
  rcases h with e|e|e <;> subst d <;> decide

private theorem prime_mod_five {x : Nat} (hp : PrimeD x) (ne : x≠5) : x%5≠0 := by
  intro eq
  have dv := Nat.dvd_of_mod_eq_zero eq
  have pos := hp.1
  have le := Nat.le_of_dvd (show 0<x by omega) dv
  exact hp.2 5 (by decide) (by omega) dv

private theorem rough_composite_mod_five {x y : Nat} (lev : 5≤y) (hx : 2≤x)
    (h : Rough y x) (bad : ¬PrimeD x) : x%5≠0 := by
  intro eq
  have dv := Nat.dvd_of_mod_eq_zero eq
  have le := Nat.le_of_dvd (show 0<x by omega) dv
  have ne : x≠5 := fun e => bad (e ▸ prime_five)
  have := h 5 (by decide) (by omega) dv
  omega

/-- On the obstructed alignment all certified prime midpoints must use the small start 5. -/
theorem midpoint_mod_five {n S a y} (hr : Residual PrimeD n) (hs : Residual PrimeD (n+3))
    (row : a ∈ pool y S) (lev : 5≤y) (phase : S%5=1) (mid : MidOK n S a) : a=5 := by
  classical
  have hit := midpoint_certificate hr hs row mid
  simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq] at row
  obtain ⟨bound,left,right,rb,rc⟩ := row
  obtain ⟨mp,_⟩ := mid
  simp [Hit,flags] at hit
  have nb : ¬PrimeD (S-a) := fun hp => (trial_prime right).mp hp hit.1
  have nc : ¬PrimeD (S-a+12) := fun hp => (trial_prime hp.1).mp hp hit.2
  have b := rough_composite_mod_five lev right rb nb
  have c := rough_composite_mod_five lev (by omega) rc nc
  have m := prime_mod_five mp (by omega)
  have u := prime_mod_five left.2 (by omega)
  apply Classical.byContradiction
  intro ne
  have l := prime_mod_five left.1 ne
  omega

theorem upper_no_midpoint {n a y} (hr : Residual PrimeD n) (hs : Residual PrimeD (n+3))
    (row : a ∈ pool y (2*n+6)) (lev : 5≤y) (phase : n%5=0) :
    ¬MidOK n (2*n+6) a := by
  intro mid
  have small := midpoint_mod_five hr hs row lev (by omega) mid
  obtain ⟨_,gate⟩ := mid
  omega

#print axioms midpoint_mod_five
#print axioms upper_no_midpoint
#print axioms midpoint_certificate
#print axioms residual_base_surplus
#print axioms translated_credit
#print axioms translated_pool
#print axioms transfer_injective
#print axioms forced_midpoint
#print axioms five_midpoints
#print axioms factor_hit
#print axioms composite_hit
#print axioms union_lower
#print axioms catalogue_base
end A240712.Round30
