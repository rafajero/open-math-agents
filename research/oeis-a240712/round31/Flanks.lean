import Transfer

namespace A240712.Round31
open Round25 Round28 Round29 Round30

/-- m is the lower flank midpoint; m+12 is the upper flank midpoint. -/
theorem overlap_base {P : Nat → Prop} {a m L : Nat} (left : Lower P 6 a)
    (lo : P m) (hi : P (m+12)) (midline : a+m=L+12) : Base P (L+12) :=
  ⟨a,m,left,⟨lo,hi⟩,midline⟩

theorem overlap_repairs {P : Nat → Prop} {a m L : Nat} (left : Lower P 6 a)
    (lo : P m) (hi : P (m+12)) (midline : a+m=L+12) :
    Mixed P (L+18) ∧ Mixed P (L+24) :=
  (adjacent_iff L).mpr (.inl (.inr (.inl (overlap_base left lo hi midline))))

theorem overlap_pure {P : Nat → Prop} {a m n : Nat} (h0 : ¬P 0)
    (hr : Residual P n) (hs : Residual P (n+3)) (left : Lower P 6 a)
    (lo : P m) (hi : P (m+12)) (t : a+m+6=2*n) :
    Pure P 6 12 a ∧ Pure P 6 12 (a+6) ∧ Pure P 12 6 m ∧ Pure P 12 6 (m+12) :=
  (common_purity h0 hr hs left (show Lower P 12 m from ⟨lo,hi⟩)).1 t

theorem disjoint_if_no_center {P : Nat → Prop} {a m L : Nat}
    (absent : ¬Base P (L+12)) (left : Lower P 6 a) (midline : a+m=L+12) :
    ¬(P m ∧ P (m+12)) := fun ⟨lo,hi⟩ => absent (overlap_base left lo hi midline)

/-- With no double-prime center, an anchor can cost at most one unavailable midpoint.
The gate tests only destination eligibility and whether the row was already credited. -/
theorem central_budget (xs : List Nat) (p q g h : Nat → Bool)
    (sep : ∀ a ∈ xs, ¬(p a=true ∧ q a=true)) :
    xs.countP p + xs.countP q ≤ xs.countP (fun a => p a && g a) +
      xs.countP (fun a => q a && h a) + xs.countP (fun a => !g a || !h a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have sub := ih (fun b m => sep b (List.mem_cons_of_mem _ m))
    have one := sep a (by simp)
    cases e : p a <;> cases f : q a <;> cases k : g a <;> cases t : h a <;>
      simp_all <;> omega

theorem joint_surplus {u v b c l r m loss : Nat}
    (budget : m ≤ l+r+loss) (gain : (u-b)+(v-c)+loss < m) :
    u < b+l ∨ v < c+r := by omega

noncomputable def middle (S a : Nat) : Bool := @decide (PrimeD (S-a+6)) (Classical.propDecidable _)

private theorem count_union (xs : List Nat) (f g : Nat → Bool) :
    xs.countP (fun a => f a || g a) =
    xs.countP f + xs.countP (fun a => !f a && g a) := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : f a <;> cases k : g a <;> simp_all <;> omega

/-- A false midpoint credit directly supplies a homogeneous witness at the specified target.
No hypothesis on either residual index is needed for this disjunction. -/
theorem flank_dichotomy {y S T : Nat} (phase : S+6=T ∨ S+12=T)
    (xs : List Nat) (sub : ∀ a ∈ xs, a ∈ pool y S) (known : Nat → Bool)
    (sound : ∀ a ∈ xs, known a=true → Hit S a=true)
    (gain : xs.countP (fun a => (flags S a).1) + xs.countP (fun a => (flags S a).2) <
      xs.length + xs.countP known + xs.countP (fun a => !known a && middle S a)) :
    Base PrimeD S ∨ PairSum (Endpoint PrimeD 6) T := by
  classical
  by_cases hom : PairSum (Endpoint PrimeD 6) T
  · exact .inr hom
  apply Or.inl
  apply catalogue_base xs sub (fun a => known a || middle S a)
  · intro a ma on
    cases wk : known a
    case true => exact sound a ma wk
    case false =>
      have mp : PrimeD (S-a+6) := by simpa [wk,middle] using on
      have mem := sub a ma
      simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq] at mem
      obtain ⟨bound,la,right,_,_⟩ := mem
      have hp : Endpoint PrimeD 6 a := ⟨la.1,.inl la.2⟩
      have hq : Endpoint PrimeD 6 (a+6) := ⟨la.2,.inr (by simpa using la.1)⟩
      have ban (ep : Endpoint PrimeD 6 (S-a+6)) : False := by
        rcases phase with e|e
        · exact hom ⟨a,S-a+6,hp,ep,by omega⟩
        · exact hom ⟨a+6,S-a+6,hq,ep,by omega⟩
      apply composite_hit right
      exact ⟨fun h => ban ⟨mp,.inr (by simpa using h)⟩,fun h => ban ⟨mp,.inl h⟩⟩
  · rw [count_union]; omega

def QualifiedSum (P : Nat → Prop) (T : Nat) := PairSum (fun x => Endpoint P 6 x ∨ Endpoint P 12 x) T

theorem one_target {P : Nat → Prop} {S T : Nat} (h0 : ¬P 0)
    (phase : S+6=T ∨ S+12=T) (cert : Base P S ∨ PairSum (Endpoint P 6) T) :
    QualifiedSum P T := by
  rcases cert with ⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩
  · have m : Mixed P T := ⟨a,b,ha,hb,by omega⟩
    obtain ⟨x,z,hx,hz,t⟩ := (mixed_iff P h0 T).mpr m
    exact ⟨x,z,.inl hx,.inr hz,t⟩
  · exact ⟨a,b,.inl ha,.inl hb,e⟩

theorem two_targets {P : Nat → Prop} (h0 : ¬P 0) (L : Nat)
    (lo : Base P (L+6) ∨ PairSum (Endpoint P 6) (L+18))
    (hi : Base P (L+18) ∨ PairSum (Endpoint P 6) (L+24)) :
    QualifiedSum P (L+18) ∧ QualifiedSum P (L+24) :=
  ⟨one_target h0 (by omega) lo,one_target h0 (by omega) hi⟩

private theorem guarded_five {x y : Nat} (h : Rough y x) (hx : 2≤x) (hy : 5≤y)
    (z : x%5=0) : x=5 := by
  have dv := Nat.dvd_of_mod_eq_zero z
  have ub := Nat.le_of_dvd (show 0<x by omega) dv
  by_cases e : x=5
  · exact e
  have := h 5 (by decide) (by omega) dv
  omega

/-- Common starts for all three screened pools force the exceptional bottom value 5. -/
theorem three_pool_five {b y : Nat} (hb : 2≤b) (hy : 5≤y)
    (a : Rough y b) (c : Rough y (b+6)) (d : Rough y (b+12))
    (e : Rough y (b+18)) (f : Rough y (b+24)) : b=5 := by
  have z₀ := guarded_five a hb hy
  have z₁ := guarded_five c (by omega) hy
  have z₂ := guarded_five d (by omega) hy
  have z₃ := guarded_five e (by omega) hy
  have z₄ := guarded_five f (by omega) hy
  omega

/-- On a row eligible at both flanks, just one midpoint direction can work beyond 5. -/
theorem flank_direction {b y : Nat} (hb : 5<b) (hy : 5≤y)
    (a : Rough y b) (d : Rough y (b+12)) (f : Rough y (b+24)) :
    (b%5=2 ∧ ¬PrimeD (b+18)) ∨ (b%5=4 ∧ ¬PrimeD (b+6)) := by
  have h₀ := guarded_five a (by omega) hy
  have h₂ := guarded_five d (by omega) hy
  have h₄ := guarded_five f (by omega) hy
  have mod : b%5=2 ∨ b%5=4 := by omega
  rcases mod with m|m
  · exact .inl ⟨m,fun hp => hp.2 5 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))⟩
  · exact .inr ⟨m,fun hp => hp.2 5 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))⟩

theorem midpoint_overlap_five {b y : Nat} (hb : 2≤b) (hy : 5≤y)
    (a : Rough y b) (d : Rough y (b+12)) (f : Rough y (b+24))
    (m : PrimeD (b+6)) (q : PrimeD (b+18)) : b=5 := by
  have rough {v} (h : PrimeD v) : Rough y v := fun k hk lt dv => (h.2 k hk lt dv).elim
  exact three_pool_five hb hy a (rough m) d (rough q) f

/-- Each lost, rough midpoint has just one large trial label, read on the left start. -/
theorem oriented_loss {S a y : Nat} (le : a≤S) (bound : 2≤S-a+6)
    (cut : S-a+6<(y+1)^3) (rough : Rough y (S-a+6)) :
    ¬PrimeD (S-a+6) ↔ ∃ r, y<r ∧ PrimeD r ∧ r*r≤S-a+6 ∧
       a%r=(S+6)%r ∧ ∀ s, Trial (S-a+6) s → s=r := by
  have sub : S+6-a=S-a+6 := by omega
  have le' : a≤S+6 := by omega
  constructor
  · intro composite
    have ex : ∃ r, Trial (S-a+6) r := Classical.byContradiction fun no => composite ((trial_prime bound).mpr no)
    obtain ⟨r,tr⟩ := ex
    have lt : r<r*r := by simpa using Nat.mul_lt_mul_of_pos_left tr.1 (show 0<r by have := tr.1;omega)
    exact ⟨r,rough r tr.1 (Nat.lt_of_lt_of_le lt tr.2.1) tr.2.2,trial_is_prime cut rough tr,
      tr.2.1,(shifted_residue le').mp (sub.symm ▸ tr.2.2),
      fun z hz => unique_trial cut rough hz tr⟩
  · rintro ⟨r,_,rp,sq,res,_⟩ hp
    exact (trial_prime bound).mp hp ⟨r,rp.1,sq,sub ▸ (shifted_residue le').mpr res⟩

private def trial237 (x : Nat) := (List.range 237).all fun r => decide (r≤1 ∨ x<r*r ∨ x%r≠0)

private theorem checked {x : Nat} (low : 2≤x) (high : x≤56000) (ok : trial237 x=true) : PrimeD x := by
  apply (trial_prime low).mpr
  rintro ⟨r,hr,sq,dv⟩
  have lt : r<237 := by
    by_cases l : r<237
    · exact l
    have ge : 237≤r := by omega
    have hh := Nat.mul_le_mul ge ge
    omega
  have t := List.all_eq_true.mp ok r (List.mem_range.mpr lt)
  simp only [decide_eq_true_eq] at t
  have := Nat.mod_eq_zero_of_dvd dv
  omega

set_option maxRecDepth 4096 in
theorem control_27877 : PairSum (Endpoint PrimeD 6) 55754 ∧ PairSum (Endpoint PrimeD 6) 55760 := by
  constructor
  · exact ⟨37,55717,⟨checked (by decide) (by decide) (by decide),
      .inr (checked (by decide) (by decide) (by decide))⟩,
      ⟨checked (by decide) (by decide) (by decide),.inr (checked (by decide) (by decide) (by decide))⟩,rfl⟩
  · exact ⟨157,55603,⟨checked (by decide) (by decide) (by decide),
      .inl (checked (by decide) (by decide) (by decide))⟩,
      ⟨checked (by decide) (by decide) (by decide),.inl (checked (by decide) (by decide) (by decide))⟩,rfl⟩

#print axioms control_27877
#print axioms oriented_loss
#print axioms three_pool_five
#print axioms flank_direction
#print axioms midpoint_overlap_five
#print axioms central_budget
#print axioms joint_surplus
#print axioms flank_dichotomy
#print axioms one_target
#print axioms two_targets

#print axioms overlap_base
#print axioms overlap_repairs
#print axioms overlap_pure
#print axioms disjoint_if_no_center
end A240712.Round31
