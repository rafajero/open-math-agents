import Forest
import Adjacent

namespace A240712.Round29
open Round28

theorem two_forests {P : Nat → Prop} (L : Nat) (p q : Nat → Nat) (lo hi : List (List Nat))
    (sl : [] ∈ lo → Base P L) (sh : [] ∈ hi → Base P (L+24))
    (hl : Round26.debit p lo < lo.length) (hh : Round26.debit q hi < hi.length) :
    Mixed P (L+18) ∧ Mixed P (L+24) :=
  (adjacent_iff _).mpr (.inr ⟨sl (Round26.forest_survivor p lo hl),
    sh (Round26.forest_survivor q hi hh)⟩)

-- Elementary divisor definition, independent of a Mathlib installation.
def PrimeD (x : Nat) := 2≤x ∧ ∀ d, 1<d → d<x → ¬d∣x
def Rough (y x : Nat) := ∀ d, 1<d → d<x → d∣x → y<d
def Trial (x r : Nat) := 1<r ∧ r*r≤x ∧ r∣x
private theorem square_gt {r : Nat} (h : 1<r) : r<r*r := by
  simpa using Nat.mul_lt_mul_of_pos_left h (show 0<r by omega)

theorem trial_prime {x : Nat} (h : 2≤x) : PrimeD x ↔ ¬ ∃ r, Trial x r := by
  constructor
  · rintro hp ⟨r,hr,sq,dv⟩
    exact hp.2 r hr (Nat.lt_of_lt_of_le (square_gt hr) sq) dv
  · intro no
    refine ⟨h,?_⟩
    rintro d hd small ⟨k,eq⟩
    have hk : 1<k := by
      apply Classical.byContradiction
      intro bad
      have kk : k=0 ∨ k=1 := by omega
      rcases kk with z|z <;> simp [z] at eq <;> omega
    by_cases ord : d≤k
    · exact no ⟨d,hd,eq ▸ Nat.mul_le_mul (Nat.le_refl d) ord,eq ▸ Nat.dvd_mul_right d k⟩
    · exact no ⟨k,hk,eq ▸ Nat.mul_le_mul (show k≤d by omega) (Nat.le_refl k),eq ▸ Nat.dvd_mul_left k d⟩

private theorem triple_bound {y x u v w : Nat} (h : Rough y x)
    (eq : x=u*v*w) (hu : 1<u) (hv : 1<v) (hw : 1<w) : (y+1)^3 ≤ x := by
  have uv : 1<u*v := by
    have := Nat.mul_le_mul (show 2≤u by omega) (show 2≤v by omega)
    omega
  have uvx : u*v<x := by
    rw [eq]; simpa using Nat.mul_lt_mul_of_pos_left hw (show 0<u*v by omega)
  have ux : u<u*v := by simpa using Nat.mul_lt_mul_of_pos_left hv (show 0<u by omega)
  have vx : v<u*v := by simpa using Nat.mul_lt_mul_of_pos_right hu (show 0<v by omega)
  have wx : w<x := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right uv (show 0<w by omega)
  have hd : u*v∣x := ⟨w,eq⟩
  have a := h u hu (by omega) (Nat.dvd_trans (Nat.dvd_mul_right u v) hd)
  have b := h v hv (by omega) (Nat.dvd_trans (Nat.dvd_mul_left v u) hd)
  have c := h w hw wx (eq ▸ Nat.dvd_mul_left w (u*v))
  simpa [Nat.pow_succ,eq] using Nat.mul_le_mul (Nat.mul_le_mul a b) c

private theorem ordered_impossible {x y r s : Nat} (cut : x<(y+1)^3)
    (h : Rough y x) (hr : Trial x r) (hs : Trial x s) (lt : r<s) : False := by
  have small := square_gt hs.1
  have sr := hs.1
  have rr := hr.1
  have sq := hs.2.1
  obtain ⟨k,hk⟩ := hs.2.2
  have sk : s≤k := by
    apply Classical.byContradiction
    intro bad
    have t := Nat.mul_lt_mul_of_pos_left (show k<s by omega) (show 0<s by omega)
    omega
  have cop : Nat.gcd r s=1 := by
    have pos := Nat.gcd_pos_of_pos_left s (show 0<r by omega)
    have ub := Nat.gcd_le_left s (show 0<r by omega)
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right r s
    have big : 1<v := by
      apply Classical.byContradiction
      intro bad'
      have vv : v=0 ∨ v=1 := by omega
      rcases vv with z|z <;> simp [z] at hv <;> omega
    have t := triple_bound h (u:=Nat.gcd r s) (v:=v) (w:=k) (by rw [←hv,hk]) (by omega) big (by omega)
    omega
  have pr := Nat.gcd_mul_lcm r s
  rw [cop,Nat.one_mul] at pr
  obtain ⟨w,hw⟩ := (pr ▸ Nat.lcm_dvd hr.2.2 hs.2.2 : r*s∣x)
  have rs : r*s<x := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (by have := hs.1;omega)) hs.2.1
  have big : 1<w := by
    apply Classical.byContradiction
    intro bad
    have ww : w=0 ∨ w=1 := by omega
    rcases ww with z|z <;> simp [z] at hw <;> omega
  have t := triple_bound h hw hr.1 hs.1 big
  omega

theorem unique_trial {x y r s : Nat} (cut : x<(y+1)^3) (h : Rough y x)
    (hr : Trial x r) (hs : Trial x s) : r=s := by
  by_cases lt : r<s
  · exact (ordered_impossible cut h hr hs lt).elim
  by_cases gt : s<r
  · exact (ordered_impossible cut h hs hr gt).elim
  omega

theorem trial_is_prime {x y r : Nat} (cut : x<(y+1)^3) (h : Rough y x)
    (hr : Trial x r) : PrimeD r := by
  apply (trial_prime hr.1).mpr
  rintro ⟨k,hk⟩
  have small : k<r := Nat.lt_of_lt_of_le (square_gt hk.1) hk.2.1
  have rx : r<x := Nat.lt_of_lt_of_le (square_gt hr.1) hr.2.1
  have xt : Trial x k := ⟨hk.1,Nat.le_trans hk.2.1 (by omega),Nat.dvd_trans hk.2.2 hr.2.2⟩
  have e := unique_trial cut h xt hr
  omega

theorem shifted_residue {S a r : Nat} (le : a≤S) : r∣S-a ↔ a%r=S%r := by
  constructor
  · intro dv
    have eq : S=a+(S-a) := by omega
    calc
      a%r = (a+(S-a))%r := by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv]
      _ = S%r := by rw [←eq]
  · intro eq
    have x := Nat.mod_add_div S r
    have z := Nat.mod_add_div a r
    have dv := Nat.dvd_sub (Nat.dvd_mul_right r (S/r)) (Nat.dvd_mul_right r (a/r))
    exact (show r*(S/r)-r*(a/r)=S-a by omega) ▸ dv

theorem double_cell {S a y r s : Nat} (le : a≤S) (level : 12≤y)
    (cut : S-a+12<(y+1)^3) (b : Rough y (S-a)) (c : Rough y (S-a+12))
    (l : Trial (S-a) r) (h : Trial (S-a+12) s) :
    PrimeD r ∧ PrimeD s ∧ r.gcd s=1 ∧ a%r=S%r ∧ a%s=(S+12)%s := by
  have pr := trial_is_prime (by omega) b l
  have ps := trial_is_prime cut c h
  have high := b r l.1 (Nat.lt_of_lt_of_le (square_gt l.1) l.2.1) l.2.2
  have diff : s≠r := by
    intro e
    subst s
    have dv := Nat.dvd_sub h.2.2 l.2.2
    have bound := Nat.le_of_dvd (by decide : 0<12)
      ((show S-a+12-(S-a)=12 by omega) ▸ dv : r∣12)
    omega
  have g := Nat.gcd_pos_of_pos_left s (show 0<r by omega)
  have gr := Nat.gcd_le_left s (show 0<r by omega)
  have gs := Nat.gcd_le_right r (show 0<s by have := h.1;omega)
  have gcd : r.gcd s=1 := by
    apply Classical.byContradiction
    intro bad
    by_cases e : r.gcd s<r
    · exact pr.2 _ (by omega) e (Nat.gcd_dvd_left r s)
    exact ps.2 _ (by omega) (by omega) (Nat.gcd_dvd_right r s)
  refine ⟨pr,ps,gcd,(shifted_residue le).mp l.2.2,(shifted_residue (by omega)).mp ?_⟩
  exact (show S-a+12=S+12-a by omega) ▸ h.2.2

-- The two columns are failure indicators of the two right partners.
theorem inventory (rows : List (Bool × Bool)) :
    rows.countP (fun t => !t.1 && !t.2) + rows.countP Prod.fst + rows.countP Prod.snd =
    rows.length + rows.countP (fun t => t.1 && t.2) := by
  induction rows with
  | nil => rfl
  | cons t rows ih =>
    obtain ⟨l,r⟩ := t
    cases l <;> cases r <;> simp at * <;> omega

noncomputable def pool (y S : Nat) : List Nat := by
  classical
  exact (List.range (S+1)).filter fun a => decide (Lower PrimeD 6 a ∧ 2≤S-a ∧ Rough y (S-a) ∧ Rough y (S-a+12))

noncomputable def flags (S a : Nat) : Bool × Bool := by
  classical
  exact (decide (∃ r, Trial (S-a) r),decide (∃ r, Trial (S-a+12) r))

noncomputable def positive (y S : Nat) : Prop :=
  let rows := (pool y S).map (flags S)
  rows.countP Prod.fst + rows.countP Prod.snd < rows.length + rows.countP (fun t => t.1 && t.2)

theorem base_iff_positive (y S : Nat) : Base PrimeD S ↔ positive y S := by
  classical
  let rows := (pool y S).map (flags S)
  have counts := inventory rows
  have equival : positive y S ↔ ∃ t ∈ rows, (!t.1 && !t.2)=true := by
    rw [←List.countP_pos_iff]
    change _ ↔ 0 < rows.countP (fun t => !t.1 && !t.2)
    change rows.countP Prod.fst + rows.countP Prod.snd < rows.length + rows.countP (fun t => t.1 && t.2) ↔ _
    omega
  rw [equival]
  constructor
  · rintro ⟨a,b,ha,hb,eq⟩
    have sub : S-a=b := by omega
    have rough {v} (p : PrimeD v) : Rough y v := fun d hd lt dv => (p.2 d hd lt dv).elim
    have mem : a ∈ pool y S := by
      simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq,sub]
      exact ⟨by omega,ha,hb.1.1,rough hb.1,rough hb.2⟩
    refine ⟨flags S a,List.mem_map.mpr ⟨a,mem,rfl⟩,?_⟩
    simp [flags,sub,(trial_prime hb.1.1).mp hb.1,(trial_prime hb.2.1).mp hb.2]
  · rintro ⟨t,mem,good⟩
    obtain ⟨a,ma,eq⟩ := List.mem_map.mp mem
    simp only [pool,List.mem_filter,List.mem_range,decide_eq_true_eq] at ma
    obtain ⟨le,ha,hb,_,_⟩ := ma
    subst t
    simp [flags] at good
    exact ⟨a,S-a,ha,⟨(trial_prime hb).mpr (by simpa using good.1),
      (trial_prime (by omega : 2≤S-a+12)).mpr (by simpa using good.2)⟩,by omega⟩

theorem pointwise (y L : Nat) :
    Mixed PrimeD (L+18) ∧ Mixed PrimeD (L+24) ↔
    (positive y (L+6) ∨ positive y (L+12) ∨ positive y (L+18)) ∨
    (positive y L ∧ positive y (L+24)) := by
  rw [adjacent_iff]
  unfold Common
  simp only [base_iff_positive y]

#print axioms two_forests
#print axioms trial_prime
#print axioms unique_trial
#print axioms trial_is_prime
#print axioms shifted_residue
#print axioms double_cell
#print axioms inventory
#print axioms base_iff_positive
#print axioms pointwise
end A240712.Round29
