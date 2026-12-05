import Mathlib.Data.Nat.Prime
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace A240712.JointSieve

/-- At base t-s, the four candidate primes are x,x+6,t-s-x,t-s-x+12. -/
def Pass {p : ℕ} (t x s : ZMod p) : Prop :=
  x ≠ 0 ∧ x ≠ -6 ∧ x ≠ t-s ∧ x ≠ t+(12-s)

instance {p : ℕ} (t x s : ZMod p) : Decidable (Pass t x s) := by unfold Pass; infer_instance

theorem pass_iff_nonzero {p : ℕ} (t x s : ZMod p) :
    Pass t x s ↔ x≠0 ∧ x+6≠0 ∧ t-s-x≠0 ∧ t-s-x+12≠0 := by
  have he : t-s-x+12=(t+(12-s))-x := by ring
  rw [he]
  simp only [Pass, ne_eq, add_eq_zero_iff_eq_neg, sub_eq_zero]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨h1,h2,Ne.symm h3,Ne.symm h4⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨h1,h2,Ne.symm h3,Ne.symm h4⟩

def Triple {p : ℕ} (t x : ZMod p) (b : Bool) : Prop :=
  Pass t x 0 ∧ Pass t x (if b then 12 else 6) ∧ Pass t x 18

instance {p : ℕ} (t x : ZMod p) (b : Bool) : Decidable (Triple t x b) := by
  unfold Triple
  infer_instance

def middle (t : ZMod 5) : Bool := decide (t=1 ∨ t=2)

private theorem at_two : ∀ b : Bool, ∃ x : ZMod 2, Triple 0 x b := by decide
private theorem at_three : ∀ t : ZMod 3, ∀ b : Bool, ∃ x : ZMod 3, Triple t x b := by decide
private theorem at_five : ∀ t : ZMod 5, ∃ x : ZMod 5, Triple t x (middle t) := by decide
private theorem at_seven : ∀ t : ZMod 7, ∀ b : Bool, ∃ x : ZMod 7, Triple t x b := by decide

theorem four_impossible : ∀ t x : ZMod 5,
    ¬ (Pass t x 0 ∧ Pass t x 6 ∧ Pass t x 12 ∧ Pass t x 18) := by decide

private theorem large (p : ℕ) (hp : 8<p) (t : ZMod p) (b : Bool) :
    ∃ x : ZMod p, Triple t x b := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  let bad : List (ZMod p) := [0,-6,t,t+12,t-6,t+6,t-12,t-18]
  have hcard : bad.toFinset.card ≤ 8 := bad.toFinset_card_le
  have hex : ∃ x : ZMod p, x ∉ bad.toFinset := by
    by_contra! h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ bad.toFinset := fun x _ => h x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ,ZMod.card] at hle
    omega
  obtain ⟨x,hx⟩ := hex
  refine ⟨x,?_⟩
  simp [bad] at hx
  obtain ⟨h0,hm,ht,hp12,hm6,hp6,hm12,hm18⟩ := hx
  have ha : Pass t x 0 := by simpa only [Pass,sub_zero] using And.intro h0 ⟨hm,ht,hp12⟩
  have e6 : (12:ZMod p)-6=6 := by ring
  have e18 : (12:ZMod p)-18= -6 := by ring
  have hb : Pass t x 6 := by simpa only [Pass,e6] using And.intro h0 ⟨hm,hm6,hp6⟩
  have hc : Pass t x 12 := by simpa only [Pass,sub_self,add_zero] using And.intro h0 ⟨hm,hm12,ht⟩
  have hd : Pass t x 18 := by
    rw [Pass,e18,← sub_eq_add_neg]
    exact ⟨h0,hm,hm18,hm6⟩
  cases b
  · exact ⟨ha,hb,hd⟩
  · exact ⟨ha,hc,hd⟩

theorem single_prime (n p : ℕ) (hp : p.Prime) :
    ∃ x : ZMod p, Triple (2*(n : ZMod p)) x (middle (2*(n : ZMod 5))) := by
  by_cases h : 8<p
  · exact large p h _ _
  have h2 := hp.two_le
  have exc4 : p≠4 := by intro he; subst p; exact (by decide : ¬Nat.Prime 4) hp
  have exc6 : p≠6 := by intro he; subst p; exact (by decide : ¬Nat.Prime 6) hp
  have exc8 : p≠8 := by intro he; subst p; exact (by decide : ¬Nat.Prime 8) hp
  have cases' : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · have hz : (2 : ZMod 2)=0 := by decide
    rw [hz,zero_mul]
    exact at_two _
  · exact at_three _ _
  · exact at_five _
  · exact at_seven _ _

theorem finite_sieve (n : ℕ) (S : Finset ℕ) (primes : ∀ p ∈ S, Nat.Prime p) :
    ∃ x : ℕ, x < S.prod id ∧ ∀ p ∈ S, Triple (2*(n : ZMod p)) (x : ZMod p) (middle (2*(n : ZMod 5))) := by
  classical
  let a (p : ℕ) : ZMod p := if h : p.Prime then (single_prime n p h).choose else 0
  let c := Nat.chineseRemainderOfFinset (fun p => (a p).val) id S
    (fun p hp => (primes p hp).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (primes i hi) (primes j hj)).mpr hij)
  refine ⟨c.val, Nat.chineseRemainderOfFinset_lt_prod _ _ _ _, ?_⟩
  intro p hp
  have h := primes p hp
  haveI : NeZero p := ⟨h.ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff c.val (a p).val p).mpr (c.property p hp)
  have eqv : (c.val : ZMod p) = a p := by simpa using he
  rw [eqv]
  simpa only [a,dif_pos h] using (single_prime n p h).choose_spec

/-- True prime witnesses with the same physical x (j is the branch index). -/
def PrimeBase (t x j : ℕ) : Prop :=
  ∃ y, x+y+6*j=t ∧ x.Prime ∧ (x+6).Prime ∧ y.Prime ∧ (y+12).Prime

private theorem prime_gt_five_mod {k : ℕ} (h : k.Prime) (hk : 5<k) : k%5≠0 := by
  intro hz
  have := h.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hz)
  omega

private theorem no_six (a : ℕ) (h0 : a.Prime) (h1 : (a+6).Prime)
    (h2 : (a+12).Prime) (h3 : (a+18).Prime) (h4 : (a+24).Prime)
    (h5 : (a+30).Prime) : False := by
  by_cases ha : 5<a
  · have z0 := prime_gt_five_mod h0 ha
    have z1 := prime_gt_five_mod h1 (by omega)
    have z2 := prime_gt_five_mod h2 (by omega)
    have z3 := prime_gt_five_mod h3 (by omega)
    have z4 := prime_gt_five_mod h4 (by omega)
    omega
  · have ha2 := h0.two_le
    have hnot : a≠4 := by intro e; subst a; exact (by decide : ¬Nat.Prime 4) h0
    have he : a=2 ∨ a=3 ∨ a=5 := by omega
    rcases he with rfl | rfl | rfl
    · exact (by decide : ¬Nat.Prime 8) h1
    · exact (by decide : ¬Nat.Prime 9) h1
    · exact (by decide : ¬Nat.Prime 35) h5

theorem no_four_prime_bases (t x : ℕ) :
    ¬ (PrimeBase t x 0 ∧ PrimeBase t x 1 ∧ PrimeBase t x 2 ∧ PrimeBase t x 3) := by
  rintro ⟨⟨v,hv,_,_,pv,pv'⟩,⟨w,hw,_,_,pw,pw'⟩,⟨z,hz,_,_,pz,_⟩,⟨a,ha,_,_,pa,_⟩⟩
  have ev : v=a+18 := by omega
  have ew : w=a+12 := by omega
  have ez : z=a+6 := by omega
  subst v; subst w; subst z
  exact no_six a pa pz pw pv pw' pv'

theorem three_prime_bases_at_36 :
    PrimeBase 36 7 0 ∧ PrimeBase 36 7 2 ∧ PrimeBase 36 7 3 := by
  exact ⟨⟨29, by decide⟩,⟨17, by decide⟩,⟨11, by decide⟩⟩

#print axioms no_four_prime_bases
#print axioms three_prime_bases_at_36
#print axioms finite_sieve
#print axioms four_impossible
end A240712.JointSieve
