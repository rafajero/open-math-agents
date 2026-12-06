import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic

namespace A240712.Round13
-- Left offsets are x+{0,6,30,36,90,96}; right bases are 2n-x-{18,48,90}.
def banned {p : ℕ} (t : ZMod p) : List (ZMod p) :=
  [0,-6,-30,-36,-90,-96,t-18,t-6,t-48,t-36,t-90,t-78]

private theorem small (p : Fin 13) (hp : p.val.Prime) (t : Fin p.val) :
    ∃ x : Fin p.val, (x.val : ZMod p.val) ∉ banned (2*(t.val : ZMod p.val)) := by
  revert t hp p
  decide

theorem admissible (p n : ℕ) (hp : p.Prime) :
    ∃ x : ZMod p, x ∉ banned (2*(n : ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : p < 13
  · obtain ⟨x,hx⟩ := small ⟨p,h⟩ hp ⟨n%p,Nat.mod_lt _ hp.pos⟩
    exact ⟨x.val,by simpa using hx⟩
  · let b := banned (2*(n : ZMod p))
    have hc : b.toFinset.card ≤ 12 := b.toFinset_card_le
    by_contra! hall
    have hs : (Finset.univ : Finset (ZMod p)) ⊆ b.toFinset := by
      intro x _; exact List.mem_toFinset.mpr (hall x)
    have hh := Finset.card_le_card hs
    rw [Finset.card_univ,ZMod.card] at hh
    omega

theorem patternCRT (n : ℕ) (S : Finset ℕ) (primes : ∀ p ∈ S, Nat.Prime p) :
    ∃ x : ℕ, x < S.prod id ∧ ∀ p ∈ S, (x : ZMod p) ∉ banned (2*(n : ZMod p)) := by
  classical
  let a (p : ℕ) : ZMod p := if h : p.Prime then (admissible p n h).choose else 0
  let c := Nat.chineseRemainderOfFinset (fun p => (a p).val) id S
    (fun p hp => (primes p hp).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (primes i hi) (primes j hj)).mpr hij)
  refine ⟨c.val, Nat.chineseRemainderOfFinset_lt_prod _ _ _ _, ?_⟩
  intro p hp
  have h := primes p hp
  have : NeZero p := ⟨h.ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff c.val (a p).val p).mpr (c.property p hp)
  have eqv : (c.val : ZMod p) = a p := by simpa using he
  rw [eqv]
  simpa only [a,dif_pos h] using (admissible p n h).choose_spec

-- Each parameter can cover at most one of the three edges.
def separate (q : ℕ) (a b : List ℕ) : Bool :=
  a.all fun u => b.all fun v => u%q != v%q
def disjointSlots (q : ℕ) : Bool :=
  separate q [0,6] [30,36] && separate q [0,6] [90,96] &&
  separate q [30,36] [90,96] && separate q [18,30] [48,60] &&
  separate q [18,30] [90,102] && separate q [48,60] [90,102]
theorem disjoint_for_new_prime (q : ℕ) (hp : q.Prime) (h : 13 ≤ q) : disjointSlots q = true := by
  by_cases hb : q < 103
  · exact (by decide : ∀ r : Fin 103, r.val.Prime → 13 ≤ r.val → disjointSlots r.val = true) ⟨q,hb⟩ hp h
  · simp [disjointSlots,separate,Nat.mod_eq_of_lt (show 0<q by omega),
      Nat.mod_eq_of_lt (show 6<q by omega),Nat.mod_eq_of_lt (show 18<q by omega),
      Nat.mod_eq_of_lt (show 30<q by omega),Nat.mod_eq_of_lt (show 36<q by omega),
      Nat.mod_eq_of_lt (show 48<q by omega),Nat.mod_eq_of_lt (show 60<q by omega),
      Nat.mod_eq_of_lt (show 90<q by omega),Nat.mod_eq_of_lt (show 96<q by omega),
      Nat.mod_eq_of_lt (show 102<q by omega)]

def pass23 (x j : ℕ) : Bool :=
  let y := 2*127885451-x-6*j
  [x,x+6,y,y+12].all fun z => z.gcd 223092870 == 1
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem void839 : ∀ i : Fin 839, ∀ j : Fin 4, pass23 (105149352+i.val) j.val = false := by decide
theorem endpoints : pass23 105149351 0 && pass23 105150191 2 = true := by decide
#print axioms patternCRT
#print axioms disjoint_for_new_prime
#print axioms void839
#print axioms endpoints
end A240712.Round13
