import Std
namespace A240712.Round179002

/-- For a screened center, m counts its divisor events; e counts forest credits. -/
def weight (m e : Nat) : Int := 1 - (m : Int) + (e : Int)
def valid (m e : Nat) : Prop := (m = 0 → e = 0) ∧ (0 < m → e < m)

/-- Local criterion, prior to interpreting an incidence-free center as prime. -/
theorem double_iff (a b u v j : Nat) (ha : valid a u) (hb : valid b v) :
    weight a u + weight b v - j = 2 ↔ a = 0 ∧ b = 0 ∧ j = 0 := by
  unfold weight valid at *
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  by_cases h : a = 0 <;> by_cases k : b = 0 <;> constructor <;> intro t <;> omega

/-- With one prime center, oriented first, characterize a strictly positive pair. -/
theorem single_iff (b v j : Nat) (hb : valid b v) (hc : 0 < b) :
    0 < weight 0 0 + weight b v - j ↔ b = v + 1 ∧ j = 0 := by
  have h := hb.2 hc
  unfold weight
  omega

/-- A pair of reflected prime centers gives the actual four-entry gap-12 witness.
P can be instantiated with primality. -/
def homogeneous12 (P : Nat → Prop) (n : Nat) : Prop :=
  ∃ a c, a + (c + 12) = 2*n ∧ P a ∧ P (a+12) ∧ P c ∧ P (c+12)

theorem excludes_double (P : Nat → Prop) (n a c m k u v j : Nat)
    (target : a + (c+12) = 2*n) (ha : P a) (hb : P (a+12))
    (left : m = 0 → P c) (right : k = 0 → P (c+12))
    (hm : valid m u) (hk : valid k v) (absent : ¬homogeneous12 P n) :
    weight m u + weight k v - j ≠ 2 := by
  intro h
  obtain ⟨hc, hd, _⟩ := (double_iff m k u v j hm hk).mp h
  exact absent ⟨a,c,target,ha,hb,left hc,right hd⟩

#print axioms double_iff
#print axioms single_iff
#print axioms excludes_double
end A240712.Round179002
