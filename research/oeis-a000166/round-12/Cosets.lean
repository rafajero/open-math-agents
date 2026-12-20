import Quad
namespace A000166.Quad

def index (i j k l : ℕ) : ℕ := 3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1

def Allowed (q r : ℕ) : Prop :=
  IsSquare (signedRem q r : ZMod q) ∧ (q = 11 → r ∉ [0, 1, 2, 4, 7])

def Period (q t : ℕ) : Prop :=
  (25 : ZMod q) ^ t = 1 ∧ (49 : ZMod q) ^ t = 1 ∧
    (169 : ZMod q) ^ t = 1 ∧ (289 : ZMod q) ^ t = 1

/-- Finite local condition. Each modulus may use its own extension. -/
def Admissible (M i j k l : ℕ) : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 47521 → Period q (q - 1) →
    ∃ x < q - 1, ∃ y < q - 1, ∃ z < q - 1, ∃ w < q - 1,
    Allowed q (index (i + M*x) (j + M*y) (k + M*z) (l + M*w) % q)

theorem residue_of_lift (q M t i j k l : ℕ) (hp : Period q t) :
    index (i % (M*t)) (j % (M*t)) (k % (M*t)) (l % (M*t)) % q =
      index i j k l % q := by
  have h (b : ZMod q) (e : ℕ) (he : b ^ t = 1) : b ^ (e % (M*t)) = b ^ e := by
    symm
    apply pow_eq_pow_mod
    rw [Nat.mul_comm M, pow_mul, he, one_pow]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  unfold index
  push_cast
  rw [h _ i hp.1,h _ j hp.2.1,h _ k hp.2.2.1,h _ l hp.2.2.2]

theorem candidate_admissible (M i j k l : ℕ) (hm : 0 < M) (hc : Candidate i j k l) :
    Admissible M (i % M) (j % M) (k % M) (l % M) := by
  intro q hq _ hp
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ex,ey,ez,ew⟩ :=
    quad_lift M (q-1) i j k l hm (by omega)
  refine ⟨x,hx,y,hy,z,hz,w,hw,?_⟩
  rw [ex,ey,ez,ew,residue_of_lift q M (q-1) i j k l hp]
  obtain ⟨a,hn,he,hs⟩ := hc
  constructor
  · rw [signedRem_correct q _ (by omega), ← signed_period, signedValue, index,
        he.neg_one_pow, one_mul, hs, Nat.cast_pow]
    exact ⟨(a : ZMod q), sq _⟩
  · intro eq
    subst q
    exact offset_five_classes _ a hn he hs

/-- A local obstruction propagates to every extension, without assumptions on the exponents. -/
theorem exclude_cell (M i j k l a : ℕ) (hm : 0 < M) (hl : 0 < l)
    (h : ¬Admissible M (i % M) (j % M) (k % M) (l % M)) :
    numDerangements (3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1) ≠ a ^ 2 :=
  fun hs => h (candidate_admissible M i j k l hm (candidate_of_square i j k l a hl hs))

end A000166.Quad
