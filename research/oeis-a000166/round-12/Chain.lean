import Packed
namespace A000166.Quad
def decode4 (t n : ℕ) := (n/t/t/t, n/t/t%t, n/t%t, n%t)
theorem code_correct {x y z w t : ℕ}
    (hx : x < t) (hy : y < t) (hz : z < t) (hw : w < t) :
    code t x y z w < t^4 ∧ decode4 t (code t x y z w) = (x,y,z,w) := by
  have ht : 0 < t := by omega
  have e : code t x y z w = w + t*(z+t*(y+t*x)) := by unfold code; ring
  rw [e]
  constructor
  · have step (a b m : ℕ) (ha : a < t) (hb : b < m) : a + t*b < t*m := by
      have h := Nat.mul_le_mul_left t hb
      rw [Nat.mul_succ] at h
      omega
    rw [show t^4 = t*(t*(t*t)) by ring]
    exact step _ _ _ hw (step _ _ _ hz (step _ _ _ hy hx))
  · simp only [decode4,Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt hw,Nat.div_eq_of_lt hz,
      Nat.div_eq_of_lt hy,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hz,
      Nat.mod_eq_of_lt hy,Nat.zero_add]

abbrev Region := ℕ → ℕ → ℕ → ℕ → Prop
def covers (M : ℕ) (P : Region) :=
  ∀ i j k l, Candidate i j k l → P (i%M) (j%M) (k%M) (l%M)
def transition (M t : ℕ) (rs : List Filter) (P Q : Region) :=
  ∀ a b c d, P a b c d → ∀ n < t^4,
    (mask M t a b c d (pack t rs) (2^(t^4)-1)).testBit n = true →
    let u := decode4 t n
    Q (a+M*u.1) (b+M*u.2.1) (c+M*u.2.2.1) (d+M*u.2.2.2)
theorem advance {M t : ℕ} {P Q : Region} {rs : List Filter}
    (hm : 0 < M) (ht : 0 < t) (hv : valid (M*t) rs)
    (hp : covers M P) (hs : transition M t rs P Q) : covers (M*t) Q := by
  intro i j k l hc
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el⟩ := quad_lift M t i j k l hm ht
  obtain ⟨hb,he⟩ := code_correct hx hy hz hw
  have h := hs _ _ _ _ (hp i j k l hc) _ hb (mask_hit hx hy hz hw ei ej ek el hc rs hv _
    (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb))
  simpa only [he,ei,ej,ek,el] using h
end A000166.Quad
