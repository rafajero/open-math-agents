/- Erdős 743 AD104. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   Arithmetic for the simultaneous repair. No IsPacking claim. -/
namespace E743.FixedTop

theorem sizes (m j : Nat) (lo : 1 ≤ j) (hi : j < m) :
    2 ≤ 2*j ∧ 3 ≤ 2*m+1-2*j ∧
    (2*j-1)+(2*m-2*j) = 2*m-1 := by omega

theorem gap (a b c s j : Nat) (low : s < a) (high : a+c < j)
    (bound : j ≤ a+b+c) :
    let u := a+b+c+1-j
    let r := j+s-a
    0 < u ∧ u ≤ b ∧ s+c < r ∧ r < j ∧ r+u = b+c+1+s := by omega

theorem skip (a c j b : Nat) (pos : 0 < a) (lo : a ≤ j) (hi : j ≤ a+c) :
    ∃ k ≤ c, b+k < b+k+a ∧ b+k+a-j = b ∧ j ≤ b+k+a := by
  exact ⟨j-a, by omega, by omega, by omega, by omega⟩

theorem between (r s j c i : Nat) (lo : s+c < r) (hi : r < j) (h : i ≤ c) :
    s < r-i ∧ r-i < j := by omega

theorem last_jump (a b c s j : Nat) (low : s < a) (high : a+c < j)
    (bound : j ≤ a+b+c) :
    let h := b+c+a-j
    h < b ∧ h+(j+s-a) = b+c+s ∧ b+c+s < b+c+a := by omega

theorem jump_then_small (a b c s j k : Nat) (low : s < a) (high : a+c < j)
    (bound : j ≤ a+b+1) (pos : 0 < k) (hk : k ≤ c) (ks : k < s) :
    let d := b+k+a
    let h := d-j
    j ≤ d ∧ h < b ∧ h+(j+s-a-k) = b+s ∧ b+k < b+s ∧ b+s < d := by omega

theorem small_then_jump (a b c s j k : Nat) (low : s < a) (high : a+c < j)
    (bound : j ≤ a+b+1) (hk : k ≤ c) (ks : s ≤ k)
    (tight : j = a+b+1 → s < k) :
    let d := b+k+a
    let h := d-s-j
    b+k < d-s ∧ j ≤ d-s ∧ h < b ∧ h+(j+s-a-k) = b := by omega
theorem mixed_shift (a b c s u r z : Nat) (low : s < a)
    (eq : r+u = b+c+1+s) (pos : 0 < u) (hz : z ≤ 1)
    (side : u < c ∨ (u = c ∧ 0 < s ∧ s ≤ c)) :
    let i := u-z
    let k := if i < s then i else i-s
    let m := a+b+c+1
    k < c ∧ ((b+k+a+r+z = m+b) ∨
      (b+k+a+r+z = m+b+s ∧ b+k < b+s ∧ b+s < b+k+a)) := by
  dsimp
  split <;> omega

theorem reflect_even (m t j : Int) :
    (m-1)-(t-j) = (m-t)+j-1 ∧
    (m-1)-(t+j-1) = (m-t)-j := by omega

theorem reflect_odd (m t j : Int) :
    (m-1)-(t+j-m-1) = (m-t)+m-j := by omega

end E743.FixedTop
