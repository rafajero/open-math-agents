import BKRange

namespace BurrP1.Twin.Spine.Prior

def Test (b t G p q z M : ℕ) :=
  let S := (2*b+8*t+4*G+14-2*z)/3
  let N := b+t+G-p-1-S
  let W := t+q+2+(S+1)/2
  t+b<S+p+1 ∨ (M-1)*N<N+W-(p-q)+(M*G-t)

set_option maxHeartbeats 2000000 in
/-- The first shift where the jump fails is the hardest remaining window. -/
theorem oneTest {b t G p q z M : ℕ} (zg : z≤G) (pt : p≤t) (used : q<p) (mp : 2≤M) :
    Check b t G p q z M ↔ Test b t G p q z M := by
  let S := (2*b+8*t+4*G+14-2*z)/3
  let N := fun s : ℕ => b+t+G-p-1-s
  let W := fun s : ℕ => t+q+2+(s+1)/2
  have ts : t≤S := by unfold S;omega
  have jump (s : ℕ) (len : s+p+1≤t+b) :
      N s+W s+2*(t+(p-q))+3+(G+1-z)>s+(p-q-1) ↔ s<S := by
    unfold N W S
    omega
  change Check b t G p q z M ↔
    t+b<S+p+1 ∨ (M-1)*N S<N S+W S-(p-q)+(M*G-t)
  constructor
  · intro ok
    rcases lt_or_ge (t+b) (S+p+1) with short|len
    · exact .inl short
    exact .inr ((ok S ts len).resolve_left (fun h => (lt_irrefl S) ((jump S len).mp h)))
  intro test s _ len
  rcases lt_or_ge s S with small|big
  · exact .inl ((jump s len).mpr small)
  right
  change (M-1)*N s<N s+W s-(p-q)+(M*G-t)
  have earlier := test.resolve_left (by omega)
  have mul (n : ℕ) : (M-1)*n=(M-2)*n+n := by
    rw [← Nat.succ_mul,show (M-2).succ=M-1 by omega]
  rw [mul] at earlier ⊢
  have dec := Nat.mul_le_mul_left (M-2) (show N s≤N S by unfold N;omega)
  have inc : W S≤W s := by unfold W;omega
  have paid : p-q≤W S := by unfold W;omega
  omega

#print axioms oneTest

end BurrP1.Twin.Spine.Prior
