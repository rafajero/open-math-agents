import Mathlib.Data.Nat.Basic
namespace SumnerLowDegree.Loads

/-- Hall arithmetic for a central out-tree with k terminal sites. i and j
count only the participating terminal sites. d and e are omitted demands. -/
theorem in_only {P k i d b : ℕ} (omitCount : i+d ≥ k)
    (wins : 2*b+k+1 ≥ 2*P+i) : P ≤ b+d := by omega

theorem out_only {Q t e b : ℕ} (tail : t ≤ 2*e)
    (wins : 2*b+t ≥ 2*Q) : Q ≤ b+e := by omega

theorem separated {P Q k d e b : ℕ} (missing : k ≤ d+e)
    (wins : 2*b+k ≥ 2*(P+Q)+1) : P+Q ≤ b+d+e := by omega

theorem crossed {P Q k c i j d e b gap : ℕ}
    (cost : c+k ≤ 2*(d+e)+i+j+1)
    (span : gap+i+j+1 ≤ c+k)
    (wins : 2*b+gap+1 ≥ 2*(P+Q)) : P+Q ≤ b+d+e := by omega

theorem window_failure {R M c b u H A Q a : ℕ}
    (miss : H+1 ≤ c+b+Q)
    (leaf : H+a+1 ≤ c+b+Q+A)
    (count : M+R+c+b+u+A ≤ H+M+H) :
    R+a+2+u ≤ 2*Q+c+b := by omega

#print axioms in_only
#print axioms out_only
#print axioms separated
#print axioms crossed
#print axioms window_failure
end SumnerLowDegree.Loads
