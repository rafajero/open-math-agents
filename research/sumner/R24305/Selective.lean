import BlockBudget
namespace SumnerLowDegree.Selective
open MixedBlock

/-- Broad directed core.  The compressed score includes the root. -/
theorem certified_split {c tips P Q am ap em ep : ℕ}
    (hc : 1 ≤ c) (ht : 1 ≤ tips)
    (hin : am ≤ P) (hout : ap ≤ Q)
    (score : c + tips + 2*(em+ep) ≤ am+ap ∨
      (c+tips+2*(em+ep) ≤ am+ap+1 ∧ tips%2 = 1)) :
    ∃ L R : ℕ,
      L + (c+tips-1) + R = 2*(c+P+Q)-2 ∧
      2*(P+em)+c ≤ L+am+1 ∧
      2*(Q+ep)+c ≤ R+ap+1 ∧
      (2*(Q+ep)+c ≤ R+ap ∨ ((c+tips-1)-c)%2 = 0) := by
  apply split_two_sides hc hin hout
  omega

/-- At the same boundary, a better score with matching tip parity
preserves acceptance under every continuation. -/
theorem prune {s t ext : ℤ} {i j k : ℕ}
    (better : s ≤ t) (par : i%2=j%2)
    (ok : 1 ≤ s+ext ∨ (0 ≤ s+ext ∧ (i+k)%2=1)) :
    1 ≤ t+ext ∨ (0 ≤ t+ext ∧ (j+k)%2=1) := by omega

/-- A newly prepended block only needs the excess not already
covered by the sizes of the later blocks. -/
theorem prepend (e mass old slack : ℕ) :
    max old (e-mass) ≤ slack ↔ old ≤ slack ∧ e ≤ slack+mass := by omega

/-- Larger excess first never costs more than the adjacent inversion. -/
theorem exchange (e f a b m z : ℕ) (h : f ≤ e) :
    max (e-(b+m)) (max (f-m) z) ≤ max (f-(a+m)) (max (e-m) z) := by omega

/-- If a sorted subsequence first omits a smaller star, its next
chosen star needs at least the same slack for the common prefix. -/
theorem first_gap (p q m h E : ℕ) (sorted : p ≤ q)
    (fits : q-1 ≤ E+h+m) : p-1 ≤ E+h+m := by omega

/-- Retaining t-k terminal children, with flag for an active fork. -/
theorem retained (d t k f E : ℕ) (hk : k ≤ t) :
    ((t-k : ℕ) : ℤ) + t + f - (d + 2*((t-k : ℕ) : ℤ)) - 2*E =
    (k : ℤ) + f - d - 2*E := by omega

/-- Two short forks with two retained terminals each and one
outsourced path of length d with two single-source terminals. -/
theorem asymmetric (d δ : ℕ) (hd : 1 ≤ d) :
    10 + 1 ≤ (4+δ) + (4+1+d+2) := by omega

#print axioms certified_split
#print axioms prune
#print axioms prepend
#print axioms exchange
#print axioms first_gap
#print axioms retained
#print axioms asymmetric
end SumnerLowDegree.Selective
