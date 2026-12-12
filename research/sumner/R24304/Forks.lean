import Lock
import Suffix

open Finset
namespace SumnerLowDegree.Forks

/-- The three budgets cover homogeneous totals, with no upper bound on
the number of terminal children or on the directed path length. -/
theorem trichotomy (d t P Q : ℕ) :
    Q ≤ 2*P ∨ d+t ≤ 2*Q ∨ 2*P ≤ d+t+2*t := by omega

/-- In the local ordering cheap children come first. Before completion
either all children seen are cheap or all unseen children are expensive. -/
theorem sibling_prefix (p q p' q' h : ℕ)
    (total : h+q+q' ≤ 2*(p+p'))
    (ordered : q ≤ 2*p ∨ 2*p' ≤ q') :
    q ≤ 2*p ∧ h+q+q' ≤ 2*(p+p') := by omega

/-- Dross-Havet width and the two exterior widths add up exactly. -/
theorem core_width (c T P Q L δ : ℕ) (width : L+T+δ+1 = 2*P+c)
    (hc : 1 ≤ c) (ht : 1 ≤ T) :
    L+(c+T-1)+(2*Q+δ)+2 = 2*(c+P+Q) := by omega

/-- The additional active parents in the reverse pass pay for δ sites. -/
theorem reserve_fork {P Q T c L R t g e u v b w z δ : ℕ}
    (width : L+T+δ+1 = 2*P+c) (right : R = 2*Q+δ)
    (tail : t ≤ 2*e+δ) (median : R+t+g ≤ 2*w)
    (tight : w+z+e ≤ Q+t+v) (cover : b+v ≤ z+g) (used : v ≤ u) :
    L+(T+δ)+2+u > 2*P+c+b := by
  have paid := Lock.locks_paid tail (by omega : 2*Q+δ+t+g ≤ 2*w) tight cover used
  omega

/-- Among the arms whose forks precede the cut, each later terminal
has at least one later outgoing request. -/
theorem suffix_pays (whole rest t qWhole qRest e δ : ℕ)
    (partition : t = whole+rest)
    (full : whole ≤ 2*qWhole+δ) (part : rest ≤ qRest)
    (demand : qWhole+qRest ≤ e) : t ≤ 2*e+δ := by omega

theorem expansion {I : Type} (S : Finset I) (d p t : I → ℕ)
    (pos : ∀ i ∈ S, t i ≤ p i)
    (long : ∀ i ∈ S, 2*p i ≤ d i+t i+2*t i) :
    3+2*(∑ i ∈ S, (p i-t i)) ≤ (∑ i ∈ S, (d i+t i))+1+2 := by
  rw [mul_sum]
  have h : (∑ i ∈ S, 2*(p i-t i)) ≤ ∑ i ∈ S, (d i+t i) := by
    apply sum_le_sum
    intro i hi
    have := pos i hi
    have := long i hi
    omega
  omega

theorem side_credit (c r h q p : ℕ) (short : h+1 ≤ c) (paid : q+r ≤ 2*p) :
    h+q+r ≤ c+1+2*p := by omega

theorem side_first (c r h q : ℕ) (big : r+1 ≤ c) (paid : q ≤ h) :
    h+q+r ≤ c+1+2*h := by omega

#print axioms side_credit
#print axioms side_first
#print axioms trichotomy
#print axioms sibling_prefix
#print axioms core_width
#print axioms reserve_fork
#print axioms suffix_pays
#print axioms expansion
end SumnerLowDegree.Forks

