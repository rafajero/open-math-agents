import FanReservoir
namespace SumnerLowDegree.StarBudget

/-- With d long arms already split, each consumed at least two outside
vertices. The remaining short arms have lengths one and two. -/
theorem short_demand {outside e one two longMass d : ℕ}
    (maximum : 2 * (outside + (longMass - d)) ≤ longMass + one + 2*two + e)
    (lengths : 3*d ≤ longMass) (slack : one + two ≤ e) :
    outside - e ≤ two ∧ 3*(outside - e) ≤ outside := by omega

/-- In reverse order, enough entries remain for the next arm. -/
theorem reverse_supply {pool chosen used wins entries : ℕ}
    (room : 2*used ≤ pool - chosen) (split : 2 ≤ chosen) (fits : chosen ≤ pool)
    (median : pool ≤ 2*wins+1) (supply : wins+1 ≤ entries) :
    used < entries ∧ 2*(used+1) ≤ pool := by omega

/-- If the pool is too small for the next long arm, discard it. -/
theorem stop_long {pool len L e : ℕ} (small : pool < len - 1)
    (bound : len ≤ L) (slack : L - 2 ≤ e) : pool ≤ e := by omega

/-- The ordinary in-arborescence allowance and the spider allowance
together cover all orders of the subdivided star. -/
theorem star_budget {H L m a extra : ℕ} (centers : 2 ≤ H)
    (short : m + 2 ≤ H) (active : H + (L-1) + m ≤ a)
    (ordinary : extra ≤ H-3) (spider : extra ≤ max m (L-2)) :
    2*extra + 1 ≤ a := by omega

theorem no_inward {H a extra : ℕ} (centers : 2 ≤ H)
    (active : H ≤ a) (zero : extra = 0) : 2*extra+1 ≤ a := by omega

theorem short_supply {outside q used wins entries : ℕ} (limit : 3*q ≤ outside)
    (remaining : used < q) (average : outside-used ≤ 2*wins+1)
    (supply : wins+1 ≤ entries) : used < entries := by omega

#print axioms short_supply
#print axioms short_demand
#print axioms reverse_supply
#print axioms stop_long
#print axioms star_budget
#print axioms no_inward
end SumnerLowDegree.StarBudget
