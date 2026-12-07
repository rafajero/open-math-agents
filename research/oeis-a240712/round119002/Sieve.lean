import Std
namespace A240712.Round119002

/-- Each survivor of the small-divisor sieve contributes its number of
distinct remaining prime divisors up to its own square root. -/
def cost (ds : List Nat) : Int := (ds.length : Int) - ds.sum

theorem multiplicity_identity (ds : List Nat) :
    cost ds + ((ds.map (fun t => t-1)).sum : Nat) = (ds.count 0 : Int) := by
  induction ds with
  | nil => decide
  | cons a tail ih =>
    cases a with
    | zero => simp [cost] at *; omega
    | succ a => simp [cost] at *; omega

theorem lower_bound (ds : List Nat) : cost ds ≤ (ds.count 0 : Int) := by
  have := multiplicity_identity ds
  omega

theorem strict_surplus (ds : List Nat) (K J : Nat) (covers : ds.count 0 ≤ K)
    (h : (J : Int) < cost ds) : J < K := by
  have := lower_bound ds
  omega
#print axioms multiplicity_identity
#print axioms lower_bound
#print axioms strict_surplus
end A240712.Round119002
