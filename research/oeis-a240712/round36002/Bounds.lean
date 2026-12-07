import Std
namespace A240712.Round36002

/-- Every five consecutive step-12 sites include a multiple of five. -/
theorem five_sites (b : Nat) :
    b%5=0 ∨ (b+12)%5=0 ∨ (b+24)%5=0 ∨ (b+36)%5=0 ∨ (b+48)%5=0 := by omega

/-- Each successful unit drop counts toward g. Remaining capacity
is at most the remaining vertex count. -/
theorem neutral_bound (L z g remaining cap : Nat)
    (vertices : L = z + g + remaining)
    (drops : (L+1)/2 = g + cap) (independent : cap ≤ remaining) :
    z ≤ L/2 := by omega

theorem local_two (L z : Nat) (h : L ≤ 4) (hz : z ≤ L/2) : z ≤ 2 := by omega
#print axioms five_sites
#print axioms neutral_bound
#print axioms local_two
end A240712.Round36002
