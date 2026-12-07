import Std
namespace A240712.Round32751
/-- Ceil(length/2) for the two surviving subpaths of lengths l,r. -/
theorem deletion_saving (l r : Nat) :
    (l+r+2)/2 = (l+1)/2 + (r+1)/2 + (if l%2=0 ∧ r%2=0 then 1 else 0) := by
  split <;> omega
#print axioms deletion_saving
end A240712.Round32751
