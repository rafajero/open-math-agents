import Reverse
namespace A240712.Round36
open Round25

theorem collision {P : Nat → Prop} {d x b : Nat} (xpair : Lower P d x)
    (bpair : Lower P d b) :
    PairSum (Endpoint P d) (x+b+d) := by
  exact ⟨x,b+d,⟨xpair.1,.inl xpair.2⟩,⟨bpair.2,.inr (by simpa using bpair.1)⟩,by omega⟩

theorem collision_nearby {P : Nat → Prop} {d x b : Nat} (xpair : Lower P d x)
    (bpair : Lower P d b) (sep : x+d≤b ∨ b+d≤x) : Nearby P d (x+b+d) := by
  apply (nearby_iff _ _ _).mpr
  rcases sep with h|h
  · exact ⟨x,b,xpair,bpair,h,rfl⟩
  · exact ⟨b,x,bpair,xpair,h,by omega⟩

theorem residual_exclusive {P : Nat → Prop} (h0 : ¬P 0) {x b n : Nat}
    (r : Residual P n) (hp : Lower P 12 b) (e : x+b+12=2*n) :
    ¬(P x ∧ P (x+12)) := by
  intro hx
  have s := (exact_cover P h0 12 _).mp (e ▸ collision hx hp)
  exact s.elim r.2.2.1 r.2.2.2.2

#print axioms collision
#print axioms collision_nearby
#print axioms residual_exclusive
end A240712.Round36
