import Exceptional
namespace A240712.Round18

theorem cross_rows {P : ℕ → Prop} {x y d : ℕ} (sep : x+d≤y)
    (low : P x ∧ P y) (high : P (x+d) ∧ P (y+d)) :
    Nearby P d (x+y+d) := (nearby_iff P d _).mpr
      ⟨x,y,⟨low.1,high.1⟩,⟨low.2,high.2⟩,sep,rfl⟩

/-- In the six positions of the complementary progression, every distance-two
pair is one of the four mixed branches, for arbitrary relative ordering. -/
theorem six_slots {T x w : ℕ} (base : T=x+w+18) (hx : Lower Nat.Prime 6 x)
    {i : ℕ} (hi : i<4) (h : Lower Nat.Prime 12 (w+6*i)) : Mixed Nat.Prime T :=
  ⟨x,w+6*i,hx,h,by omega⟩

theorem outer_adj {n x w i : ℕ} (base : 2*n=x+w+18) (hx : Lower Nat.Prime 6 x)
    (sep : x+6≤w+6*i) (h : Lower Nat.Prime 6 (w+6*i))
    (hi : 1≤i ∧ i≤3) : Covered Nat.Prime 6 (2*n) := by
  exact ⟨_,(nearby_iff Nat.Prime 6 _).mpr ⟨x,w+6*i,hx,h,sep,rfl⟩,by omega⟩

#print axioms cross_rows
#print axioms six_slots
#print axioms outer_adj
end A240712.Round18
