import Std
namespace A240712.Round750
def exclusive (P : Nat → Prop) (a b x : Nat) :=
  P x ∧ (P (x+a) ∨ P (x-a)) ∧ ¬P (x+b) ∧ ¬P (x-b)

theorem forbidden {P a b x} (lo : exclusive P a b x) :
    ¬exclusive P a b (x+b) := fun hi => lo.2.2.1 hi.1

theorem outward {P a b x} (lo : exclusive P a b x)
    (hi : exclusive P a b (x+a+b)) : P (x-a) ∧ P (x+a+b+a) := by
  have left : ¬P (x+a) := by simpa using hi.2.2.2
  have right : ¬P ((x+a+b)-a) := by
    rw [show x+a+b-a=x+b by omega]
    exact lo.2.2.1
  exact ⟨lo.2.1.resolve_left left, hi.2.1.resolve_right right⟩

theorem eighteen {P : Nat → Prop} {p q : Nat}
    (a : exclusive P 6 12 p) (b : exclusive P 6 12 (p+18))
    (c : exclusive P 12 6 q) (d : exclusive P 12 6 (q+18)) :
    P (p-6) ∧ P (p+24) ∧ P (q-12) ∧ P (q+30) := by
  have l := outward a b
  have r := outward c d
  exact ⟨l.1,l.2,r.1,r.2⟩

theorem band {p q d A B : Nat} :
    (2*A≤p+q+d ∧ p+q+d≤2*B ∧ p+q+d≤4*q ∧ 4*(q+d)≤3*(p+q+d)) ↔
    (2*A≤p+q+d ∧ p+q+d≤2*B ∧ p+d≤3*q ∧ q+d≤3*p) := by omega

#print axioms forbidden
#print axioms outward
#print axioms eighteen
#print axioms band
end A240712.Round750
