import Increment
namespace A240712.Round33
open Round25 Round28 Round29 Round30 Round31

def Q (P : Nat → Prop) (z : Nat) := Endpoint P 6 z ∨ Endpoint P 12 z
def Uses (P : Nat → Prop) (a t : Nat) :=
  ∃ x z, (x=a ∨ x=a+6) ∧ Q P z ∧ x+z=t
def Pattern (P : Nat → Prop) (b : Nat) :=
  (P (b+12) ∧ (P b ∨ P (b+6) ∨ P (b+18) ∨ P (b+24))) ∨ (P (b+6) ∧ P (b+18))

private theorem low {P : Nat → Prop} {a b} :
    Uses P a (a+b+12) ↔ Q P (b+12) ∨ Q P (b+6) := by
  constructor
  · rintro ⟨x,z,h,hz,e⟩
    rcases h with h|h
    · exact .inl ((show z=b+12 by omega) ▸ hz)
    · exact .inr ((show z=b+6 by omega) ▸ hz)
  · rintro (h|h)
    · exact ⟨a,b+12,.inl rfl,h,by omega⟩
    · exact ⟨a+6,b+6,.inr rfl,h,by omega⟩

private theorem high {P : Nat → Prop} {a b} :
    Uses P a (a+b+18) ↔ Q P (b+12) ∨ Q P (b+18) := by
  constructor
  · rintro ⟨x,z,h,hz,e⟩
    rcases h with h|h
    · exact .inr ((show z=b+18 by omega) ▸ hz)
    · exact .inl ((show z=b+12 by omega) ▸ hz)
  · rintro (h|h)
    · exact ⟨a+6,b+12,.inr rfl,h,by omega⟩
    · exact ⟨a,b+18,.inl rfl,h,by omega⟩

theorem anchor_iff (P : Nat → Prop) (a b : Nat) :
    Uses P a (a+b+12) ∧ Uses P a (a+b+18) ↔ Pattern P b := by
  rw [low,high]
  simp only [Pattern,Q,Endpoint,show b+12-6=b+6 by omega,show b+12-12=b by omega,
    show b+18-12=b+6 by omega]
  grind

theorem qualified_of_use {P : Nat → Prop} {a t} (left : Lower P 6 a) (u : Uses P a t) :
    QualifiedSum P t := by
  obtain ⟨x,z,e,h,r⟩ := u
  have ends : Endpoint P 6 a ∧ Endpoint P 6 (a+6) :=
    ⟨⟨left.1,.inl left.2⟩,⟨left.2,.inr (by simpa using left.1)⟩⟩
  rcases e with e|e
  · exact ⟨x,z,.inl (e.symm ▸ ends.1),h,r⟩
  · exact ⟨x,z,.inl (e.symm ▸ ends.2),h,r⟩

theorem residual_anchor {P : Nat → Prop} (h0 : ¬P 0) {a b n}
    (left : Lower P 6 a) (e : a+b+12=2*n) (hr : Residual P n) (hs : Residual P (n+3))
    (pat : Pattern P b) : Pure P 6 12 a ∧ Pure P 6 12 (a+6) := by
  rcases pat with ⟨p,h|h|h|h⟩|⟨l,r⟩
  · have c := (common_purity h0 hr hs left (show Lower P 12 b from ⟨h,p⟩)).2.2 e
    exact ⟨c.1,c.2.1⟩
  · have ban := forced_midpoint h0 hr (show Endpoint P 6 a from ⟨left.1,.inl left.2⟩)
      (b:=b+6) p (by omega)
    exact (ban.1 h).elim
  · have ban := forced_midpoint h0 hr (show Endpoint P 6 a from ⟨left.1,.inl left.2⟩)
      (b:=b+6) p (by omega)
    exact (ban.2 h).elim
  · have c := (common_purity h0 hr hs left (show Lower P 12 (b+12) from ⟨p,h⟩)).2.1 (by omega)
    exact ⟨c.1,c.2.1⟩
  · have c := overlap_pure h0 hr hs left l r (by omega)
    exact ⟨c.1,c.2.1⟩

#print axioms anchor_iff
#print axioms qualified_of_use
#print axioms residual_anchor
end A240712.Round33
