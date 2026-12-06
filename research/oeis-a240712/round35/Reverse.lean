import Anchor

namespace A240712.Round35
open Round31

/-- Fix the right pair b,b+12; the designated left endpoint has gap six. -/
def Uses12 (P : Nat → Prop) (b T : Nat) :=
  ∃ x q, Endpoint P 6 x ∧ (q=b ∨ q=b+12) ∧ x+q=T

theorem reverse_path (P : Nat → Prop) (b u : Nat) :
    Uses12 P b (b+u+18) ↔
    (P (u+6) ∧ (P u ∨ P (u+12))) ∨
    (P (u+18) ∧ (P (u+12) ∨ P (u+24))) := by
  have h : Uses12 P b (b+u+18) ↔ Endpoint P 6 (u+6) ∨ Endpoint P 6 (u+18) := by
    constructor
    · rintro ⟨x,q,ep,h|h,e⟩
      · exact .inr ((show x=u+18 by omega) ▸ ep)
      · exact .inl ((show x=u+6 by omega) ▸ ep)
    · rintro (h|h)
      · exact ⟨u+6,b+12,h,.inr rfl,by omega⟩
      · exact ⟨u+18,b,h,.inl rfl,by omega⟩
  rw [h]
  simp only [Endpoint,show u+6-6=u by omega,show u+18-6=u+12 by omega]
  grind

theorem reverse_sound {P : Nat → Prop} {b T} (base : Lower P 12 b)
    (hit : Uses12 P b T) : QualifiedSum P T := by
  obtain ⟨x,q,hx,hq,e⟩ := hit
  have h : Endpoint P 12 q := by
    rcases hq with rfl|rfl
    · exact ⟨base.1,.inl base.2⟩
    · exact ⟨base.2,.inr (by simpa using base.1)⟩
  exact ⟨x,q,.inl hx,.inr h,e⟩

#print axioms reverse_path
#print axioms reverse_sound
end A240712.Round35
