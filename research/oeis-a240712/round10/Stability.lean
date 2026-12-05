import Mathlib.Data.Fintype.Basic

namespace A240712.Round10
/-- For offsets i=x-s and branches j, the left cover parameter may be i or
i+6. After translating the right parameter by 12, it may be v or v+12,
where v=i+6*j. -/
def Covered (E : ℕ → ℕ → Prop) (f : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i j, E i j → a=f i ∨ a=f (i+6) ∨ b=f (i+6*j) ∨ b=f (i+6*j+12)

theorem cover_stabilizes (E : ℕ → ℕ → Prop) (B q : ℕ)
    (window : ∀ i j, E i j → i<B ∧ j≤3) (large : B+29<q) :
    (∃ a b, Covered E (fun v => v%q) a b) ↔ ∃ a b, Covered E id a b := by
  have identical : ∀ i j, E i j →
      i%q=i ∧ (i+6)%q=i+6 ∧ (i+6*j)%q=i+6*j ∧ (i+6*j+12)%q=i+6*j+12 := by
    intro i j e
    obtain ⟨hi,hj⟩ := window i j e
    exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
           Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
  constructor <;> rintro ⟨a,b,h⟩ <;> refine ⟨a,b,?_⟩ <;> intro i j e <;>
    obtain ⟨h1,h2,h3,h4⟩ := identical i j e <;>
    simpa only [id_eq,h1,h2,h3,h4] using h i j e

def passes (x j : ℕ) : Bool :=
  let y := 2*6639326-6*j-x
  [x,x+6,y,y+12].all (fun v => Nat.gcd v 9699690 == 1)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem rejected : ∀ i : Fin 779, ∀ j : Fin 4, passes (8152512+i.val) j.val=false := by decide
theorem endpoints : passes 8152511 0 && passes 8153291 2 = true := by decide
#print axioms cover_stabilizes
#print axioms rejected
#print axioms endpoints
end A240712.Round10
