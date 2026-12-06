import Profiles

namespace A240712.Round25
open Round19
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Standard synchronous coordinates. The right mask is reversed inside the R19 window. -/
theorem local_complete : ∀ l r : Fin 16, ∀ i : Fin 4,
    hit l i = true → partner l i 1 = true →
    hit r (3-i.val) = true →
    (partner r (3-i.val) 1 = true ∨ partner r (3-i.val) 2 = true) →
    (center l r || mixed l r) = true := by decide +kernel

/-- The reflected endpoint, its left partner, and its right partner fit in four slots. -/
theorem span (i j k : Int) (h : j=i-1 ∨ j=i+1)
    (g : k=i-2 ∨ k=i-1 ∨ k=i+1 ∨ k=i+2) :
    ∃ b, b≤i ∧ i≤b+3 ∧ b≤j ∧ j≤b+3 ∧ b≤k ∧ k≤b+3 := by
  refine ⟨min i (min j k), ?_⟩
  omega

def marked (m : Nat) (i : Nat) := m.testBit i
def count7 (m : Nat) := ((List.range 7).filter (marked m)).length
def pair7 (m : Nat) := [2,3,4].any fun i =>
  marked m i && (List.range 7).any fun j =>
    marked m j && decide (i+1=j ∨ j+1=i ∨ i+2=j ∨ j+2=i)

theorem capacity : ∀ m : Fin 128,
    ((marked m 0 = false ∧ marked m 5 = false) ∨
     (marked m 1 = false ∧ marked m 6 = false)) →
    pair7 m = false → count7 m ≤ 2 := by decide +kernel

theorem sharp : ∃ m : Fin 128, marked m 0 = false ∧ marked m 5 = false ∧
    pair7 m = false ∧ count7 m = 2 := by decide +kernel

/-- a,a+6,a+12 are left primes. Right slot j is y+6j and the target is a+y+24. -/
theorem edge_goal {P : Nat → Prop} {a y m : Nat} (ha : P a) (hb : P (a+6))
    (hc : P (a+12)) (sep : a+12 ≤ y)
    (snd : ∀ j, marked m j = true → P (y+6*j)) (found : pair7 m = true) :
    Goal P (a+y+24) := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h₂
  simp only [Bool.and_eq_true] at hj
  obtain ⟨h₃,h₄⟩ := hj
  have d := of_decide_eq_true h₄
  have qr : Qualified P (y+6*i) := by
    rcases d with h|h|h|h
    · exact Or.inl ⟨snd i h₁,_,snd j h₃,Or.inl (by omega)⟩
    · exact Or.inl ⟨snd i h₁,_,snd j h₃,Or.inr (by omega)⟩
    · exact Or.inr ⟨snd i h₁,_,snd j h₃,Or.inl (by omega)⟩
    · exact Or.inr ⟨snd i h₁,_,snd j h₃,Or.inr (by omega)⟩
  rcases hi with h|h|h <;> subst i
  · exact ⟨a+12,_,by omega,by omega,Or.inl ⟨hc,_,hb,Or.inr (by omega)⟩,qr⟩
  · exact ⟨a+6,_,by omega,by omega,Or.inl ⟨hb,_,ha,Or.inr rfl⟩,qr⟩
  · exact ⟨a,_,by omega,by omega,Or.inl ⟨ha,_,hb,Or.inl rfl⟩,qr⟩

theorem three_primes {P : Nat → Prop} {a y n : Nat} {m : Fin 128}
    (five : ∀ t, 5<t → P t → t%5≠0)
    (ha : P a) (hb : P (a+6)) (hc : P (a+12)) (la : 5<a)
    (sep : a+12 ≤ y) (tot : a+y+24=2*n) (phase : n%5=0)
    (snd : ∀ j, marked m j = true → P (y+6*j)) (pop : 3≤count7 m) :
    Goal P (2*n) := by
  have a₀ := five _ la ha
  have a₁ := five _ (by omega) hb
  have a₂ := five _ (by omega) hc
  have zero (j : Nat) (q : (y+6*j)%5=0) : marked m j = false := by
    cases h : marked m j with
    | false => rfl
    | true => exact False.elim (five _ (by omega) (snd j h) q)
  have holes : (marked m 0=false ∧ marked m 5=false) ∨
      (marked m 1=false ∧ marked m 6=false) := by
    by_cases res : y%5=0
    · exact Or.inl ⟨zero 0 (by omega),zero 5 (by omega)⟩
    · exact Or.inr ⟨zero 1 (by omega),zero 6 (by omega)⟩
  cases h : pair7 m with
  | false => have := capacity m holes h; omega
  | true => rw [←tot]; exact edge_goal ha hb hc sep snd h

#print axioms local_complete
#print axioms span
#print axioms capacity
#print axioms sharp
#print axioms edge_goal
#print axioms three_primes
end A240712.Round25
