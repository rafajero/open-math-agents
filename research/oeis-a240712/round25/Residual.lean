import NearbyCover

namespace A240712.Round25

def Residual (P : Nat → Prop) (n : Nat) :=
  300<n ∧ ¬Covered P 6 (2*n) ∧ ¬Covered P 12 (2*n) ∧
    ¬NearDiagonal P 6 (2*n) ∧ ¬NearDiagonal P 12 (2*n)

def Pure (P : Nat → Prop) (d e x : Nat) := Endpoint P d x ∧ ¬Endpoint P e x

theorem tail_residual (P : Nat → Prop) (h0 : ¬P 0) :
    (∀ n, 300<n → PairSum (fun p => Endpoint P 6 p ∨ Endpoint P 12 p) (2*n)) ↔
    ∀ n, Residual P n → Mixed P (2*n) := by
  constructor
  · intro h n ⟨hn,a,b,c,d⟩
    rcases (full_cover P h0 _).mp (h n hn) with (ha|hc)|(hb|hd)|hm
    · exact (a ha).elim
    · exact (c hc).elim
    · exact (b hb).elim
    · exact (d hd).elim
    · exact hm
  · intro h n hn
    apply (full_cover P h0 _).mpr
    by_cases a : Covered P 6 (2*n)
    · exact Or.inl (Or.inl a)
    by_cases c : NearDiagonal P 6 (2*n)
    · exact Or.inl (Or.inr c)
    by_cases b : Covered P 12 (2*n)
    · exact Or.inr (Or.inl (Or.inl b))
    by_cases d : NearDiagonal P 12 (2*n)
    · exact Or.inr (Or.inl (Or.inr d))
    exact Or.inr (Or.inr (h n ⟨hn,a,b,c,d⟩))

theorem pure_iff {P : Nat → Prop} (h0 : ¬P 0) {n : Nat} (h : Residual P n) :
    Mixed P (2*n) ↔ ∃ p q, Pure P 6 12 p ∧ Pure P 12 6 q ∧ p+q=2*n := by
  obtain ⟨_,a,b,c,d⟩ := h
  rw [←mixed_iff P h0]
  constructor
  · rintro ⟨p,q,hp,hq,hs⟩
    have bad {g : Nat} (hc : ¬Covered P g (2*n)) (hd : ¬NearDiagonal P g (2*n))
        (px : Endpoint P g p) (qx : Endpoint P g q) : False :=
      ((exact_cover P h0 g _).mp ⟨p,q,px,qx,hs⟩).elim hc hd
    exact ⟨p,q,⟨hp,fun t => bad b d t hq⟩,⟨hq,fun t => bad a c hp t⟩,hs⟩
  · rintro ⟨p,q,hp,hq,h⟩
    exact ⟨p,q,hp.1,hq.1,h⟩

theorem tail_pure (P : Nat → Prop) (h0 : ¬P 0) :
    (∀ n, 300<n → PairSum (fun p => Endpoint P 6 p ∨ Endpoint P 12 p) (2*n)) ↔
    ∀ n, Residual P n → ∃ p q, Pure P 6 12 p ∧ Pure P 12 6 q ∧ p+q=2*n := by
  rw [tail_residual P h0]
  exact ⟨fun f n h => (pure_iff h0 h).mp (f n h),
         fun f n h => (pure_iff h0 h).mpr (f n h)⟩

theorem triplet_middle {P : Nat → Prop} {a p : Nat}
    (ha : P a) (hc : P (a+12)) (pureP : Pure P 6 12 p)
    (inside : p=a ∨ p=a+6 ∨ p=a+12) :
    p=a+6 ∧ ¬P (p+12) ∧ ¬P (p-12) := by
  have noPlus (h : P (p+12)) := pureP.2 ⟨pureP.1.1,Or.inl h⟩
  have noMinus (h : P (p-12)) := pureP.2 ⟨pureP.1.1,Or.inr h⟩
  refine ⟨?_,noPlus,noMinus⟩
  rcases inside with h|h|h
  · subst p; exact (noPlus hc).elim
  · exact h
  · subst p; exact (noMinus (by simpa using ha)).elim

theorem quadruple_excluded {P : Nat → Prop} {a p : Nat}
    (h₀ : P a) (h₁ : P (a+6)) (h₂ : P (a+12)) (h₃ : P (a+18))
    (inside : p=a ∨ p=a+6 ∨ p=a+12 ∨ p=a+18) : ¬Pure P 6 12 p := by
  intro h
  rcases inside with h'|h'|h'|h' <;> subst p <;> apply h.2 <;> refine ⟨h.1.1,?_⟩
  · exact Or.inl h₂
  · exact Or.inl h₃
  · exact Or.inr (by simpa using h₀)
  · exact Or.inr (by simpa using h₁)

theorem forced_direction {P : Nat → Prop} {a q n : Nat}
    (five : ∀ t, 5<t → P t → t%5≠0) (la : 5<a) (lq : 17<q)
    (pa : P a) (pb : P (a+6)) (pc : P (a+12))
    (tot : a+6+q=2*n) (phase : n%5=0) :
    Endpoint P 12 q ↔ P q ∧ ((a%5=1 ∧ P (q-12)) ∨ (a%5=2 ∧ P (q+12))) := by
  have A := five _ la pa
  have B := five _ (by omega) pb
  have C := five _ (by omega) pc
  constructor
  · rintro ⟨h,hp|hm⟩
    · have := five _ (by omega) hp
      exact ⟨h,Or.inr ⟨by omega,hp⟩⟩
    · have := five _ (by omega) hm
      exact ⟨h,Or.inl ⟨by omega,hm⟩⟩
  · rintro ⟨h,⟨_,hm⟩|⟨_,hp⟩⟩
    · exact ⟨h,Or.inr hm⟩
    · exact ⟨h,Or.inl hp⟩

#print axioms tail_residual
#print axioms pure_iff
#print axioms tail_pure
#print axioms triplet_middle
#print axioms quadruple_excluded
#print axioms forced_direction
end A240712.Round25
