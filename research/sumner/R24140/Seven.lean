import Lean.Elab.Tactic.Omega

/- Seven singleton leaves and minimum semidegree n-5. Here x is the smaller
orientation class, u and v count selected leaves, d counts omitted leaves.
Each pinned leaf has at least seven candidates in the fixed core embedding.
The cardinality and capacity hypotheses are the conclusions of the previously
proved Hall estimates. This file proves the arithmetic step only. -/
/- For a deficient set of 7-d leaves the outside union has at most 6-d
vertices. At least 3 outside candidates exist for each leaf by semidegree.
Hence d<4. A participating parent's opposite degree inside the used core
is at most 3-d, so each sign class has size at most 2*(3-d)+1.
These are the inequalities of the Hall argument in R24138/Eight.lean.

In every two-pin exception d=2. The three parents of one sign have at
most one internal neighbor each in the opposite direction. By tightTriple
they form a directed triangle and all vertices of the rest of the core
see them uniformly. Each of the three parents thus uses exactly m-2
neighbors in the leaf direction inside the core (m=n-7). Its outside
candidate set has at least (n-5)-(m-2)=4 vertices and is contained
in the common union of size at most four. All three sets coincide,
so the triangle is a module in the whole host. This paragraph gives
the application to tournaments; the Lean statements below are auxiliary. -/

namespace Sumner.Seven

def Possible (x a b d u v : Nat) : Prop :=
  x ≤ 3 ∧ a ≤ x ∧ b ≤ 7-x ∧ d < 4 ∧
  u+a ≤ x ∧ v+b ≤ 7-x ∧ u+v=7-d ∧ u ≤ 7-2*d ∧ v ≤ 7-2*d

theorem onePin (x d u v : Nat)
    (h : Possible x (if x=0 then 0 else 1) (if x=0 then 1 else 0) d u v) :
    (x=2 ∧ d=1 ∧ u=1 ∧ v=5) ∨
    (x=3 ∧ ((d=1 ∧ u=2 ∧ v=4) ∨ (d=2 ∧ u=2 ∧ v=3))) := by
  unfold Possible at h
  split at h <;> omega

theorem twoPins (x a b d u v : Nat) (num : a+b=2) (h : Possible x a b d u v) :
    (x=2 ∧ a=0 ∧ d=2 ∧ u=2 ∧ v=3) ∨
    (x=3 ∧ a=0 ∧ d=2 ∧ u=3 ∧ v=2) ∨
    (x=3 ∧ a=1 ∧ d=2 ∧ u=2 ∧ v=3) := by
  unfold Possible at h
  omega

theorem threePins (x a b d u v : Nat) (num : 3 ≤ a+b) : ¬ Possible x a b d u v := by
  unfold Possible
  omega

#print axioms onePin
#print axioms twoPins
#print axioms threePins
end Sumner.Seven

namespace Sumner.Seven
/-- Three tight parents in the same direction form a directed triangle.
R is the core adjacency, reversed if necessary. Each marked vertex admits
at most one R-neighbor in the core. They therefore have no R-neighbor
outside the triple in the core. -/
theorem tightTriple {V : Type} (R : V → V → Prop) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (tour : ∀ x y, x ≠ y → R x y ∨ R y x)
    (unique : ∀ x, (x=a ∨ x=b ∨ x=c) → ∀ y z, R x y → R x z → y=z) :
    ((R a b ∧ R b c ∧ R c a) ∨ (R b a ∧ R c b ∧ R a c)) ∧
    (∀ x, (x=a ∨ x=b ∨ x=c) → ∀ z, R x z → z=a ∨ z=b ∨ z=c) := by
  have ua := unique a (Or.inl rfl)
  have ub := unique b (Or.inr (Or.inl rfl))
  have uc := unique c (Or.inr (Or.inr rfl))
  have cycle : (R a b ∧ R b c ∧ R c a) ∨ (R b a ∧ R c b ∧ R a c) := by
    rcases tour a b ab with h|h
    · rcases tour c a ac.symm with j|j
      · rcases tour b c bc with k|k
        · exact Or.inl ⟨h,k,j⟩
        · exact False.elim (ab (uc _ _ j k))
      · exact False.elim (bc (ua _ _ h j))
    · rcases tour b c bc with j|j
      · exact False.elim (ac (ub _ _ h j))
      · rcases tour a c ac with k|k
        · exact Or.inr ⟨h,j,k⟩
        · exact False.elim (ab (uc _ _ k j))
  refine ⟨cycle, ?_⟩
  intro x hx z hz
  rcases hx with rfl|rfl|rfl <;> rcases cycle with ⟨h,j,k⟩|⟨h,j,k⟩ <;>
    first | exact Or.inl (ua _ _ hz h) | exact Or.inr (Or.inl (ua _ _ hz h))
          | exact Or.inr (Or.inr (ua _ _ hz k)) | exact Or.inl (ub _ _ hz h)
          | exact Or.inr (Or.inr (ub _ _ hz j)) | exact Or.inl (uc _ _ hz k)
          | exact Or.inr (Or.inl (uc _ _ hz j))
#print axioms tightTriple
end Sumner.Seven
