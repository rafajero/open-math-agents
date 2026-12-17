import NoBlocks79
import SideLock79
namespace E628.Six79
open Finset E628.Block
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {J : Finset α} {F : α → Finset β} {s : α → β} {b h : β}

def fault (F : α → Finset β) (s : α → β) (i j : α) :=
  s i ∈ F j ∧ (s j ≠ s i ∨ ∃ z ∈ F i, z ∈ F j ∧ z ≠ s i)

theorem conflict (n : J.card ≤ 11)
    (row : ∀ i ∈ J, (F i).card = 4) (special : (support J F b).card = 5)
    (degree : ∀ z ∈ J.biUnion F, 3 ≤ (support J F z).card)
    (own : ∀ i ∈ J, s i ∈ F i) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ fault F s i j := by
  by_contra no
  apply noBlocks n row special degree own
  · intro i m j l a
    by_contra e
    exact no ⟨i,m,j,l,fun d => e (congrArg s d.symm),a,Or.inl e⟩
  intro i m j l ne eq z u w
  by_contra k
  exact no ⟨i,m,j,l,ne,eq.symm ▸ own j l,Or.inr ⟨z,u,w,k⟩⟩

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Z I R : Finset V}

/- Any residue outside the charged vertices can be merged into one
   colour strip. The other two strips and the protected set cost three. -/
theorem loadFloor (r : rk G W = 8) (sa : Stable G (A ∪ R))
    (sb : Stable G B) (sc : Stable G C) (sz : Stable G Z)
    (cov : W ⊆ ((((I ∪ (A ∪ R)) ∪ B) ∪ C) ∪ Z)) :
    4 ≤ rk G I := by
  have z := (rmono G cov).trans (runion G _ _)
  have y := runion G ((I ∪ (A ∪ R)) ∪ B) C
  have x := runion G (I ∪ (A ∪ R)) B
  have p := runion G I (A ∪ R)
  have z1 := stableLow G sz
  have z2 := stableLow G sc
  have z3 := stableLow G sb
  have z4 := stableLow G sa
  omega

theorem insideSide (high : 6 ≤ rk G W) (sa : Stable G (A ∪ R)) (sz : Stable G Z)
    (cov : W ⊆ I ∪ (A ∪ R) ∪ Z) : 4 ≤ rk G (I ∩ W) := by
  have sub : W ⊆ I ∩ W ∪ (A ∪ R) ∪ Z := by
    intro i h
    have := cov h
    simp only [mem_union,mem_inter] at *
    tauto
  have z := (rmono G sub).trans (runion G _ _)
  have u := runion G (I ∩ W) (A ∪ R)
  have y := stableLow G sa
  have v := stableLow G sz
  omega

#print axioms conflict
#print axioms loadFloor
#print axioms insideSide
end E628.Six79
