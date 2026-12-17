import ThreeFaces
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync E628.Faces76
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
variable {c : V → Fin 5} {i : Fin 5} {z v : V}

omit [Fintype V] in
theorem shiftColour (pc : TihanySeparator.Proper G C c) (a : i ∈ avail G C c v) :
    TihanySeparator.Proper G C (fun y => if y = v then i else c y) := by
  intro y k w l e
  by_cases f : y = v
  · subst y
    simp only [if_true, if_neg e.ne.symm]
    exact (allowed G).mp a w l e
  by_cases b : w = v
  · subst w
    simp only [if_true, if_neg f]
    exact ((allowed G).mp a y k e.symm).symm
  simp only [if_neg f,if_neg b]
  exact pc _ k _ l e

omit [Fintype V] in
theorem stay (n : ¬ G.Adj x v) (a : Reach G C A c x z i) :
    Reach G C A (fun y => if y = v then i else c y) x z i := by
  constructor
  · apply (allowed G).mpr
    intro y l e
    rw [if_neg (show y ≠ v from fun f => n (f ▸ e))]
    exact (allowed G).mp a.1 y l e
  intro y l
  obtain ⟨j,k,b⟩ := a.2 y l
  refine ⟨j,(allowed G).mpr ?_,b⟩
  intro w m e
  split
  · exact b
  exact (allowed G).mp k w m e

theorem secondRestriction (d : Frame G W Q A C)
    (pc : TihanySeparator.Proper G C c) (col : ∀ x ∈ Q, Reach G C A c x z i)
    (used : i ∈ C.image c) (m : v ∈ C) (diff : c v ≠ i) (a : i ∈ avail G C c v) :
    ∃ x ∈ Q, ∃ f : V → Fin 5, TihanySeparator.Proper G C f ∧ Reach G C A f x z i ∧
      ∃ y ∈ C, c v ≠ c y ∧ f v = f y := by
  have l : ∃ x ∈ Q, ¬ G.Adj x v := by
    by_contra! t
    have b : v ∈ A := by
      rw [d.whole]
      exact (commonMem G).mpr ⟨d.cut ▸ mem_union_left A m,fun x p => (t x p).symm⟩
    exact disjoint_left.mp d.dj m b
  obtain ⟨x,q,n⟩ := l
  obtain ⟨y,w,e⟩ := mem_image.mp used
  refine ⟨x,q,_,shiftColour G pc a,stay G n (col x q),y,w,?_,?_⟩
  · exact fun u => diff (u.trans e)
  · simp [e]

omit [Fintype V] in
theorem missed (col : ∀ x ∈ Q, Reach G C A c x z i) (m : v ∈ C) (e : c v = i) :
    ∀ x ∈ Q, ¬ G.Adj x v :=
  fun x q b => (allowed G).mp (col x q).1 v m b e.symm

#print axioms shiftColour
#print axioms stay
#print axioms secondRestriction
#print axioms missed
end E628.Tight77
