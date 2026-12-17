import TightImages
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
def part (J : Finset (Finset V)) (Q : Finset V) (g : V → ℕ) (r : V) :=
  ((J.biUnion id) \ Q).filter fun x => g x = g r

omit [Fintype V] in
theorem inPart : x ∈ part J Q g r ↔ (∃ T ∈ J, x ∈ T) ∧ x ∉ Q ∧ g x = g r := by
  simp [part,and_assoc]

variable (w : Witness G W Q B g)
include w
theorem partStable (s : ∀ T ∈ J, T ⊆ W) (m : r ∈ B) :
    Stable G (insert r (part J Q g r)) := by
  have a (x) (j : x ∈ insert r (part J Q g r)) : x ∈ W \ Q ∧ g x = g r := by
    rcases mem_insert.mp j with e|k
    · subst x;exact ⟨((commonMem G).mp (w.inside m)).1,rfl⟩
    obtain ⟨⟨T,t,u⟩,v,e⟩ := inPart.mp k
    exact ⟨mem_sdiff.mpr ⟨s T t u,v⟩,e⟩
  exact fun x i y j e => w.proper _ (a x i).1 _ (a y j).1 e ((a x i).2.trans (a y j).2.symm)

theorem partition (s : ∀ T ∈ J, T ⊆ W) (anchor : ∀ T ∈ J, h ∈ common G W T)
    (xv : x ∈ (J.biUnion id) \ Q) :
    ∃! r, r ∈ B.erase h ∧ x ∈ part J Q g r := by
  obtain ⟨a,b⟩ := mem_sdiff.mp xv
  obtain ⟨T,t,j⟩ := mem_biUnion.mp a
  have u : x ∈ W \ Q := mem_sdiff.mpr ⟨s T t j,b⟩
  obtain ⟨r,⟨m,e⟩,k⟩ := seen G w u
  have n : r ≠ h := by
    intro eq
    subst r
    exact pairMiss G w m u e (((commonMem G).mp (anchor T t)).2 x j)
  refine ⟨r,⟨mem_erase.mpr ⟨n,m⟩,inPart.mpr ⟨⟨T,t,j⟩,b,e.symm⟩⟩,?_⟩
  exact fun y l => k y ⟨(mem_erase.mp l.1).2,(inPart.mp l.2).2.2.symm⟩

theorem partZero (s : T ⊆ W) (m : r ∈ B) (a : r ∈ common G W T) :
    Disjoint T (part J Q g r) := by
  apply disjoint_left.mpr
  intro x j l
  obtain ⟨_,n,e⟩ := inPart.mp l
  exact pairMiss G w m (mem_sdiff.mpr ⟨s j,n⟩) e.symm (((commonMem G).mp a).2 x j)

theorem partOne (t : T ∈ J) (s : T ⊆ W) (l : G.IsClique (T : Set V))
    (eq : (T \ Q).card = (B \ common G W T).card) (m : r ∈ B) (a : r ∉ common G W T) :
    ∃! x, x ∈ T ∧ x ∈ part J Q g r := by
  obtain ⟨x,⟨u,e⟩,k⟩ := partner G w s l eq (mem_sdiff.mpr ⟨m,a⟩)
  obtain ⟨j,n⟩ := mem_sdiff.mp u
  exact ⟨x,⟨j,inPart.mpr ⟨⟨T,t,j⟩,n,e⟩⟩,fun y z =>
    k y ⟨mem_sdiff.mpr ⟨z.1,(inPart.mp z.2).2.1⟩,(inPart.mp z.2).2.2⟩⟩

#print axioms inPart
#print axioms partStable
#print axioms partition
#print axioms partZero
#print axioms partOne
end E628.Tight77
