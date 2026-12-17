import SharedPaint
import FaceFan
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76 E628.Cross E628.EdgeHull E628.ShortSide E628.Escape
variable (d : Frame G W Q A C)
include d

theorem rankAway (q : x ∈ Q) (s : D ⊆ C) (st : Stable G D)
    (a : ∀ v ∈ D, ¬ G.Adj x v) : 5 ≤ rk G ((C ∪ A) \ D) := by
  have l := runion G (Q.erase x) (insert x (W \ Q))
  have co : Q.erase x ∪ insert x (W \ Q) = W := by
    rw [union_insert,insert_union_distrib]; simp [q,d.tri.1]
  have cl : G.IsClique (↑(Q.erase x) : Set V) :=
    fun ⦃u⦄ i ⦃v⦄ j => d.tri.2.1 (mem_erase.mp i).2 (mem_erase.mp j).2
  rw [co,clRank G cl,card_erase_of_mem q,d.tri.2.2,d.rank,← d.cut] at l
  have h := runion G (insert x D) ((C ∪ A) \ D)
  rw [insert_union,union_sdiff_of_subset (s.trans subset_union_left)] at h
  have c : rk G (insert x D) ≤ 1 := by
    apply stableLow
    intro y p v r e
    rcases mem_insert.mp p with rfl|t <;> rcases mem_insert.mp r with rfl|u
    · exact e.ne rfl
    · exact a v u e
    · exact a y t e.symm
    · exact st y t v u e
  omega

theorem faceTest (q : x ∈ Q) (m : z ∈ A) :
    (∃ c : V → Fin 5, TihanySeparator.Proper G (W \ insert z (Q.erase x)) c) ↔
      ∃ D, Slot G C (C ∪ A) {x} z D := by
  rw [commonPaint G (singleton_nonempty x) d.st d.dj m]
  constructor
  · rintro ⟨c,p⟩
    have s : C ⊆ W \ insert z (Q.erase x) := by
      rw [faceSet G d q m]
      exact fun _ b => mem_insert_of_mem (mem_union_left _ b)
    have pc := TihanySeparator.restrict G p s
    refine ⟨c,c x,pc,?_⟩
    intro v h
    rw [mem_singleton.mp h]
    exact (transfer G d pc q m).mp ⟨c,p,fun _ _ => rfl,rfl⟩
  · rintro ⟨c,i,p,r⟩
    obtain ⟨g,t,_⟩ := (transfer G d p q m).mpr (r x (mem_singleton_self _))
    exact ⟨g,t⟩

theorem lowFour (l : rk G (W \ Q) ≤ 5) (m : z ∈ A)
    (b : Slot G C (C ∪ A) S z D) : rk G ((C ∪ A).erase z \ D) = 4 := by
  have a : C ⊆ ((C ∪ A).erase z \ D) ∪ D := by
    intro v t
    by_cases h : v ∈ D
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun e => disjoint_left.mp d.dj t (e.symm ▸ m),mem_union_left _ t⟩,h⟩)
  have hi := (rmono G a).trans (runion G _ _)
  rw [coreRank G d l] at hi
  have := stableLow G b.2.1
  have := b.2.2.2
  omega

#print axioms rankAway
#print axioms faceTest
#print axioms lowFour
end E628.Trans78
