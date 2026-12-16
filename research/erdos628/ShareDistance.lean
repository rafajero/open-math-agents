import SieveHall
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P66. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Shared
open Finset E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

/-- The same simultaneous choices are used for all distances.
In particular the intersection is at most 2, 3 or 4 according as
the two distinct triangles share 0, 1 or 2 vertices. -/
theorem meet (sys : System G W 5 3 P F) (t : Target G W 3 T) (u' : Target G W 3 U) :
    (F T ∩ F U).card ≤ (T ∩ U).card + 2 := by
  have d := (Sync.simultaneous G sys t u').2
  have f := card_sdiff_add_card_inter (F T) (F U)
  have e := card_sdiff_add_card_inter U T
  rw [inter_comm U T] at e
  rw [sys.count T t] at f
  rw [u'.2.2] at e
  omega

theorem overlap (sys : System G W 5 3 P F) (t : Target G W 3 T) (u' : Target G W 3 U)
    (ne : T ≠ U) (n : A.card = 4) (l : A ⊆ F T) (r : A ⊆ F U) :
    (F T ∩ F U) = A ∧ (T ∩ U).card = 2 ∧
    (F T \ F U).card = 1 ∧ (F U \ F T).card = 1 := by
  have i := subset_inter l r
  have m := card_le_card i
  have d := meet G sys t u'
  have small : (T ∩ U).card < 3 := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le inter_subset_left (t.2.2.trans_le h)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (u'.2.2.trans_le h)))
  have f := card_sdiff_add_card_inter (F T) (F U)
  have g := card_sdiff_add_card_inter (F U) (F T)
  rw [inter_comm (F U)] at g
  rw [sys.count T t] at f
  rw [sys.count U u'] at g
  exact ⟨(eq_of_subset_of_card_le i (by omega)).symm,by omega,by omega,by omega⟩

theorem reverseMem (a : A ⊆ common G W T) (tw : T ⊆ W) : T ⊆ common G W A := by
  intro x i
  have ad : ∀ z ∈ A, G.Adj x z := fun z j => (((commonMem G).mp (a j)).2 x i).symm
  exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨tw i,fun h => (ad x h).ne rfl⟩,ad⟩

/-- A bound for every subset of one chosen transversal, not just a
comparison with the other chosen transversals. -/
theorem traceCost (sys : System G W 5 3 P F) (t : Target G W 3 T) (a : A ⊆ F T) :
    rk G (common G W A \ T) + A.card ≤ 5 := by
  let X := common G W A \ T
  have sub : X ⊆ W \ T := fun _ i => mem_sdiff.mpr
    ⟨(mem_sdiff.mp ((commonMem G).mp (mem_sdiff.mp i).1).1).1,(mem_sdiff.mp i).2⟩
  have aw : A ⊆ W \ T := fun _ i => ((commonMem G).mp (sys.inside T t (a i))).1
  have di : Disjoint (X.image (P T)) (A.image (P T)) := by
    apply disjoint_left.mpr
    intro c i j
    obtain ⟨p,pi,rfl⟩ := mem_image.mp i
    obtain ⟨q,qj,e⟩ := mem_image.mp j
    exact sys.proper _ t p (sub pi) q (aw qj)
      (((commonMem G).mp (mem_sdiff.mp pi).1).2 q qj) e.symm
  have low : rk G X ≤ (X.image (P T)).card :=
    TihanyCompression.lower G (c:=P T) (fun p i q j => sys.proper _ t p (sub i) q (sub j))
  have lim := card_le_card (union_subset (image_subset_image (f:=P T) sub) (image_subset_image aw))
  have inj : Set.InjOn (P T) (A : Set V) := fun _ i _ j => Sync.inject G sys t (a i) (a j)
  rw [card_union_of_disjoint di,card_image_of_injOn inj,sys.size _ t] at lim
  exact (Nat.add_le_add_right low _).trans lim

theorem outside (sys : System G W 5 3 P F) (t : Target G W 3 T)
    (a : A ⊆ F T) (n : A.card = 4) : Stable G (common G W A \ T) := by
  let X := common G W A \ T
  have c := traceCost G sys t a
  intro p hp q hq e
  have sub : ({p,q} : Finset V) ⊆ X := insert_subset hp (singleton_subset_iff.mpr hq)
  have cl : G.IsClique (↑({p,q} : Finset V) : Set V) := by
    intro i hi j hj ne
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact (ne rfl).elim | exact e | exact e.symm
  have l := rmono G sub
  rw [clRank G cl,card_pair e.ne] at l
  change 2 ≤ rk G (common G W A \ T) at l
  omega

#print axioms meet
#print axioms overlap
#print axioms reverseMem
#print axioms traceCost
#print axioms outside
end E628.Shared
