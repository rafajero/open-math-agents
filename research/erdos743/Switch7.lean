import Rematch
/- E743 P7. Exchange two leaves at a common parent, allowing their marks
to follow them. The actual residual row does not have to move. -/
namespace E743.Slide
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
   {N : I → V → Finset V} {i j d : I} {y w z : V}

/-- Moving marks at y to a globally vacant w preserves injectivity, provided
all marks at y are in the swapped rows. The auxiliary has no mark. -/
theorem transport (P : I → V → Prop) (free : ∀ k, ¬ P k w)
    (only : ∀ k, P k y → k = i ∨ k = j)
    (unique : ∀ k l a, P k a → P l a → k = l) :
    ∀ k l a, P k (perm j i y w k a) → P l (perm j i y w l a) → k = l := by
  intro k l a
  by_cases eq : a = y
  · subst a
    unfold perm
    split <;> split <;> simp [free]
    all_goals grind
  by_cases b : a = w
  · subst a
    unfold perm
    split <;> split <;> simp [free]
    all_goals grind
  unfold perm
  split <;> split <;> simp [Equiv.swap_apply_of_ne_of_ne eq b]
  all_goals exact unique k l a

/-- The P6 Move hypothesis is used only for edge geometry, with empty
dummy marks. Here j can have other edges away from both tips. -/
theorem unlock (h : Move N (fun _ _ => False) j i y w z)
    (P : I → V → Prop) (free : ∀ k, ¬ P k w)
    (di : d ≠ i) (dj : d ≠ j) :
    (∀ u v, u ≠ v → ∃! k, u ∈ nextN N j i y w k v) ∧
    Pay (nextN N j i y w) (fun k a => P k (perm j i y w k a)) y d 1 ∧
    nextN N j i y w d = N d := by
  refine ⟨fun u v e => h.owner u v e, ⟨{j},?_,?_⟩,?_⟩
  · simp [perm,free]
  · simp [degree,perm,h.unit,dj]
  · funext a
    simp [nextN,perm,di,dj]
end E743.Slide

namespace E743.Split
open scoped Classical
variable {I V : Type} [DecidableEq V] {N : I → V → Finset V}
  {P : I → V → Prop} {a b : V}
open Finset
def change (S : I → Prop) [DecidablePred S] (a b : V) (i : I) : Equiv.Perm V :=
  if S i then Equiv.swap a b else Equiv.refl _
def moved (N : I → V → Finset V) (S : I → Prop) [DecidablePred S] (a b : V)
    (i : I) (x : V) := (N i (change S a b i x)).image (change S a b i)

/-- Transport along any union of components. The donor at a moves to b.
A mobile leaf at b in an unchanged row pays the unit. -/
theorem separate [DecidableEq I] (S : I → Prop) [DecidablePred S] (d j : I)
    (hd : S d) (hj : ¬ S j) (leaf : (N j b).card = 1) (free : ¬ P j b)
    (tip : (E743.Slide.mobile N P d a).Nonempty) :
    let Q := fun i x => P i (change S a b i x)
    let G := moved N S a b
    (E743.Slide.mobile G Q d b).Nonempty ∧ E743.Slide.Pay G Q b d 1 := by
  dsimp only
  have ne : d ≠ j := by rintro rfl; contradiction
  obtain ⟨z,h⟩ := tip
  rw [E743.Slide.mobile,mem_filter] at h
  refine ⟨⟨Equiv.swap a b z,?_⟩,⟨{j},?_,?_⟩⟩
  · rw [E743.Slide.mobile,mem_filter]
    constructor
    · simp only [moved,change,if_pos hd,Equiv.swap_apply_right]
      exact mem_image_of_mem _ h.1
    · rw [moved,card_image_of_injective _ (change S a b d).injective]
      simpa [change,hd] using h.2
  · simpa [change,hj] using free
  · simp [moved,change,hj,leaf,ne]
end E743.Split

/-
E743 P7 addendum. Written argument and two independently checked examples.
Index rows from 0 (the residual). The JSON pairs below consist of edge lists
and marks. For each nonunit row, add a leaf at its mark to recover the
original. All originals have two short leaves and a third arm, so the
alternate path construction of Rematch.lean works. The examples only
refute universal repair by re-marking and residual slides with fixed pruning.

K13 (minimum by Rematch.lean, including the written forest argument).
[[[[0, 1]], [[2, 3], [2, 4]], [[7, 8], [8, 9], [8, 11]], [[1, 6], [1, 8], [3, 6], [4, 6]], [[2, 8], [2, 11], [3, 8], [8, 12], [10, 11]], [[0, 6], [0, 12], [3, 9], [6, 10], [6, 11], [9, 12]], [[0, 4], [0, 10], [2, 6], [2, 10], [4, 11], [6, 9], [6, 12]], [[1, 12], [3, 4], [3, 10], [4, 12], [5, 7], [5, 9], [5, 11], [7, 10]], [[0, 5], [0, 11], [1, 9], [1, 11], [3, 7], [4, 7], [4, 10], [7, 12], [9, 10]], [[0, 7], [0, 8], [1, 7], [1, 10], [2, 9], [2, 12], [3, 5], [4, 5], [5, 8], [10, 12]], [[0, 2], [0, 3], [1, 4], [1, 5], [2, 7], [3, 11], [4, 9], [5, 10], [5, 12], [6, 7], [9, 11]], [[0, 9], [1, 2], [1, 3], [2, 5], [3, 12], [4, 8], [5, 6], [6, 8], [7, 9], [7, 11], [8, 10], [11, 12]]], [null, 2, 7, 8, 10, 3, 11, 1, 5, 9, 6, 0]]
Only row 2 has nonsingleton mark orbit {7,9,11}. Both alternatives are
occupied by forced marks. For all rows put A = parents of mobile leaves
outside row 0, F = mobile leaves outside row 0. A={2,5,6,7,8},
F={3,4,9,10,11,12}. They are disjoint and avoid 0,1. All A and 0,1 are
marked. No mobile parent has unprotected degree two in its own row.
Payable sums are 0,2,3,4,5,6,7,8,10. Neither 1 nor 11. No slide.
Swap tips 7 and 12 at parent 8 in rows 2,4, moving the mark to 12.
Now use donor row 8 at 7 with leaf 3 and select row 4. This changes
only two old edge owners in the preparatory step, the least possible.

K15
[[[[0, 1]], [[2, 3], [2, 4]], [[4, 6], [6, 12], [6, 13]], [[3, 10], [6, 10], [6, 11], [10, 13]], [[1, 4], [1, 12], [4, 5], [5, 11], [5, 14]], [[0, 9], [0, 14], [3, 9], [4, 8], [8, 14], [9, 13]], [[0, 3], [0, 7], [2, 5], [2, 11], [2, 13], [3, 12], [5, 12]], [[1, 5], [1, 11], [4, 10], [5, 8], [7, 10], [7, 14], [10, 12], [11, 14]], [[0, 2], [0, 11], [1, 13], [2, 9], [3, 11], [3, 14], [4, 9], [9, 12], [13, 14]], [[0, 5], [0, 6], [4, 13], [4, 14], [5, 7], [6, 14], [7, 9], [8, 11], [8, 12], [8, 13]], [[0, 8], [0, 10], [1, 10], [1, 14], [3, 7], [4, 7], [6, 9], [7, 11], [8, 9], [11, 12], [12, 14]], [[0, 12], [0, 13], [1, 2], [1, 7], [2, 10], [3, 8], [3, 13], [5, 6], [6, 8], [7, 12], [10, 11], [10, 14]], [[1, 8], [1, 9], [2, 7], [2, 8], [3, 4], [3, 6], [4, 12], [5, 10], [5, 13], [6, 7], [9, 11], [9, 14], [12, 13]], [[0, 4], [1, 3], [1, 6], [2, 6], [2, 12], [2, 14], [3, 5], [4, 11], [5, 9], [7, 8], [7, 13], [8, 10], [9, 10], [11, 13]]], [null, 2, 13, 11, 12, 4, 7, 8, 1, 9, 6, 5, 10, 0]]
Only row 2 has nonsingleton orbit {4,12,13}, with 13 forced by the
others. Here A={2,5,6,7,8,9,10}, F={3,4,11,12,13,14}. Payment set
0 and 2 through 12, excluding 1 and 13. No slide. Instead transpose
9,11 in rows 7 and 12. Then use donor 12 at 11 with leaf 9, select
row 4. All marks stay fixed.

General principle. For p,w join the owners of pv and wv for each
v outside the pair. If both p,w are marked, also join their holders.
Swapping p,w on a union of components preserves the edge partition
(each pair of edges is swapped together or fixed) and distinct marks.
If d has a mobile leaf at p and j has w as mobile leaf, include r on
both sides as applicable. A component separating d from j gives a unit
payment by separate. Thus universal failure forces these rows together.
When w is free, d must also be connected to the holder of p, since
moving d without that holder gives full payment at w. This uses the
special unit and full payments, not a universal strict Hall descent.
-/
