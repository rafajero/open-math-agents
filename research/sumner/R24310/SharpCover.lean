import Frontier

open Finset

namespace SumnerLowDegree.Frontier
open Degrees

/-!
The degree-two source-centroid argument of R24309 chose the image of `z` first,
and then selected at most six predecessors to cover the remaining eligible roots.
With `N = n - 1`, the latter set has at most `2*N - 1 - m` vertices after `m`
images have been used on the `z` side. The greedy bound below preserves one extra
position at every removal. The same written gluing argument, with `k = 5` and
`h = 6`, now gives the result from `n = 52` under the original smaller-order
induction and the original requirement of an outgoing arc at `z`. Reversing all
arcs gives the sink-centroid case. The three lemmas certify the covering and
budget steps. The full application to an oriented tree still uses the written
argument in R24309.
-/

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- The greedy covering step removes its chosen vertex as well as all its successors. -/
theorem innerSharp (T : Tour R) (G : Finset V) (h : ℕ) :
    ∃ C ⊆ G, C.card ≤ h ∧ ∃ L ⊆ G,
      (L = ∅ ∨ 2^h*(L.card+1) ≤ G.card+1) ∧
      ∀ z ∈ G, z ∉ L → z ∉ C → ∃ r ∈ C, R r z := by
  induction h generalizing G with
  | zero =>
    exact ⟨∅, empty_subset _, by simp, G, Subset.rfl, Or.inr (by simp),
      fun z hz free => (free hz).elim⟩
  | succ h ih =>
    rcases eq_empty_or_nonempty G with e | nonempty
    · subst G
      exact ⟨∅, Subset.rfl, by simp, ∅, Subset.rfl, Or.inl rfl, by simp⟩
    obtain ⟨r, hr, best⟩ := exists_max_image G (fun x => (out R G x).card) nonempty
    have many : G.card ≤ 2*(out R G r).card+1 := by
      apply le_trans _ (Terminal.low R T G _)
      exact card_le_card fun x hx => mem_filter.mpr ⟨hx, best x hx⟩
    have split := Degrees.split R T hr
    have sub : inc R G r ⊆ G := filter_subset _ _
    obtain ⟨C, hc, size, L, hl, bound, hit⟩ := ih (inc R G r)
    refine ⟨insert r C, insert_subset hr (hc.trans sub),
      by have := card_insert_le r C; omega, L, hl.trans sub, ?_, ?_⟩
    · rcases bound with empty | bound
      · exact Or.inl empty
      · apply Or.inr
        rw [pow_succ', Nat.mul_assoc]
        omega
    · intro z hz free no
      by_cases arc : R r z
      · exact ⟨r, mem_insert_self _ _, arc⟩
      have ne : z ≠ r := fun eq => no (mem_insert.mpr (Or.inl eq))
      obtain ⟨x, hx, xz⟩ := hit z (mem_filter.mpr ⟨hz, (T.2 _ _ ne).mpr arc⟩)
        free (fun a => no (mem_insert_of_mem a))
      exact ⟨x, mem_insert_of_mem hx, xz⟩

/-- The degree-two centroid budget using the sharper six-step covering bound. -/
theorem fiveSharp (N m a loss rest : ℕ) (big : 51 ≤ N)
    (half : m = (N-1)/2) (size : a+m+1=N)
    (avg : 2*5*loss+5 ≤ 2*(2*N)+5*5)
    (inner : rest=0 ∨ 64*(rest+1) ≤ 2*N-m) :
    1+m+loss+6+rest+(2*a-2) ≤ 2*N := by
  rcases inner with zero | bound <;> omega

/-- The existing five-candidate choice has enough room at the lower cutoff. -/
theorem candidatesSharp (N m j : ℕ) (big : 51 ≤ N)
    (half : m = (N-1)/2) (branch : 1 ≤ j) (sub : j ≤ m) :
    let b := max j (2*j-2)
    let f := max (m-j) (2*(m-j)-2)
    (f=0 ∧ 5 ≤ 2*N-2*b+1) ∨ 2*f+9 ≤ 2*N-2*b+1 := by
  dsimp
  omega

#print axioms innerSharp
#print axioms fiveSharp
#print axioms candidatesSharp
end SumnerLowDegree.Frontier
