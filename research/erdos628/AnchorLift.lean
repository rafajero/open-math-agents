import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!
# Raising a chromatic lower bound with two anchors

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
An independent lemma from work on Erdős 628. No claim of a full partition proof.

If every vertex of K sees one of a and b, and a subset I seeing both
requires k colors while K requires k+1, then adding a and b requires k+2.
This applies to arbitrary ambient graphs. Only the sets being colored are finite.
-/

namespace AnchorLift
open Finset
variable {V : Type*} {G : SimpleGraph V} {I K W : Finset V} {a b : V} {k : ℕ}

/-- Every proper coloring on the indicated vertices uses at least n colors. -/
def Needs (G : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  ∀ f : V → ℕ, (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) → n ≤ (S.image f).card

variable [DecidableEq V]

theorem liftBound (base : Needs G I k) (high : Needs G K (k + 1)) (sub : I ⊆ K)
    (both : ∀ v ∈ I, G.Adj a v ∧ G.Adj b v)
    (one : ∀ v ∈ K, G.Adj a v ∨ G.Adj b v) :
    Needs G (K ∪ {a,b}) (k + 2) := by
  intro f p
  have am : a ∈ K ∪ ({a,b} : Finset V) := by simp
  have bm : b ∈ K ∪ ({a,b} : Finset V) := by simp
  have inc : K ⊆ K ∪ ({a,b} : Finset V) := subset_union_left
  have bound := high f (fun u h v l => p u (inc h) v (inc l))
  by_cases e : f a = f b
  · have fresh : f a ∉ K.image f := by
      intro h
      obtain ⟨v,l,w⟩ := mem_image.mp h
      rcases one v l with t|t
      · exact p a am v (inc l) t w.symm
      exact p b bm v (inc l) t (w.trans e).symm
    have size := card_le_card (insert_subset (mem_image_of_mem f am) (image_mono f inc))
    rw [card_insert_of_notMem fresh] at size
    omega
  have iw := sub.trans inc
  have rem (x) (h : x ∈ K ∪ ({a,b} : Finset V)) (all : ∀ v ∈ I, G.Adj x v) :
      f x ∉ I.image f := by
    intro l
    obtain ⟨v,t,w⟩ := mem_image.mp l
    exact p x h v (iw t) (all v t) w.symm
  have na := rem a am fun v t => (both v t).1
  have nb := rem b bm fun v t => (both v t).2
  have size := card_le_card (insert_subset (mem_image_of_mem f am)
    (insert_subset (mem_image_of_mem f bm) (image_mono f iw)))
  rw [card_insert_of_notMem (by simp [e,na]),card_insert_of_notMem nb] at size
  have := base f (fun u h v l => p u (iw h) v (iw l))
  omega

end AnchorLift
