import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Prescribing one source in a pair of disjoint routes

Rafael Jerônimo de Lima e Silva and Codex, December 2026.

The two relations specify a three-layer directed graph. Given two disjoint
routes and a new source admitting a route, reservePair keeps two routes
while requiring the new source. If its connector was already used, the
source inherits that connector's terminal. Otherwise at most one old
route uses the proposed terminal. Injectivity is separate in each layer.
This is a routing lemma motivated by Loebl–Komlós–Sós. It does not prove
an embedding theorem on its own.
-/

namespace PrescribedSource
open Finset Function
variable {α β γ : Type} [DecidableEq α]
variable {R : α → β → Prop} {S : β → γ → Prop}
variable {C D : Finset α} {x : α} {y : β} {v : γ}

def Route (R : α → β → Prop) (S : β → γ → Prop) (a : α) (b : β) (c : γ) :=
  R a b ∧ S b c

def Packing {ι : Type} (R : α → β → Prop) (S : β → γ → Prop) (r : ι → α) :=
  ∃ f g, Injective f ∧ Injective g ∧ ∀ i, Route R S (r i) (f i) (g i)

theorem pairPack {x' : α} {y' : β} {v' : γ} (xx : x ≠ x') (yy : y ≠ y') (vv : v ≠ v')
    (first : Route R S x y v) (second : Route R S x' y' v') :
    Packing R S (fun z : ({x,x'} : Finset _) => z.val) := by
  let D : Finset (α) := {x,x'}
  let pick {δ : Type} (u w : δ) (z : D) := if z.val=x then u else w
  have inj {δ : Type} (u w : δ) (ne : u ≠ w) : Injective (pick u w) := by
    intro i j h
    have hi : i.val=x ∨ i.val=x' := by simpa only [D,mem_insert,mem_singleton] using i.property
    have hj : j.val=x ∨ j.val=x' := by simpa only [D,mem_insert,mem_singleton] using j.property
    apply Subtype.ext
    rcases hi with hi|hi <;> rcases hj with hj|hj <;>
      simp [pick,hi,hj,xx.symm,ne,ne.symm] at h ⊢
  refine ⟨pick y y',pick v v',inj _ _ yy,inj _ _ vv,?_⟩
  intro i
  have hi : i.val=x ∨ i.val=x' := by simpa only [mem_insert,mem_singleton] using i.property
  rcases hi with hi|hi
  · simpa [pick,hi] using first
  simpa [pick,hi,xx.symm] using second


theorem reservePair (dc : D ⊆ C) (size : 2 ≤ D.card)
    (pk : Packing R S (fun z : D => z.val)) (xc : x∈C) (offer : Route R S x y v) :
    ∃ B ⊆ C, B.card=2 ∧ Packing R S (fun z : B => z.val) ∧ x∈B := by
  obtain ⟨f,g,fi,gi,p⟩ := pk
  obtain ⟨i,im,j,jm,ne⟩ := one_lt_card.mp size
  have pair {δ : Type} (u : D → δ) (ui : Injective u) (w : δ) : ∃ z, w ≠ u z := by
    by_contra! h
    exact ne (congrArg Subtype.val (ui ((h ⟨i,im⟩).symm.trans (h ⟨j,jm⟩))))
  have donePair (z : D) (y : β) (v : γ) (o : Route R S x y v)
      (xx : x ≠ z.val) (yy : y ≠ f z) (vv : v ≠ g z) :
      ∃ B ⊆ C, B.card=2 ∧ Packing R S (fun w : B => w.val) ∧ x∈B :=
    ⟨{x,z.val},insert_subset xc (singleton_subset_iff.mpr (dc z.property)),by simp [xx],
      pairPack xx yy vv o (p z),by simp⟩
  by_cases old : x∈D
  · let u : D := ⟨x,old⟩
    obtain ⟨z,neq⟩ := pair Subtype.val Subtype.val_injective x
    have n : u ≠ z := fun e => neq (congrArg Subtype.val e)
    exact donePair z _ _ (p u) neq (fi.ne n) (gi.ne n)
  have diff (z : D) : x ≠ z.val := fun e => old (e.symm ▸ z.property)
  by_cases used : ∃ u, y=f u
  · obtain ⟨u,rfl⟩ := used
    obtain ⟨z,n⟩ := pair f fi (f u)
    have o : Route R S x (f u) (g u) := ⟨offer.1,(p u).2⟩
    exact donePair z _ _ o (diff z) n (gi.ne (fun h => n (congrArg f h)))
  obtain ⟨z,n⟩ := pair g gi v
  exact donePair z _ _ offer (diff z) (fun h => used ⟨z,h⟩) n

/-- Charge each column to its incident sources. A source weight plus
the number of sources sharing the column must be at most N.
The bound follows by double counting and the product bound at each column. -/
theorem weightedIncidences {α β : Type*} (A : Finset α) (Y : Finset β)
    (P : α → β → Prop) [∀ x, DecidablePred (P x)]
    (w : α → ℕ) (f : β → ℕ) (N : ℕ)
    (fee : ∀ x∈A, ∀ y∈Y, P x y → w x + (A.filter fun z => P z y).card ≤ N) :
    4*(∑ x∈A, w x * ∑ y∈Y.filter (P x), f y) ≤ N^2*(∑ y∈Y, f y) := by
  simp_rw [Finset.mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y m
  let U := A.filter fun z => P z y
  rw [← sum_filter,← Finset.mul_sum,← Finset.sum_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  change 4*(∑ x∈U, w x) ≤ N^2
  by_cases ne : U.Nonempty
  · obtain ⟨x,h⟩ := ne
    have small : U.card ≤ N :=
      (Nat.le_add_left ..).trans (fee x (mem_filter.mp h).1 y m (mem_filter.mp h).2)
    have b : (∑ x∈U, w x) ≤ ∑ _x∈U, (N-U.card) := by
      apply sum_le_sum
      intro z t
      exact Nat.le_sub_of_add_le (fee z (mem_filter.mp t).1 y m (mem_filter.mp t).2)
    rw [sum_const,smul_eq_mul] at b
    refine (Nat.mul_le_mul_left _ b).trans ?_
    rw [← mul_assoc]
    simpa only [Nat.add_sub_of_le small] using four_mul_le_sq_add U.card (N-U.card)
  simp [not_nonempty_iff_eq_empty.mp ne]

end PrescribedSource
