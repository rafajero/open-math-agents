import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.SDiff

/-!
# A necessary condition for extending a graph coloring with one extra color

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
This file gives a self-contained version of a coloring lemma from work on
Erdős problem 628. It makes no claim about the full partition conjecture.

Fix a proper coloring of F with a finite palette P. Suppose the remaining
vertices in L are covered by two independent sets. Mark a remaining vertex
when its neighbors in F use every color of P. If the coloring cannot extend
to L with one fresh color, some alternating odd walk joins two marked
vertices. The walk may repeat vertices. Only necessity is asserted.

The ambient graph may be infinite. Only L and F are finite.
-/

namespace PaletteBridge

open Finset

variable {V : Type*} {G : SimpleGraph V} {L F A B : Finset V}
  {f : V → ℕ} {P : Finset ℕ} {M : V → Prop}

/-- A proper coloring with the allowed palette on the indicated vertex set. -/
def Paint (G : SimpleGraph V) (F : Finset V) (f : V → ℕ) (P : Finset ℕ) :=
  (∀ x ∈ F, f x ∈ P) ∧ (∀ x ∈ F, ∀ y ∈ F, G.Adj x y → f x ≠ f y)

def Stable (G : SimpleGraph V) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

def SeesPalette (G : SimpleGraph V) (F : Finset V) (f : V → ℕ) (P : Finset ℕ) (d : V) :=
  ∀ c ∈ P, ∃ i ∈ F, G.Adj d i ∧ f i = c

/-- Even alternating walks starting at marked vertices of A. -/
inductive Reach (G : SimpleGraph V) (A B : Finset V) (M : V → Prop) : V → Prop where
  | start (a : V) (u : a ∈ A) (m : M a) : Reach G A B M a
  | step (a b c : V) (r : Reach G A B M a) (s : b ∈ B)
      (t : c ∈ A) (e : G.Adj a b) (k : G.Adj b c) : Reach G A B M c

/-- An odd alternating walk from a marked vertex of A to a marked vertex of B. -/
def Bridge (G : SimpleGraph V) (A B : Finset V) (M : V → Prop) :=
  ∃ a ∈ A, ∃ b ∈ B, Reach G A B M a ∧ G.Adj a b ∧ M b

variable [DecidableEq V]

/-- Orient each component so that the first independent set contains all marks. -/
theorem separate (sa : Stable G A) (sb : Stable G B) (no : ¬ Bridge G A B M) :
    ∃ X Y : Finset V, Stable G X ∧ Stable G Y ∧ A ∪ B ⊆ X ∪ Y ∧ ∀ y ∈ Y, ¬ M y := by
  classical
  let l := Reach G A B M
  let r := fun b => ∃ a ∈ A, l a ∧ G.Adj a b
  have edge (a) (ha : a ∈ A) (b) (hb : b ∈ B) (e : G.Adj a b) : l a ↔ r b :=
    ⟨fun w => ⟨a,ha,w,e⟩,fun ⟨c,_,w,k⟩ => .step c b a w hb ha k e.symm⟩
  let X := A.filter l ∪ B.filter (fun b => ¬ r b)
  let Y := A.filter (fun a => ¬ l a) ∪ B.filter r
  refine ⟨X,Y,?_,?_,?_,?_⟩
  · intro a h b k e
    simp only [X,mem_union,mem_filter] at h k
    rcases h with ⟨i,p⟩|⟨i,p⟩ <;> rcases k with ⟨j,q⟩|⟨j,q⟩
    · exact sa a i b j e
    · exact q ((edge a i b j e).mp p)
    · exact p ((edge b j a i e.symm).mp q)
    exact sb a i b j e
  · intro a h b k e
    simp only [Y,mem_union,mem_filter] at h k
    rcases h with ⟨i,p⟩|⟨i,p⟩ <;> rcases k with ⟨j,q⟩|⟨j,q⟩
    · exact sa a i b j e
    · exact p ((edge a i b j e).mpr q)
    · exact q ((edge b j a i e.symm).mpr p)
    exact sb a i b j e
  · intro a h
    simp only [X,Y,mem_union,mem_filter]
    rcases mem_union.mp h with i|i
    · by_cases p : l a
      · exact .inl (.inl ⟨i,p⟩)
      exact .inr (.inl ⟨i,p⟩)
    by_cases p : r a
    · exact .inr (.inr ⟨i,p⟩)
    exact .inl (.inr ⟨i,p⟩)
  intro y h mark
  simp only [Y,mem_union,mem_filter] at h
  rcases h with ⟨i,p⟩|⟨i,a,j,w,k⟩
  · exact p (.start y i mark)
  exact no ⟨a,j,y,i,w,k,mark⟩

/-- Failure of extension while preserving every prescribed color forces a bridge. -/
theorem paletteBridge (_fl : F ⊆ L) (h : Paint G F f P) {c : ℕ} (fresh : c ∉ P)
    (fail : ¬ ∃ g, Paint G L g (insert c P) ∧ ∀ w ∈ F, g w = f w)
    (sa : Stable G A) (sb : Stable G B) (cov : L \ F = A ∪ B) :
    Bridge G A B (SeesPalette G F f P) := by
  classical
  by_contra neg
  obtain ⟨X,Y,sx,sy,cover,unmarked⟩ := separate sa sb neg
  let R := (L \ F) \ X
  have ry : R ⊆ Y := by
    intro i m
    obtain ⟨j,k⟩ := mem_sdiff.mp m
    exact (mem_union.mp (cover (cov ▸ j))).resolve_left k
  have available (i : V) (m : i ∈ R) :
      ∃ k ∈ P, ∀ w ∈ F, G.Adj i w → f w ≠ k := by
    by_contra bad
    apply unmarked i (ry m)
    intro k p
    by_contra absent
    exact bad ⟨k,p,fun w j e eq => absent ⟨w,j,e,eq⟩⟩
  let g (i : V) := if i ∈ F then f i else if m : i ∈ R then (available i m).choose else c
  have keep (i) (m : i ∈ F) : g i = f i := if_pos m
  have old (i) (m : i ∈ R) : g i ∈ P ∧ ∀ w ∈ F, G.Adj i w → f w ≠ g i := by
    have nf := (mem_sdiff.mp (mem_sdiff.mp m).1).2
    simp only [g,if_neg nf,dif_pos m]
    exact (available i m).choose_spec
  have splitSide (i) (m : i ∈ L) : i ∈ F ∨ i ∈ R ∨ i ∈ X ∧ g i = c := by
    by_cases j : i ∈ F
    · exact .inl j
    by_cases n : i ∈ R
    · exact .inr (.inl n)
    have ix : i ∈ X := by
      by_contra k
      exact n (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,j⟩,k⟩)
    exact .inr (.inr ⟨ix,by simp only [g,if_neg j,dif_neg n]⟩)
  have base (i) (m : i ∈ F) : g i ∈ P := (keep i m).symm ▸ h.1 i m
  have diff (i) (m : i ∈ F) (j) (n : j ∈ R) (e : G.Adj i j) : g i ≠ g j := by
    rw [keep i m]
    exact (old j n).2 i m e.symm
  have extra (i) (p : g i ∈ P) (j) (q : g j = c) : g i ≠ g j :=
    fun eq => fresh ((eq.trans q) ▸ p)
  apply fail
  refine ⟨g,⟨?_,?_⟩,keep⟩
  · intro i m
    rcases splitSide i m with a|b|⟨_,d⟩
    · exact mem_insert_of_mem (base _ a)
    · exact mem_insert_of_mem (old _ b).1
    exact mem_insert.mpr (.inl d)
  intro i m j n e
  rcases splitSide i m with a|a|⟨a,p⟩ <;> rcases splitSide j n with b|b|⟨b,q⟩
  · rw [keep i a,keep j b]
    exact h.2 i a j b e
  · exact diff i a j b e
  · exact extra i (base _ a) j q
  · exact (diff j b i a e.symm).symm
  · exact (sy i (ry a) j (ry b) e).elim
  · exact extra i (old i a).1 j q
  · exact (extra j (base _ b) i p).symm
  · exact (extra j (old j b).1 i p).symm
  exact (sx i a j b e).elim

end PaletteBridge
