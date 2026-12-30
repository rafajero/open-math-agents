import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring

/-!
Erdős 743, RC12. Companion to the written proof for the step of @kumagi.
Rafael Jerônimo de Lima e Silva with OpenAI Codex.
-/
namespace ForkCuts
open Finset
variable {V : Type*} [DecidableEq V]

theorem exchange (pool top cut rays : Finset V)
    (h : Disjoint pool top) (hc : cut ⊆ pool) (hr : rays ⊆ top) :
    Disjoint ((pool \ cut) ∪ rays) ((top \ rays) ∪ cut) ∧
    ((pool \ cut) ∪ rays) ∪ ((top \ rays) ∪ cut) = pool ∪ top := by
  constructor
  · rw [disjoint_left]
    intro x hx hy
    simp only [mem_union, mem_sdiff] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact disjoint_left.mp h hx.1 hy.1
    · exact hx.2 hy
    · exact hy.2 hx
    · exact disjoint_left.mp h (hc hy) (hr hx)
  · ext x
    simp only [mem_union, mem_sdiff]
    by_cases a : x ∈ cut
    · simp [a, hc a]
    by_cases b : x ∈ rays
    · simp [b, hr b]
    simp [a,b]

theorem parity (n old lower top moved : ℕ)
    (degree : old + 1 = n) (balance : lower + top = n)
    (loss : lower + 2*moved = old) : top = 2*moved + 1 := by omega

theorem separation (evenSites oldOdd flex : Finset V) (c : V) (k u : ℕ)
    (big : u + 8 ≤ k) (targets : 2*k ≤ evenSites.card)
    (small : oldOdd.card ≤ k+4+u) (pair : flex.card ≤ 2)
    (stable : ∀ x ∈ evenSites, x ≠ c → x ∉ oldOdd → x ∉ flex →
      ∃ d : ℕ, 2 = 2*d + 1) : False := by
  have sub : evenSites ⊆ insert c (oldOdd ∪ flex) := by
    intro x hx
    by_contra h
    simp only [mem_insert, mem_union, not_or] at h
    obtain ⟨d,hd⟩ := stable x hx h.1 h.2.1 h.2.2
    omega
  have h1 := card_le_card sub
  have h2 := card_insert_le c (oldOdd ∪ flex)
  have h3 := card_union_le oldOdd flex
  omega

theorem indices (L m i s : ℕ)
    (shift : s = 2*L + 2*(L/3)) (lo : 4+2*(L/3) ≤ i)
    (hi : i ≤ s) (space : 3*s+2 ≤ m) :
    s < 4*i+1 ∧ 4*s+1 < 2*m-2*i-1 ∧ 2*m-2*i-1 < 2*m ∧
    6*i+3 ≤ 2*m ∧ s < m-i/2-1 ∧ 2*i+2 ≤ m := by omega

theorem contacts (i m : ℕ) (lo : 4 ≤ i) (hi : 3*i+2 ≤ m)
    (even : i % 2 = 0) :
    (2*m-2*i-1)+(i-1) = 2*(m-i/2-1) ∧
    (2*m-2*i-1)+(i-2)+1 = 2*(m-i/2-1) ∧
    2*(m-1-(m-i/2-1))+1 = i+1 ∧
    i+(3*i+1) = 4*i+1 ∧ 2*m+i-(3*i+1) = 2*m-2*i-1 := by omega

theorem orderBound (L s m : ℕ) (shift : s = 2*L + 2*(L/3))
    (space : 8*L+2 ≤ m) : 3*s+2 ≤ m := by omega

theorem shortTip (r t m : ℕ) (q : 0 < t)
    (cover : t ≤ 2*r) (large : 2*r+1 ≤ m) :
    m-1-2*r ≤ m-1-t ∧ m-1-t < m-1 ∧
    (r < t → 2 ≤ 2*(t-r) ∧ 2*(t-r) ≤ 2*r) ∧
    (t < r → 3 ≤ 2*(r-t)+1 ∧ 2*(r-t)+1 ≤ 2*r) := by omega

omit [DecidableEq V] in
/-- Even with arbitrary rewrites of l paths, parity requires many exceptions. -/
theorem rewrites (k u e l : ℕ) (marked exceptions : Finset V)
    (small : exceptions.card ≤ k + 4 + u + e + 3 + 2*l)
    (many : 2*k ≤ marked.card) (necessary : marked ⊆ exceptions) :
    k ≤ 7 + u + e + 2*l := by
  have := card_le_card necessary
  omega

/-- A blocked pair can be charged to one forbidden neighbour, injectively
because every pair from the fixed parent belongs to only one old tree. -/
theorem nextPair {I : Type*} [DecidableEq I]
    (A taken : Finset I) (forbid : Finset V) (x y : I → V)
    (unique : ∀ i ∈ A, ∀ j ∈ A, ∀ z : V,
      (x i = z ∨ y i = z) → (x j = z ∨ y j = z) → i = j)
    (k b : ℕ) (available : b+4*k ≤ A.card+3)
    (used : taken.card+1 ≤ k) (blocked : forbid.card+3 ≤ b+3*k) :
    ∃ i ∈ A, i ∉ taken ∧ x i ∉ forbid ∧ y i ∉ forbid := by
  classical
  by_contra! h
  let B := A \ taken
  let f := fun i => if x i ∈ forbid then x i else y i
  have pick : ∀ i ∈ B, f i ∈ forbid := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    unfold f
    split
    · assumption
    · exact h i hi hj (by assumption)
  have pair : ∀ i, x i = f i ∨ y i = f i := by
    intro i
    unfold f
    split <;> simp
  have inj : Set.InjOn f (↑B : Set I) := by
    intro i hi j hj he
    exact unique i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 (f j)
      (he ▸ pair i) (pair j)
  have cap : B.card ≤ forbid.card := card_le_card_of_injOn f pick inj
  have bound : A.card ≤ B.card + taken.card := by
    unfold B
    have := card_sdiff_add_card A taken
    have hsub : A.card ≤ (A ∪ taken).card := card_le_card subset_union_left
    omega
  omega

end ForkCuts
