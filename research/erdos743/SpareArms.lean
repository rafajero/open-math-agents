import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Erdős 743, RC21. Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Finite selection for the step by @kumagi, using the two cuts of RM14. -/
namespace SpareArms
open Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem core (e : Finset V → ℕ) (zero : e ∅ = 0) (k : ℕ)
    (s : Finset V) (h : k*s.card < e s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, e (t.erase v) + k < e t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have ne : s.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, zero] at h
      omega
    by_cases ok : ∀ v ∈ s, e (s.erase v) + k < e s
    · exact ⟨s, Subset.rfl, ne, ok⟩
    push Not at ok
    obtain ⟨v,hv,hbad⟩ := ok
    have eq : (s.erase v).card + 1 = s.card := by
      rw [card_erase_of_mem hv]
      have := card_pos.mpr ne
      omega
    have lim : k*(s.erase v).card < e (s.erase v) := by
      rw [← eq, Nat.mul_add, Nat.mul_one] at h
      omega
    obtain ⟨t,ht,nt,good⟩ := ih _ (erase_ssubset hv) lim
    exact ⟨t, Subset.trans ht (erase_subset _ _), nt, good⟩

omit [DecidableEq V] in
theorem load (s : Finset V) (bad : V → Finset I) (d : ℕ)
    (h : ∀ v ∈ s, (bad v).card ≤ d) :
    (s.biUnion bad).card ≤ s.card*d := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

theorem escape (a used child ends : Finset I) (k : ℕ)
    (size : k < a.card) (loss : used.card + child.card + ends.card ≤ k) :
    ∃ i ∈ a, i ∉ used ∧ i ∉ child ∧ i ∉ ends := by
  by_contra! h
  have sub : a ⊆ (used ∪ child) ∪ ends := by
    intro i hi
    simp only [mem_union]
    by_cases u : i ∈ used
    · exact Or.inl (Or.inl u)
    by_cases c : i ∈ child
    · exact Or.inl (Or.inr c)
    exact Or.inr (h i hi u c)
  have := card_le_card sub
  have := card_union_le (used ∪ child) ends
  have := card_union_le used child
  omega

theorem budget (r b i d : ℕ) (hi : i < b) :
    2*i + (r+3*i) + ((r+3*i)*d) ≤ 2*b + (r+3*b) + ((r+3*b)*d) := by
  have := Nat.mul_le_mul_right d (show r+3*i ≤ r+3*b by omega)
  omega

omit [DecidableEq V] in
theorem select (a used child : Finset I) (F : Finset V) (bad : V → Finset I)
    (d r b i : ℕ) (hi : i < b)
    (mass : 2*b+(r+3*b)+(r+3*b)*d < a.card)
    (hu : used.card ≤ 2*i) (hc : child.card ≤ F.card)
    (hf : F.card ≤ r+3*i) (hd : ∀ v ∈ F, (bad v).card ≤ d) :
    ∃ j ∈ a, j ∉ used ∧ j ∉ child ∧ ∀ v ∈ F, j ∉ bad v := by
  have he := (load F bad d hd).trans (Nat.mul_le_mul_right d hf)
  have h := budget r b i d hi
  obtain ⟨j,hj,h1,h2,h3⟩ := escape a used child (F.biUnion bad) _ mass (by omega)
  exact ⟨j,hj,h1,h2,fun v hv hjv => h3 (mem_biUnion.mpr ⟨v,hv,hjv⟩)⟩

end SpareArms
