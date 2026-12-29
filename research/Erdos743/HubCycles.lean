import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Two adjacent hubs in tree packing (Erdős 743, AD97)

Rafael Jerônimo de Lima e Silva with OpenAI Codex. A Walecki construction
first gives a permutation of primary contacts. A fixed point may be a
secondary contact of a path, in which case its bit must copy the primary
one. The first theorem group proves that the resulting switch constraints
have a solution. The second group concerns the finite selection budgets.
The realization as a decomposition into trees is separate.
-/

namespace E743.HubCycles

variable {α : Type*}

/-- Propagation up to the first terminal with prescribed value true. -/
inductive Lit (next : α → α) (terminal : α → Prop) (want : α → Bool) : α → Prop
  | here (x : α) (h : terminal x) (v : want x = true) : Lit next terminal want x
  | step (x : α) (h : ¬terminal x) (v : Lit next terminal want (next x)) :
      Lit next terminal want x

theorem litAt (g : α → α) (t : α → Prop) (w : α → Bool)
    (x : α) (h : t x) : Lit g t w x ↔ w x = true := by
  constructor
  · intro a
    cases a with
    | here _ _ v => exact v
    | step _ hn _ => contradiction
  · exact Lit.here x h

theorem litAway (g : α → α) (t : α → Prop) (w : α → Bool)
    (x : α) (h : ¬t x) : Lit g t w x ↔ Lit g t w (g x) := by
  constructor
  · intro a
    cases a with
    | here _ ht _ => contradiction
    | step _ _ v => exact v
  · exact Lit.step x h

/-- Terminals split cycles into independently colored intervals. -/
theorem propagate (π : Equiv.Perm α) (t : α → Prop) (w : α → Bool) :
    ∃ b : α → Bool, (∀ x, t x → b x = w x) ∧
      (∀ x, ¬t x → b x = b (π x)) := by
  classical
  let b := fun x => decide (Lit π t w x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    dsimp [b]
    simp only [litAt π t w x hx]
    cases w x <;> decide
  · intro x hx
    dsimp [b]
    simp only [litAway π t w x hx]

/-- Relabeling secondary contacts preserves all equalities. The label
map f sends a secondary to the primary shared by the same lower path. -/
theorem switches (π : Equiv.Perm α) (f : α → α) (t : α → Prop) (w : α → Bool)
    (fixed : ∀ x, f x ≠ x → π x = x)
    (compatible : ∀ x, t x → t (f x) ∧ w (f x) = w x) :
    ∃ s : α → Bool, (∀ x, t x → s (f x) = w x) ∧
      (∀ x, ¬t x → s (f x) = s (f (π x))) := by
  obtain ⟨s, hs, hn⟩ := propagate π t w
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    exact (hs (f x) (compatible x hx).1).trans (compatible x hx).2
  · intro x hx
    by_cases h : π x = x
    · rw [h]
    have a : f x = x := by by_contra e; exact h (fixed x e)
    have b : f (π x) = π x := by
      by_contra e
      exact h (π.injective (fixed (π x) e))
    rw [a, b]
    exact hn x hx


/-- The spoke at every contact and the shifted leaf use opposite hubs. -/
theorem spokePartition (π : Equiv.Perm α) (f : α → α) (t : α → Prop) (w : α → Bool)
    (fixed : ∀ x, f x ≠ x → π x = x) (idem : ∀ x, f (f x) = f x)
    (compatible : ∀ x, t x → t (f x) ∧ w (f x) = w x) :
    ∃ flip : α → Bool, (∀ x, flip (π.symm (f x)) = flip (π.symm x)) ∧
      (∀ x, t x → flip (π.symm x) = w x) ∧
      (∀ x, ¬t x → flip (π.symm x) ≠ !(flip x)) := by
  obtain ⟨s, hs, hn⟩ := switches π f t w fixed compatible
  refine ⟨fun x => s (f (π x)), ?_, ?_, ?_⟩
  · intro x
    simp only [Equiv.apply_symm_apply]
    rw [idem x]
  · intro x hx
    simp only [Equiv.apply_symm_apply]
    exact hs x hx
  · intro x hx
    simp only [Equiv.apply_symm_apply, hn x hx]
    cases s (f (π x)) <;> decide

/-- A legal starting point for a path. F is the set of forbidden
positions, R the nonterminals at the secondary contact, U and V the
two translated sets of unit endpoints. -/
theorem pathStart [DecidableEq α] {m p r : ℕ} (hp : 2 ≤ p) (hm : 24*p ≤ m)
    (F R U V : Finset α) (hf : F.card ≤ 12*(p-1))
    (hr : R.card = r) (hu : 2*m ≤ U.card + 2*r)
    (hv : 2*m ≤ V.card + 2*r) (ht : (U ∪ V).card ≤ 2*m)
    (hd : ∀ x ∈ R, x ∉ U) :
    ∃ x, x ∉ F ∧ (x ∈ R ∨ (x ∈ U ∧ x ∈ V ∧ 4*p + 2*r ≤ 2*m)) := by
  classical
  by_cases h : F.card < R.card
  · obtain ⟨x, hx, no⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨x, no, Or.inl hx⟩
  have e : (R ∩ (U ∩ V)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact hd x a (Finset.mem_inter.mp b).1
  have h1 := Finset.card_union_add_card_inter U V
  have h2 := Finset.card_union_add_card_inter R (U ∩ V)
  rw [e, Finset.card_empty] at h2
  obtain ⟨x, hx, no⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show F.card < (R ∪ (U ∩ V)).card by omega)
  refine ⟨x, no, ?_⟩
  rcases Finset.mem_union.mp hx with a|b
  · exact Or.inl a
  · exact Or.inr ⟨(Finset.mem_inter.mp b).1, (Finset.mem_inter.mp b).2, by omega⟩

/-- Compress the exclusions for a two-step return into sets of candidate
positive jumps. The construction of these sets is external. -/
theorem returnJump {m p : ℕ} (hp : 2 ≤ p) (hm : 24*p ≤ m)
    (S invalid rows same cols : Finset ℕ)
    (hs : S.card + 4 = m) (hi : invalid.card ≤ 8)
    (hr : rows.card ≤ 3*(6*p-6)) (he : same.card ≤ 2)
    (hc : cols.card ≤ 6*p-6) :
    ∃ k ∈ S, k ∉ invalid ∧ k ∉ rows ∧ k ∉ same ∧ k ∉ cols := by
  have h1 := Finset.card_union_le invalid rows
  have h2 := Finset.card_union_le (invalid ∪ rows) same
  have h3 := Finset.card_union_le (invalid ∪ rows ∪ same) cols
  obtain ⟨k,hk,no⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (invalid ∪ rows ∪ same ∪ cols).card < S.card by omega)
  simp only [Finset.mem_union, not_or] at no
  exact ⟨k, hk, no.1.1.1, no.1.1.2, no.1.2, no.2⟩

/-- On an interior auxiliary broom row the two active jumps send
antipodal inputs to consecutive contacts. -/
theorem splitAntipodes (m y u : ℤ) :
    (y+m) + (u+2-m) = (y + (u+1)) + 1 := by omega

theorem budget (p paths double single : ℕ) (hp : 2 ≤ paths)
    (ht : paths + double + single ≤ p) :
    p + 2*paths + 5*double + 4*single ≤ 6*p-6 := by omega

theorem forkRoom (m p b : ℕ) (hp : 2 ≤ p) (hm : 24*p ≤ m)
    (hb : b ≤ 3*(6*p-6)) : b < m-3 := by omega

/-- Equality of the two helper rows, for a fixed sign case, excludes
at most one candidate. The quotient is common modulo 2m. -/
theorem sameRowUnique (m i j c : ℤ)
    (hi : 2 ≤ i) (ui : i ≤ m-3) (hj : 2 ≤ j) (uj : j ≤ m-3)
    (eq : (2*i+c) % (2*m) = (2*j+c) % (2*m)) : i = j := by
  have d : Int.ModEq (2*m) (2*i+c) (2*j+c) := eq
  have e : (2*i) % (2*m) = (2*j) % (2*m) := Int.ModEq.add_right_cancel' c d
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ 2*i) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ 2*j) (by omega)] at e
  omega

end E743.HubCycles
