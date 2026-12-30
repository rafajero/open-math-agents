/-!
# Mixed rows of the Walecki construction for Erdős 743, AD99

Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Auxiliary results on the functional constraints, ordered pairs of
mixed rows, and two reserved contacts. These statements do not
encode the entire decomposition or the official IsPacking target.
-/

namespace E743.MixedPairs

/-- Follow one outgoing equality per vertex. A sink points to itself. -/
def walk {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | k + 1 => walk f (f x) k

theorem walk_fixed {α : Type} (f : α → α) (x : α) (hx : f x = x) (k : Nat) :
    walk f x k = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk, hx]
    exact ih

/- Prescribed vertices are sinks. Unprescribed cycles can all be false. -/
open Classical in
theorem extend_colours {α : Type} (f : α → α) (fixed : α → Prop)
    (c : α → Bool) (hs : ∀ x, fixed x → f x = x) :
    ∃ s : α → Bool, (∀ x, fixed x → s x = c x) ∧ (∀ x, s x = s (f x)) := by
  let reaches : α → Prop := fun x =>
    ∃ k : Nat, fixed (walk f x k) ∧ c (walk f x k) = true
  refine ⟨fun x => if reaches x then true else false, ?_, ?_⟩
  · intro x hx
    have hr : reaches x ↔ c x = true := by
      constructor
      · rintro ⟨k, _, hk⟩
        rw [walk_fixed f x (hs x hx) k] at hk
        exact hk
      · intro hc
        exact ⟨0, hx, hc⟩
    change (if reaches x then true else false) = c x
    cases hc : c x with
    | false => exact if_neg (fun h => by have he := hc.symm.trans (hr.mp h); cases he)
    | true => exact if_pos (hr.mpr hc)
  · intro x
    have he : reaches x ↔ reaches (f x) := by
      constructor
      · rintro ⟨k, hk, hc⟩
        cases k with
        | zero =>
          change fixed x at hk
          rw [hs x hk]
          exact ⟨0, hk, hc⟩
        | succ j => exact ⟨j, hk, hc⟩
      · rintro ⟨j, hj, hc⟩
        exact ⟨j + 1, hj, hc⟩
    change (if reaches x then true else false) = (if reaches (f x) then true else false)
    simp only [he]

/-- The left primary has colour a. Its paired right primary has the other colour. -/
def Mixed (s : Nat → Bool) (a : Bool) (i : Nat) : Prop :=
  s (2*i) = a ∧ s (2*i + 1) = (!a)

/-- Use L on i and H on j. The secondary contacts lie outside the extended pieces. -/
def Cross (s : Nat → Bool) (i j : Nat) : Prop :=
  2*i < 2*j ∧ 2*i + 1 ≤ 2*j ∧
  s (2*i) = s (2*j) ∧ s (2*j + 1) = s (2*i + 1)

theorem cross_valid {s : Nat → Bool} {a : Bool} {i j : Nat} (hij : i < j)
    (hi : Mixed s a i) (hj : Mixed s a j) : Cross s i j := by
  exact ⟨by omega, by omega, hi.1.trans hj.1.symm, hj.2.trans hi.2.symm⟩

/-- A derivation consumes the given list in order and records its sole possible residue. -/
inductive Cover (s : Nat → Bool) (a : Bool) : List Nat → Option Nat → Prop where
  | nil : Cover s a [] none
  | single {i : Nat} : Mixed s a i → Cover s a [i] (some i)
  | pair {i j : Nat} {xs : List Nat} {r : Option Nat} :
      Cross s i j → Cover s a xs r → Cover s a (i :: j :: xs) r

theorem cover_exists (s : Nat → Bool) (a : Bool) :
    ∀ xs : List Nat, (∀ i, i ∈ xs → Mixed s a i) →
      xs.Pairwise (· < ·) → ∃ r, Cover s a xs r
  | [], _, _ => ⟨none, .nil⟩
  | [i], h, _ => ⟨some i, .single (h i (by simp))⟩
  | i :: j :: xs, h, hs => by
    have hpair := List.pairwise_cons.mp hs
    have hij : i < j := hpair.1 j (by simp)
    have ht := (List.pairwise_cons.mp hpair.2).2
    obtain ⟨r, hr⟩ := cover_exists s a xs (fun k hk => h k (by simp [hk])) ht
    exact ⟨r, .pair (cross_valid hij (h i (by simp)) (h j (by simp))) hr⟩

def spare (m : Nat) (s : Nat → Bool) (a : Bool) : Nat :=
  if s (2*m - 2) = a then 2*m - 2 else 2*m - 1

theorem spare_colour (m : Nat) (s : Nat → Bool) (a : Bool)
    (h : s (2*m - 2) ≠ s (2*m - 1)) : s (spare m s a) = a := by
  unfold spare
  split
  · assumption
  · rename_i hn
    cases ha : s (2*m - 2) <;> cases hb : s (2*m - 1) <;>
      cases a <;> simp_all

theorem spares_distinct (m : Nat) (s : Nat → Bool)
    (h : s (2*m - 2) ≠ s (2*m - 1)) : spare m s false ≠ spare m s true := by
  intro he
  have bad := congrArg s he
  rw [spare_colour m s false h, spare_colour m s true h] at bad
  cases bad

theorem spare_outside (m i : Nat) (s : Nat → Bool) (a : Bool)
    (hi : i + 2 ≤ m) : 2*i + 1 < spare m s a ∧ spare m s a < 2*m := by
  unfold spare
  split <;> omega

theorem three_contacts (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem wrapped_end (a b : Bool) (hab : a ≠ b) : (!a) = b ∧ (!b) = a := by
  cases a <;> cases b <;> simp_all

theorem exchange_internal (m i : Nat) (hi : 1 ≤ i) (hm : i + 3 ≤ m) :
    2*i + 1 < 2*i + 4 ∧ 2*i + 4 < 2*m - 1 ∧
    0 < 2*i ∧ 2*i < 2*(i+1) + 1 ∧
    2*m - 1 - (2*i + 4) = 2*m - 2*i - 5 ∧
    2*(i+1) + 1 - 2*i = 3 := by
  omega

end E743.MixedPairs
