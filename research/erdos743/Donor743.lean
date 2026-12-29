import Mathlib.Data.Finset.Card

/-!
# Routing simultaneous leaf replacements

Rafael Jerônimo de Lima e Silva and Codex. For the initial placement problem
in the reduction by @minimumnz inspired by @davmy. Abstract finite interfaces.
The existence of a donor packing with the required slots is a separate hypothesis.
-/

namespace Donor743

variable {I V R C : Type}

/-- Each triple has two possible obstructions, each excluding at most one ticket. -/
theorem triple (bad : Fin 3 → Prop) (a b : Fin 3)
    (cover : ∀ i, bad i → i = a ∨ i = b) : ∃ i, ¬ bad i := by
  by_contra h
  have allBad (i) : bad i := Classical.byContradiction fun hn => h ⟨i,hn⟩
  have := cover 0 (allBad 0)
  have := cover 1 (allBad 1)
  have := cover 2 (allBad 2)
  omega

section Route

variable (depth : I → ℕ) (parent : I → I) (edge : I → Prop) [DecidablePred edge]

/-- Choices use the actual ticket of the parent in the same configuration. -/
theorem route (bad : I → Fin 3 → Fin 3 → Prop) (a b : I → Fin 3 → Fin 3)
    (cover : ∀ x j i, bad x j i → i = a x j ∨ i = b x j)
    (decrease : ∀ x, edge x → depth (parent x) < depth x) (n : ℕ) :
    ∃ f : I → Fin 3, ∀ x, depth x < n →
      ¬ bad x (if edge x then f (parent x) else 0) (f x) := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun x hx => (Nat.not_lt_zero _ hx).elim⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    let arg (x : I) := if edge x then f (parent x) else 0
    have avail (x : I) := triple (bad x (arg x)) (a x (arg x)) (b x (arg x)) (cover x (arg x))
    choose g hg using avail
    let h (x : I) := if depth x < n then f x else g x
    refine ⟨h,fun x hx => ?_⟩
    have eq : (if edge x then h (parent x) else 0) = arg x := by
      unfold arg
      by_cases he : edge x
      · have hp := decrease x he
        have hn : depth (parent x) < n := by omega
        simp [he,h,hn]
      · simp [he]
    rw [eq]
    unfold h
    split
    · exact hf x (by assumption)
    · exact hg x

end Route

/-- Ordered sites allow an unordered collision to be read in a unique direction.
Two adjacent sites encode both coordinates of the row identifier. -/
theorem separate (site : I → V) (parent : I → I) (row : I → R)
    (pos : V → ℕ) (bit : V → Bool) (digit : V → C) (code : R → Bool → C)
    (distinct : Function.Injective code)
    (within : ∀ x y, row x = row y → pos (site x) = pos (site y) → x = y)
    (read : ∀ x, digit (site x) = code (row x) (bit (site x)))
    {x y : I}
    (legal : ∀ i, i = x ∨ i = y → row (parent i) = row i ∧
      pos (site i) < pos (site (parent i)) ∧ bit (site (parent i)) ≠ bit (site i))
    (hit : (site x = site y ∧ site (parent x) = site (parent y)) ∨
      (site x = site (parent y) ∧ site (parent x) = site y)) : x = y := by
  obtain ⟨rx,px,bx⟩ := legal x (.inl rfl)
  obtain ⟨ry,py,_⟩ := legal y (.inr rfl)
  rcases hit with ⟨e,f⟩ | ⟨e,f⟩
  · refine within x y (distinct ?_) (congrArg pos e)
    funext i
    have h₁ := read x
    have h₂ := read (parent x)
    rw [rx] at h₂
    have h₃ := read y
    have h₄ := read (parent y)
    rw [ry, ← f] at h₄
    rw [← e] at h₃
    have casesBit : i = bit (site x) ∨ i = bit (site (parent x)) := by
      revert bx
      generalize bit (site x) = u
      generalize bit (site (parent x)) = v
      cases u <;> cases v <;> cases i <;> decide
    rcases casesBit with h | h
    · rw [h, ← h₁, h₃]
    · rw [h, ← h₂, h₄]
  · rw [e,f] at px
    exact (Nat.lt_asymm px py).elim

/-- A single donor cannot be asked for two copies of the same outside site
if its block identifies the slot and the destination identifies the row. -/
theorem compatible (row : I → R) (slot : I → ℕ) (owner : I → V) (tip : I → C)
    (within : ∀ i j, row i = row j → slot i = slot j → i = j)
    (blocks : ∀ i j, owner i = owner j → slot i = slot j)
    (dest : ∀ i j, tip i = tip j → row i = row j) :
    Function.Injective (fun i => (owner i, tip i)) := by
  intro i j h
  exact within i j (dest i j (congrArg Prod.snd h)) (blocks i j (congrArg Prod.fst h))

/-- Arbitrary fixed donor core, including both endpoints of its mark.
Only the selected leaf vertices change images. -/
theorem replace (old new : I → V) (leaf : I → Prop) [DecidablePred leaf]
    (inj : Function.Injective old) (fresh : ∀ i j, leaf i → ¬leaf j → new i ≠ old j) :
    Function.Injective (fun i => if leaf i then new i else old i) ↔
      ∀ i j, leaf i → leaf j → new i = new j → i = j := by
  constructor
  · intro h i j hi hj he
    apply h
    simp [hi,hj,he]
  intro h i j he
  by_cases hi : leaf i <;> by_cases hj : leaf j <;> simp [hi,hj] at he
  · exact h i j hi hj he
  · exact (fresh i j hi hj he).elim
  · exact (fresh j i hj hi he.symm).elim
  · exact inj he


/-- A single assignment solves the local exclusions, separates the unordered
requested edges and never duplicates an outside image within one donor.
Here each non-root requests the site named by its row. -/
theorem simultaneous (depth : I → ℕ) (parent : I → I) (edge : I → Prop)
    [DecidablePred edge] (n : ℕ) (bound : ∀ i, depth i < n)
    (decrease : ∀ x, edge x → depth (parent x) < depth x)
    (bad : I → Fin 3 → Fin 3 → Prop) (a b : I → Fin 3 → Fin 3)
    (cover : ∀ x j i, bad x j i → i = a x j ∨ i = b x j)
    (pick : I → Fin 3 → V) (row : I → R)
    (pos : V → ℕ) (bit : V → Bool) (digit : V → C) (code : R → Bool → C)
    (distinct : Function.Injective code)
    (within : ∀ x y i j, row x = row y → pos (pick x i) = pos (pick y j) → x = y)
    (read : ∀ x i, digit (pick x i) = code (row x) (bit (pick x i)))
    (step : ∀ x, edge x → ∀ i j, row (parent x) = row x ∧
      pos (pick x i) < pos (pick (parent x) j) ∧ bit (pick (parent x) j) ≠ bit (pick x i))
    (owner : V → V → V)
    (blocks : ∀ u v w z, owner u v = owner w z → pos u = pos w) :
    ∃ f : I → Fin 3, (∀ x, ¬ bad x (if edge x then f (parent x) else 0) (f x)) ∧
      let s := fun x => pick x (f x)
      ∀ x y, edge x → edge y →
        ((s x = s y ∧ s (parent x) = s (parent y)) ∨
         (s x = s (parent y) ∧ s (parent x) = s y) ∨
         (owner (s x) (s (parent x)) = owner (s y) (s (parent y)) ∧ row x = row y)) →
        x = y := by
  obtain ⟨f,h⟩ := route depth parent edge bad a b cover decrease n
  refine ⟨f, fun x => h x (bound x), ?_⟩
  intro s x y hx hy he
  rcases he with hit | hit | ⟨ho,hr⟩
  · exact separate s parent row pos bit digit code distinct
      (fun i j => within i j (f i) (f j)) (fun i => read i (f i))
      (fun i hi => step i (by rcases hi with rfl | rfl <;> assumption) _ _) (.inl hit)
  · exact separate s parent row pos bit digit code distinct
      (fun i j => within i j (f i) (f j)) (fun i => read i (f i))
      (fun i hi => step i (by rcases hi with rfl | rfl <;> assumption) _ _) (.inr hit)
  · exact within x y (f x) (f y) hr (blocks _ _ _ _ ho)

end Donor743

