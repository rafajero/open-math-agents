import FormalConjectures.ErdosProblems.«743»

/-!
# Transport of a local replacement between tree packings

Rafael Jerônimo de Lima e Silva and OpenAI Codex.
For the Gyárfás–Lehel tree packing problem. This proves the transport step,
not the finite search for witnesses. A row is represented by its embedded edges.
-/

namespace E743.TripodPatch

variable {I E : Type*}

/-- A replacement in a decomposition uses only edges of the affected rows. -/
theorem cancelOutside (S : Set I) (P Q : I → Set E)
    (same : ∀ i ∉ S, P i = Q i)
    (full : ∀ e, (∃ i, e ∈ P i) ↔ ∃ i, e ∈ Q i)
    (uniq : ∀ i j e, e ∈ Q i → e ∈ Q j → i = j)
    {i : I} (hi : i ∈ S) {e : E} (he : e ∈ Q i) :
    ∃ j ∈ S, e ∈ P j := by
  obtain ⟨j, hj⟩ := (full e).mpr ⟨i, he⟩
  refine ⟨j, ?_, hj⟩
  by_contra h
  rw [same j h] at hj
  exact h ((uniq i j e he hj) ▸ hi)

/-- Only the rows touched by the replacement need to match in the new base. -/
theorem transfer (S : Set I) (P Q B R : I → Set E)
    (base : ∀ i j e, e ∈ B i → e ∈ B j → i = j)
    (patch : ∀ i j e, e ∈ Q i → e ∈ Q j → i = j)
    (same : ∀ i ∉ S, P i = Q i)
    (full : ∀ e, (∃ i, e ∈ P i) ↔ ∃ i, e ∈ Q i)
    (matchRows : ∀ i ∈ S, P i = B i)
    (inside : ∀ i ∈ S, R i = Q i)
    (outside : ∀ i ∉ S, R i = B i) :
    ∀ i j e, e ∈ R i → e ∈ R j → i = j := by
  have cross : ∀ i ∈ S, ∀ j ∉ S, ∀ e, e ∈ R i → e ∈ R j → False := by
    intro i hi j hj e he hf
    rw [inside i hi] at he
    rw [outside j hj] at hf
    obtain ⟨k, hk, h⟩ := cancelOutside S P Q same full patch hi he
    rw [matchRows k hk] at h
    exact hj ((base k j e h hf) ▸ hk)
  intro i j e he hf
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [inside i hi] at he
      rw [inside j hj] at hf
      exact patch i j e he hf
    · exact (cross i hi j hj e he hf).elim
  by_cases hj : j ∈ S
  · exact (cross j hj i hi e hf he).elim
  rw [outside i hi] at he
  rw [outside j hj] at hf
  exact base i j e he hf

open SimpleGraph Erdos743

/-- The transferred edge sets, when realized by injections, give the official predicate. -/
theorem packing {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (f : (k : Set.Icc 2 n) → Fin k → Fin n)
    (hf : ∀ k, Function.Injective (f k))
    (S : Set (Set.Icc 2 n)) (P Q B : Set.Icc 2 n → Set (Sym2 (Fin n)))
    (base : ∀ i j e, e ∈ B i → e ∈ B j → i = j)
    (patch : ∀ i j e, e ∈ Q i → e ∈ Q j → i = j)
    (same : ∀ i ∉ S, P i = Q i)
    (full : ∀ e, (∃ i, e ∈ P i) ↔ ∃ i, e ∈ Q i)
    (matchRows : ∀ i ∈ S, P i = B i)
    (inside : ∀ i ∈ S, ((T i).map (f i)).edgeSet = Q i)
    (outside : ∀ i ∉ S, ((T i).map (f i)).edgeSet = B i) :
    IsPacking n (Set.Icc 2 n) T := by
  refine ⟨f, hf, ?_⟩
  intro i j h
  rw [Set.disjoint_left]
  intro e hi hj
  have eq := transfer S P Q B (fun k => ((T k).map (f k)).edgeSet)
    base patch same full matchRows inside outside i j e hi hj
  exact (Nat.ne_of_lt h) (congrArg Subtype.val eq)

end E743.TripodPatch
