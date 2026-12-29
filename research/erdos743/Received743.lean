import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Range

/- Rafael Jerônimo de Lima e Silva and Codex, E743-IN25.
   R2 by @minimumnz after @davmy. Abstract interfaces for received
   forests. The physical tree construction is separate. -/
namespace Received743
open Finset
variable {V : Type}
section
variable [DecidableEq V]

/-- Pairwise disjoint label exchanges in a single row. -/
theorem simultaneous (S : Finset V) (b : V → V)
    (fresh : ∀ x ∈ S, b x ∉ S) (inj : Set.InjOn b ↑S) :
    ∃ p : Equiv.Perm V, (∀ x ∈ S, p x = b x ∧ p (b x) = x) ∧
      ∀ z ∉ S, z ∉ S.image b → p z = z := by
  classical
  let R (z : V) := ∃ x ∈ S, b x = z
  let f (z : V) := if z ∈ S then b z else if h : R z then h.choose else z
  have left (x : V) (h : x ∈ S) : f x = b x := by simp [f,h]
  have right (x : V) (h : x ∈ S) : f (b x) = x := by
    have hr : R (b x) := ⟨x,h,rfl⟩
    simp only [f, if_neg (fresh x h), dif_pos hr]
    exact inj hr.choose_spec.1 h hr.choose_spec.2
  have fix (z : V) (h : z ∉ S) (k : ¬R z) : f z = z := by simp [f,h,k]
  have inv : Function.Involutive f := by
    intro z
    by_cases h : z ∈ S
    · rw [left z h,right z h]
    by_cases k : R z
    · obtain ⟨x,hx,rfl⟩ := k
      rw [right x hx,left x hx]
    rw [fix z h k,fix z h k]
  exact ⟨⟨f,f,inv,inv⟩, fun x hx => ⟨left x hx,right x hx⟩,
    fun z h k => fix z h (fun e => k (mem_image.mpr e))⟩

theorem small_star (tips : Finset V) (parent hub marked : V)
    (haveParent : parent ∈ tips) (free : hub ∉ tips)
    (avoid : marked ∉ tips) (different : marked ≠ hub) :
    (insert hub (tips.erase parent)).card = tips.card ∧
    marked ∉ insert hub (tips.erase parent) ∧ parent ∉ insert hub (tips.erase parent) := by
  have h : hub ∉ tips.erase parent := fun e => free (mem_of_mem_erase e)
  have ne : parent ≠ hub := fun e => free (e ▸ haveParent)
  rw [card_insert_of_notMem h, card_erase_add_one haveParent]
  simp [ne, different, avoid]

end

/-- A uniform floor of two forbids every permutation of the demands. -/
theorem blocked (r a q : V → ℕ) (one : ∃ v, q v = 1)
    (floorBound : ∀ v, a v + 2 ≤ r v) (cuts : ∀ v, r v ≤ a v + q v) : False := by
  obtain ⟨v,hv⟩ := one
  have := floorBound v
  have := cuts v
  omega

/-- Non-roots selected in an ancestry-closed set have their parents selected.
    The age labels prohibit any reversed use of a displaced physical edge. -/
theorem ordered_edges {E : Type} (child parent : E → V) (age : V → ℕ)
    (unique : Function.Injective child) (inj : Function.Injective age)
    (order : ∀ i, age (child i) < age (parent i))
    {i j : E}
    (same : (age (child i) = age (child j) ∧ age (parent i) = age (parent j)) ∨
            (age (child i) = age (parent j) ∧ age (parent i) = age (child j))) :
    i = j := by
  rcases same with h | h
  · exact unique (inj h.1)
  · have := order i
    have := order j
    omega

/-- The active edges retained as private incidences replace exactly
    the unavailable pairs to preceding centers in a topological order. -/
theorem rank_load (n p : ℕ) (A : Finset ℕ) (h : A ⊆ range p) :
    n + 1 + A.card + (range p \ A).card = n + (p + 1) := by
  have le := card_le_card h
  rw [card_sdiff_of_subset h, card_range]
  rw [card_range] at le
  omega

/-- A tournament with prescribed indegrees 0,...,k-1 in that order
    has every initial segment forced. Only completeness is needed. -/
theorem forced (k : ℕ) (P : ℕ → Finset ℕ)
    (size : ∀ i < k, (P i).card = i)
    (cover : ∀ i j, i < j → j < k → i ∈ P j ∨ j ∈ P i) :
    ∀ j < k, P j = range j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      have lt := mem_range.mp hi
      rcases cover i j lt hj with h | h
      · exact h
      · rw [ih i lt (by omega), mem_range] at h
        omega
    · rw [card_range, size j hj]

/-- In balanced coordinates every remaining directed pair must follow
    the prescribed rank. Conversely all earlier ranks can pay the row. -/
theorem extend_iff (k : ℕ) (D : ℕ → Finset ℕ) :
    (∃ P : ℕ → Finset ℕ,
        (∀ i < k, (P i).card = i) ∧
        (∀ i j, i < j → j < k → i ∈ P j ∨ j ∈ P i) ∧
        (∀ i < k, D i ⊆ P i)) ↔
      ∀ i < k, D i ⊆ range i := by
  constructor
  · rintro ⟨P, size, cover, sub⟩ i hi
    rw [← forced k P size cover i hi]
    exact sub i hi
  · intro sub
    exact ⟨range, fun _ _ => card_range _, fun _ _ lt _ => Or.inl (mem_range.mpr lt), sub⟩

/-- Extra unit at position a and missing unit at a+1 exchange the two orders. -/
theorem adjacent (s a : ℕ) :
    s + 2 + a = s + ((a + 1) + 1) ∧ s + 0 + (a + 1) = s + (a + 1) := by omega

/-- Reuse is safe across rows: each replacement label has one underlying
    center, and the old oriented edge already identifies the incidence. -/
theorem reuse {I C W : Type} (x y : I → C) (b c : I → W) (decode : W → C)
    (dx : ∀ i, decode (b i) = x i) (dy : ∀ i, decode (c i) = y i)
    (unique : ∀ i j, (x i = x j ∧ y i = y j) ∨ (x i = y j ∧ y i = x j) → i = j)
    (i j : I) (eq : (b i = b j ∧ c i = c j) ∨ (b i = c j ∧ c i = b j)) : i = j := by
  apply unique
  rw [← dx, ← dx j, ← dy, ← dy j]
  exact eq.imp (fun h => ⟨congrArg decode h.1, congrArg decode h.2⟩)
    (fun h => ⟨congrArg decode h.1, congrArg decode h.2⟩)

/-- Distinct removed tips can be replaced together, keeping the mark free. -/
theorem bulk [DecidableEq V] (T R U : Finset V) (a : V) (sub : R ⊆ T)
    (same : R.card = U.card) (fresh : Disjoint T U)
    (mark : a ∉ T) (keep : a ∉ U) :
    ((T \ R) ∪ U).card = T.card ∧ a ∉ (T \ R) ∪ U := by
  rw [card_union_of_disjoint (fresh.mono_left sdiff_subset), card_sdiff_of_subset sub]
  have := card_le_card sub
  exact ⟨by omega, by simp [mark, keep]⟩

end Received743
