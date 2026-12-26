import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Interval.Finset.Nat

/- Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   A Hall argument for cyclic cuts with three ranges of deleted rows.
   The geometry and the production of the row sets are separate. -/
namespace ReserveHall743
open Finset
variable {V : Type}

/-- With one endpoint forbidden the choices along a path are forced.
    This is the path case of the orientation criterion (Kotzig R5.L7, Claude). -/
theorem pathForced (x : ℕ → V) (n : ℕ) (f : ℕ → V)
    (first : ∀ i < n, f i ≠ x 0)
    (inj : Set.InjOn f {i | i < n})
    (opts : ∀ i < n, f i = x i ∨ f i = x (i+1)) :
    ∀ i < n, f i = x (i+1) := by
  intro i
  induction i with
  | zero =>
    intro h
    exact (opts 0 h).resolve_left (first 0 h)
  | succ i ih =>
    intro h
    apply (opts _ h).resolve_left
    intro e
    have bad : i = i + 1 := inj (show i < n by omega) h ((ih (by omega)).trans e.symm)
    omega

variable [DecidableEq V]

/-- S consists of remaining indices among 1,...,h-1. B holds omitted indices.
    For a cut with largest index k it suffices to reserve one row outside A k
    in addition to one per hole strictly after k. -/
theorem reserveHall (h : ℕ) (S B : Finset ℕ) (U : Finset V) (A : ℕ → Finset V)
    (lo : ∀ i ∈ S, 1 ≤ i) (sep : Disjoint S B)
    (holes : ∀ i ∈ B, 1 ≤ i ∧ i < h)
    (balance : U.card = B.card + 1)
    (length : ∀ i ∈ S, i ≤ (A i).card)
    (keep : ∀ i ∈ S, (B.filter (i < ·)).card + 1 ≤ (U \ A i).card) :
    ∃ f : S → V, Function.Injective f ∧ ∀ i, f i ∈ A i.val \ U := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : S => A i.val \ U)).mp
  intro s
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  let T := s.image Subtype.val
  let k := T.max' (ne.image _)
  have hk : k ∈ T := max'_mem T (ne.image _)
  obtain ⟨j,hj,ej⟩ := mem_image.mp hk
  have ks : k ∈ S := ej ▸ j.property
  have kt := lo k ks
  let D := B.filter (fun i => ¬ k < i)
  have ds : Disjoint T D := by
    refine disjoint_left.mpr ?_
    intro i hi hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact disjoint_left.mp sep a.property (mem_filter.mp hd).1
  have sub : T ∪ D ⊆ Icc 1 k := by
    intro i hi
    apply mem_Icc.mpr
    rcases mem_union.mp hi with ht|hd
    · refine ⟨?_,le_max' T i ht⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp ht
      exact lo _ a.property
    exact ⟨(holes i (mem_filter.mp hd).1).1, le_of_not_gt (mem_filter.mp hd).2⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint ds, Nat.card_Icc] at bound
  have part : (B.filter (k < ·)).card + D.card = B.card :=
    card_filter_add_card_filter_not _
  have size : T.card = s.card := card_image_of_injective _ Subtype.val_injective
  have avail := keep k ks
  have len := length k ks
  have a := card_sdiff_add_card_inter U (A k)
  have b := card_sdiff_add_card_inter (A k) U
  rw [inter_comm U] at a
  have inc : A k \ U ⊆ s.biUnion (fun i => A i.val \ U) := by
    intro v hv
    exact mem_biUnion.mpr ⟨j,hj,by rw [ej]; exact hv⟩
  exact le_trans (by omega) (card_le_card inc)

/-- Numerical certificate for early, middle and late indices. -/
theorem threeRanges (k h L R b u outside high : ℕ) (size : u = b + 1)
    (total : high ≤ b) (tail : high + k + 1 ≤ h)
    (early : k ≤ L → outside = u)
    (middle : L < k → k ≤ R → high ≤ 59 ∧ 80 ≤ outside)
    (late : R < k → high ≤ 3 ∧ min 4 (h-k) ≤ outside) :
    high + 1 ≤ outside := by
  by_cases e : k ≤ L
  · specialize early e
    omega
  by_cases m : k ≤ R
  · specialize middle (by omega) m
    omega
  specialize late (by omega)
  omega

end ReserveHall743
