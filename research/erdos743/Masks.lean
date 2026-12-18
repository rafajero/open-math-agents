import Mathlib

/-!
# Reserving neighbourhoods in the presence of a fixed tree
Erdős 743 BF05, Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
All bounds below are finite. The quasirandom packing step is external.
-/
namespace E743.Masks
open Finset

/-- A largest coordinate dominates the mean of the others. -/
theorem share (r mass peak total : ℕ) (cap : mass + peak ≤ total)
    (mx : mass ≤ r * peak) : (r+1)*mass ≤ r*total := by
  nlinarith [Nat.mul_le_mul_left r cap]

/-- Uniform margin over nonempty sets of coordinates. -/
theorem margin {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 9/20) (r : ℕ) :
    ((r:ℝ)+2)*p^(r+1) ≤ 9/10 := by
  induction r with
  | zero => norm_num; linarith
  | succ r ih =>
    rw [pow_succ _ (r+1)]
    push_cast
    have h : ((r:ℝ)+1+2)*p ≤ (r:ℝ)+2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr hi)]
    have h2 := mul_le_mul_of_nonneg_right h (pow_nonneg lo (r+1))
    nlinarith only [h2, ih]

/-- Error budget for rounded pattern counts and deleted sites. -/
theorem slack (r n m err full : ℕ) (mass : (r+1)*m ≤ r*(n+err))
    (masks : 10*(r+1)*full ≤ 9*n+10*(r+1)*err)
    (room : 20*(r+1)*err ≤ n) : m + full ≤ n := by
  by_contra! h
  nlinarith [Nat.mul_lt_mul_of_pos_left h (show 0 < r+1 by omega)]

variable {I V C : Type} [DecidableEq V] [DecidableEq C]

/-- A site requests either a mask omitting one specified coordinate, or any
mask. Supply counts slots with multiplicities by giving copies distinct IDs. -/
theorem allocate [Fintype I] (req : I → Option C) (pool : Finset V)
    (mask : V → Finset C) (size : Fintype.card I ≤ pool.card)
    (bound : ∀ S : Finset C, S.Nonempty →
      (univ.filter fun i => ∃ a ∈ S, req i = some a).card +
      (pool.filter fun v => S ⊆ mask v).card ≤ pool.card) :
    ∃ f : I → V, Function.Injective f ∧
      ∀ i, f i ∈ pool ∧ ∀ a, req i = some a → a ∉ mask (f i) := by
  classical
  let A := fun i => pool.filter fun v => ∀ a, req i = some a → a ∉ mask v
  have hall : ∀ t : Finset I, t.card ≤ (t.biUnion A).card := by
    intro t
    by_cases hn : ∃ i ∈ t, req i = none
    · obtain ⟨i,hi,h⟩ := hn
      have sub : pool ⊆ t.biUnion A := by
        intro v hv
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,by simp [h]⟩⟩
      exact le_trans (card_le_univ _) (size.trans (card_le_card sub))
    by_cases he : t = ∅
    · simp [he]
    let S := t.biUnion fun i => (req i).toFinset
    have ht : t ⊆ univ.filter fun i => ∃ a ∈ S, req i = some a := by
      intro i hi
      cases hr : req i with
      | none => exact False.elim (hn ⟨i,hi,hr⟩)
      | some a =>
        exact mem_filter.mpr ⟨mem_univ _,a,mem_biUnion.mpr ⟨i,hi,by simp [hr]⟩,hr⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨a,ha,_⟩ := (mem_filter.mp (ht hi)).2
    have sub : pool ⊆ t.biUnion A ∪ pool.filter (fun v => S ⊆ mask v) := by
      intro v hv
      by_cases h : S ⊆ mask v
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
      obtain ⟨b,hb,hv'⟩ := not_subset.mp h
      obtain ⟨j,hj,hb'⟩ := mem_biUnion.mp hb
      have eq : req j = some b := by simpa [eq_comm] using hb'
      refine mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hv,?_⟩⟩)
      intro c hc
      rwa [Option.some.inj (hc.symm.trans eq)]
    have h := bound S ⟨a,ha⟩
    have s := (card_le_card sub).trans (card_union_le _ _)
    have l := card_le_card ht
    omega
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f,hf,fun i => mem_filter.mp (h i)⟩

end E743.Masks
