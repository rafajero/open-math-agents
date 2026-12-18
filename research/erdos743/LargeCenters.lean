import Mathlib

/-!
# Paying a prescribed number of exceptional incidences
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, Erdős 743.
A row can pay either its full maximum degree, one leaf, or zero.
The embedding and quasirandom completion are separate mathematical steps.
-/
namespace E743.LargeCenters

/-- Stop before the first overshoot. Full payments are an initial segment, and
the residual can always be paid from a disjoint reserve of M leaves. -/
theorem initialSegment (w : ℕ → ℕ) (D M n r : ℕ)
    (lo : ∀ i < r, D ≤ w i) (hi : ∀ i < r, w i ≤ M)
    (cap : n ≤ r*D) :
    ∃ j ≤ r, ∃ u ≤ M, (∑ i ∈ Finset.range j, w i) + u = n := by
  classical
  let A := fun j => ∑ i ∈ Finset.range j, w i
  have hr : n ≤ A r := by
    refine cap.trans ?_
    simpa [A] using (Finset.sum_le_sum (s := Finset.range r)
      (f := fun _ => D) (g := w) (fun i hi' => lo i (Finset.mem_range.mp hi')))
  have ex : ∃ t, n ≤ A t := ⟨r,hr⟩
  have hit := Nat.find_spec ex
  have bound := Nat.find_min' ex hr
  cases hh : Nat.find ex with
  | zero =>
    rw [hh] at hit
    simp [A] at hit
    exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,by simp [hit]⟩
  | succ j =>
    have before : ¬ n ≤ A j := Nat.find_min ex (by omega)
    rw [hh] at hit bound
    change n ≤ ∑ i ∈ Finset.range (j+1), w i at hit
    rw [Finset.sum_range_succ] at hit
    change ¬ n ≤ ∑ i ∈ Finset.range j, w i at before
    have lm := hi j (by omega)
    refine ⟨j,by omega,n - A j,?_,?_⟩ <;> unfold A <;> omega

/-- Different exceptional vertices use disjoint intervals of rows.
The first r places of each interval are high-degree rows, the final M
places are single payments. -/
theorem intervals (w : ℕ → ℕ) (D M r k : ℕ) (n : ℕ → ℕ)
    (lo : ∀ v < k, ∀ i < r, D ≤ w (v*(r+M)+i))
    (hi : ∀ v < k, ∀ i < r, w (v*(r+M)+i) ≤ M)
    (cap : ∀ v < k, n v ≤ r*D) :
    ∃ f : ℕ → ℕ → ℕ, (∀ v < k, ∀ i < r+M,
      f v i = 0 ∨ f v i = 1 ∨ f v i = w (v*(r+M)+i)) ∧
      ∀ v < k, (∑ i ∈ Finset.range (r+M), f v i) = n v := by
  classical
  have single (v : ℕ) : ∃ p : ℕ → ℕ, v < k →
      (∀ i < r+M, p i = 0 ∨ p i = 1 ∨ p i = w (v*(r+M)+i)) ∧
      (∑ i ∈ Finset.range (r+M), p i) = n v := by
    by_cases hv : v < k
    · obtain ⟨j,hj,u,hu,eq⟩ := initialSegment (fun i => w (v*(r+M)+i))
        D M (n v) r (lo v hv) (hi v hv) (cap v hv)
      refine ⟨fun i => (if i < j then w (v*(r+M)+i) else 0) +
          (if r ≤ i ∧ i < r+u then 1 else 0),fun _ => ⟨?_,?_⟩⟩
      · intro i _
        dsimp only
        split_ifs <;> omega
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
      have a : (Finset.range (r+M)).filter (fun i => i < j) = Finset.range j := by
        ext i; simp; omega
      have b : (Finset.range (r+M)).filter (fun i => r ≤ i ∧ i < r+u) =
          Finset.Ico r (r+u) := by
        ext i; simp; omega
      rw [a,b]
      simpa using eq
    exact ⟨fun _ => 0,fun h => (hv h).elim⟩
  choose f hf using single
  exact ⟨f,fun v h => (hf v h).1,fun v h => (hf v h).2⟩

end E743.LargeCenters
