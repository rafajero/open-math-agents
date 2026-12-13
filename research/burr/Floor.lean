import Slack
namespace BurrP1.Batch
variable {k : ℕ} {T : Digraph (Fin k)} {U : Set (Fin k)} {c : ℕ}

theorem unitPlan (p : Plan T U c) (le : c ≤ 1) : ∃ x, U = {x} := by
  cases p with
  | single x => exact ⟨x,rfl⟩
  | pair => omega
  | step prev _ _ _ =>
    have pos {W : Set (Fin k)} {n : ℕ} (h : Plan T W n) : 0 < n := by cases h <;> omega
    have := pos prev
    omega

theorem floorThree (p : Plan T U c) (n : 3 ≤ U.ncard) : 3 ≤ c := by
  classical
  by_contra! small
  cases p with
  | single x => rw [Set.ncard_singleton] at n; omega
  | pair => omega
  | @step S W b m a prev _ sub grp =>
    obtain ⟨x,rfl⟩ := unitPlan prev (by omega)
    let R := {u | u ∈ U ∧ arc T b x u}
    have le : U ⊆ insert x R := by
      intro z hz
      by_cases e : z = x
      · exact Or.inl e
      obtain ⟨y,h,r,_⟩ := grp z hz e
      rw [Set.mem_singleton_iff.mp h] at r
      exact Or.inr ⟨hz,r⟩
    have hi := (Set.ncard_le_ncard le).trans (Set.ncard_insert_le _ _)
    have ex : ∃ z ∈ U, z ≠ x := by
      by_contra! no
      have h := (Set.ncard_le_one (s:=U)).mpr (fun u hu v hv => (no u hu).trans (no v hv).symm)
      omega
    obtain ⟨z,hz,e⟩ := ex
    obtain ⟨y,h,_,_,cost⟩ := grp z hz e
    rw [Set.mem_singleton_iff.mp h] at cost
    change R.ncard ≤ m+1 at cost
    omega
end BurrP1.Batch
#print axioms BurrP1.Batch.unitPlan
#print axioms BurrP1.Batch.floorThree
