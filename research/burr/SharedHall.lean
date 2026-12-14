import SharedCount
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c d : ℕ}

/-- A target-only test. Each request set may use any subset of its occupied positions. -/
def JointTest (u : Fin d → Fin c) : Prop :=
  ∀ J : Finset (Fin d), J.Nonempty →
    (∃ i ∈ J.image u, i.val+2*J.card ≤ 2*d+2) ∨
    ∃ s ⊆ J.image u, (∑ i ∈ s, i.val) + 2*(s.card*J.card) < s.card*s.card+2*(s.card*d)

theorem twoThirds (u : Fin d → Fin c)
    (many : 2*c ≤ 3*(univ.image u).card) : JointTest u := by
  intro J ne
  have jd : J.card ≤ d := by simpa using card_le_univ J
  have sub : univ.image u ⊆ J.image u ∪ (univ \ J).image u := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    by_cases t : z ∈ J
    · exact mem_union_left _ (mem_image_of_mem u t)
    exact mem_union_right _ (mem_image_of_mem u (mem_sdiff.mpr ⟨hz,t⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  have b : ((univ \ J).image u).card ≤ d-J.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact .inr ⟨J.image u,Subset.rfl,crowded _ (by omega) jd (ne.image u)⟩

set_option maxHeartbeats 1200000 in
include ori in
theorem jointly (u : Fin d → Fin c) (test : JointTest u) (p : Fin c → V)
    (pi : Function.Injective p) (edge : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (rank : ∀ i : Fin c, 2*(c+d) ≤ 2*(inc A univ (p i)).card+i.val+3)
    (J : Finset (Fin d)) :
    J.card ≤ (J.biUnion fun z => inc A univ (p (u z)) \ univ.image p).card := by
  let P := univ.image p
  let U := J.biUnion fun z => inc A univ (p (u z)) \ P
  have free (i) (h : i ∈ J.image u) : inc A univ (p i) \ P ⊆ U := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact fun _ a => mem_biUnion.mpr ⟨z,hz,a⟩
  change J.card ≤ U.card
  by_cases ne : J.Nonempty
  · by_contra! bad
    have jd : J.card ≤ d := by simpa using card_le_univ J
    rcases test J ne with ⟨i,hi,b⟩|⟨s,sub,b⟩
    · have a := card_le_card (free i hi)
      unfold P at a
      have := rank i
      by_cases pos : 0 < i.val
      · have := missTwo A ori p pi edge univ i pos
        omega
      have := outside A ori univ p i
      omega
    let S := s.image p
    have cs : S.card=s.card := card_image_of_injective _ pi
    have cp : P.card=c := by simp [P,card_image_of_injective _ pi]
    have sp : S ⊆ P := image_subset_image (subset_univ _)
    have room := card_sdiff_add_card_eq_card sp
    have localSum (i) (h : i ∈ s) :
        2*d + 2*s.card ≤ 2*(inc A S (p i)).card + i.val + (2*J.card+1) := by
      have cover : inc A univ (p i) ⊆ inc A S (p i) ∪ (P \ S) ∪ U := by
        intro y hy
        by_cases yp : y ∈ P
        · by_cases ys : y ∈ S
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ys,(mem_filter.mp hy).2⟩))
          exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨yp,ys⟩))
        exact mem_union_right _ (free i (sub h) (mem_sdiff.mpr ⟨hy,yp⟩))
      have := (card_le_card cover).trans (card_union_le _ _)
      have := card_union_le (inc A S (p i)) (P \ S)
      have := rank i
      omega
    have total := sum_le_sum localSum
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at total
    have cap := internalBudget A ori S
    rw [cs] at cap
    have eq : (∑ v ∈ S, (inc A S v).card) = ∑ i ∈ s, (inc A S (p i)).card :=
      sum_image pi.injOn
    rw [eq] at cap
    simp only [Nat.mul_one,Nat.mul_left_comm s.card 2] at total
    omega
  simp [not_nonempty_iff_eq_empty.mp ne]
#print axioms twoThirds
#print axioms jointly
end BurrP1.Twin.Spine
