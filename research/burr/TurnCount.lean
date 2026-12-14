import TurnPath
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c d : ℕ}

/-- Path indices outside s that cannot send an arc to i. When broken is true
    the arc from the sink back to the first vertex is absent. -/
def lost (broken : Bool) (s : Finset (Fin c)) (i : Fin c) :=
  (univ \ s).filter fun j => j.val+1=i.val ∨ (broken=true ∧ i.val+1=c ∧ j.val=0)

def Gain (broken : Bool) (s : Finset (Fin c)) (j d : ℕ) : Prop :=
  (∑ i ∈ s, 2*((i.val+1)/2)) + 2*(s.card*j) <
    s.card*s.card + 2*(s.card*d) + s.card + 2*(∑ i ∈ s, (lost broken s i).card)

def TurnTest (broken : Bool) (u : Fin d → Fin c) : Prop :=
  ∀ J : Finset (Fin d), J.Nonempty →
    (∃ i ∈ J.image u, i.val+2*J.card ≤ 2*d+2) ∨
    ∃ s ⊆ J.image u, Gain broken s J.card d

theorem improves (b : Bool) (u : Fin d → Fin c) (h : JointTest u) : TurnTest b u := by
  intro J ne
  rcases h J ne with l|⟨s,sub,w⟩
  · exact .inl l
  refine .inr ⟨s,sub,?_⟩
  have est : (∑ i ∈ s, 2*((i.val+1)/2)) ≤ ∑ i ∈ s, (i.val+1) := by
    apply sum_le_sum
    intro i _;omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at est
  unfold Gain
  omega

set_option maxHeartbeats 1600000 in
include ori in
theorem onLine (broken : Bool) (u : Fin d → Fin c) (test : TurnTest broken u) (p : Fin c → V)
    (stop : broken=true → ∀ i j : Fin c, i.val+1=c → j.val=0 → ¬ A (p j) (p i))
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
        2*d + 2*s.card + 2*(lost broken s i).card ≤
        2*(inc A S (p i)).card + 2*((i.val+1)/2) + 2*J.card := by
      let F := (lost broken s i).image p
      have cf : F.card=(lost broken s i).card := card_image_of_injective _ pi
      have fs : F ⊆ P \ S := by
        intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),?_⟩
        intro g
        obtain ⟨q,hq,e⟩ := mem_image.mp g
        exact (mem_sdiff.mp (mem_filter.mp hj).1).2 (pi e ▸ hq)
      have cost := card_sdiff_add_card_eq_card fs
      have cover : inc A univ (p i) ⊆ inc A S (p i) ∪ ((P \ S) \ F) ∪ U := by
        intro y hy
        by_cases yp : y ∈ P
        · by_cases ys : y ∈ S
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ys,(mem_filter.mp hy).2⟩))
          refine mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yp,ys⟩,?_⟩))
          intro g
          obtain ⟨j,hj,rfl⟩ := mem_image.mp g
          rcases (mem_filter.mp hj).2 with t|⟨a,r,v⟩
          · exact ori _ _ (edge _ _ t) (mem_filter.mp hy).2
          exact stop a i j r v (mem_filter.mp hy).2
        exact mem_union_right _ (free i (sub h) (mem_sdiff.mpr ⟨hy,yp⟩))
      have := (card_le_card cover).trans (card_union_le _ _)
      have := card_union_le (inc A S (p i)) ((P \ S) \ F)
      have := rank i
      omega
    have total := sum_le_sum localSum
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at total
    have cap := internalBudget A ori S
    rw [cs] at cap
    have eq : (∑ v ∈ S, (inc A S v).card) = ∑ i ∈ s, (inc A S (p i)).card :=
      sum_image pi.injOn
    rw [eq] at cap
    unfold Gain at b
    rw [← mul_sum] at b
    simp only [Nat.mul_left_comm s.card 2] at total
    omega
  simp [not_nonempty_iff_eq_empty.mp ne]
#print axioms improves
#print axioms onLine
end BurrP1.Twin.Spine
