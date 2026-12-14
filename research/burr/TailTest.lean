import SharedHall
namespace BurrP1.Twin.Spine
open Finset
open scoped Classical
variable {c d : ℕ}

def TailTest (u : Fin d → Fin c) : Prop :=
  ∀ z : Fin d, let T := univ.filter (fun w => (u z).val ≤ (u w).val)
               (u z).val+2*T.card ≤ 2*d+2 ∨
               ∃ s ⊆ T.image u, (∑ i ∈ s, i.val)+2*(s.card*T.card) < s.card*s.card+2*(s.card*d)

private theorem dropCosts (a b r i n j d : ℕ) (miss : j+r ≤ n)
    (high : 2*d+2 < i+2*j) (cost : a+r*i+2*((b+r)*n) < (b+r)*(b+r)+2*((b+r)*d)) :
    a+2*(b*j) < b*b+2*(b*d) := by
  have v := Nat.mul_le_mul_left b miss
  have w := Nat.mul_le_mul_left r miss
  have t := Nat.mul_le_mul_left r (show 2*d ≤ i+2*j by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm r 2,Nat.mul_comm r b] at v w t cost
  omega

/-- A violation for an arbitrary request set also gives a violation on a whole tail. -/
theorem tails (u : Fin d → Fin c) : TailTest u ↔ JointTest u := by
  constructor
  · intro test J ne
    obtain ⟨z,hz,lo⟩ := J.exists_min_image (fun w => (u w).val) ne
    let T := univ.filter (fun w => (u z).val ≤ (u w).val)
    have jt : J ⊆ T := fun w h => mem_filter.mpr ⟨mem_univ _,lo w h⟩
    by_cases low : (u z).val+2*J.card ≤ 2*d+2
    · exact .inl ⟨u z,mem_image_of_mem _ hz,low⟩
    have h := test z
    change (u z).val+2*T.card ≤ 2*d+2 ∨
      ∃ s ⊆ T.image u, (∑ i ∈ s, i.val)+2*(s.card*T.card) < s.card*s.card+2*(s.card*d) at h
    rcases h with h|⟨s,sub,cost⟩
    · have := card_le_card jt
      omega
    let K := s ∩ J.image u
    let R := s \ J.image u
    have miss : J.card + R.card ≤ T.card := by
      have ss : R ⊆ (T \ J).image u := by
        intro x hx
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp (sub a)
        exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,fun h => b (mem_image_of_mem _ h)⟩,rfl⟩
      have := (card_le_card ss).trans card_image_le
      have := card_sdiff_add_card_eq_card jt
      omega
    have paid : R.card*(u z).val ≤ ∑ i ∈ R, i.val := by
      have m : (∑ _i ∈ R, (u z).val) ≤ ∑ i ∈ R, i.val := by
        apply sum_le_sum
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp (sub (mem_sdiff.mp hi).1)
        exact (mem_filter.mp hw).2
      simpa only [sum_const,smul_eq_mul] using m
    have eq : K.card+R.card=s.card := by
      unfold K R
      rw [Nat.add_comm,card_sdiff_add_card_inter]
    have total : (∑ i ∈ K, i.val)+(∑ i ∈ R, i.val) = ∑ i ∈ s, i.val := by
      exact sum_inter_add_sum_sdiff s (J.image u) (fun i => i.val)
    right
    refine ⟨K,inter_subset_right,dropCosts _ _ _ (u z).val T.card _ _ miss (by omega) ?_⟩
    rw [eq]
    omega
  intro test z
  let T := univ.filter (fun w => (u z).val ≤ (u w).val)
  rcases test T ⟨z,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩ with ⟨i,hi,h⟩|h
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact .inl (le_trans (Nat.add_le_add_right (mem_filter.mp hw).2 _) h)
  exact .inr h
#print axioms tails
end BurrP1.Twin.Spine
