import Full28

/- DR-01. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Integer refinement of the coordinate count in SumnerNeighbour.sum_diff
   (S28, Full28). The proof reuses the indicator identity in that file. -/
namespace Derived
open Finset SumnerNeighbour
open private SumnerNeighbour.diff_sum from Full28
variable {α β : Type*} [DecidableEq β]

def loadAt (I : Finset α) (F : α → Finset β) (x : β) : ℤ :=
  (I.filter fun i => x ∈ F i).card

private theorem coord (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) :
    (∑ i ∈ I, ∑ j ∈ I, diff F i j) =
      ∑ x ∈ U, loadAt I F x * ((I.card : ℤ) - loadAt I F x) := by
  have hs : (∑ i ∈ I, ∑ j ∈ I, diff F i j) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U,
      if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0 := by
    refine sum_congr rfl (fun i hi => ?_)
    exact sum_congr rfl (fun j _ => SumnerNeighbour.diff_sum U F (sub i hi) j)
  rw [hs, sum_comm_cycle]
  refine sum_congr rfl (fun x _ => ?_)
  have h : (∑ j ∈ I, if x ∈ F j then 0 else (1:ℤ)) =
      (I.card : ℤ) - loadAt I F x := by
    simp_rw [← ite_not (x ∈ F _)]
    rw [sum_boole,loadAt]
    have := card_filter_add_card_filter_not (s := I) (fun i => x ∈ F i)
    omega
  simp_rw [sum_ite_irrel,h,sum_const_zero]
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

/-- Equality in the incidence budget fixes both the ordered distances
    and every column load, including for odd numbers of lists. -/
theorem dispersion (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (s p : ℤ)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → s ≤ diff F i j) :
    let t : ℤ := I.card
    let L := ∑ x ∈ U, loadAt I F x
    let Z := (t - 2*p - 1)*L + p*(p+1)*U.card
    s*t*(t-1) ≤ Z ∧
    (s*t*(t-1) = Z ↔
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → diff F i j = s) ∧
      ∀ x ∈ U, loadAt I F x = p ∨ loadAt I F x = p+1) := by
  classical
  dsimp only
  let a := fun i j : α => if i = j then (0:ℤ) else s
  have row : ∀ i ∈ I, ∀ j ∈ I, a i j ≤ diff F i j := by
    intro i hi j hj
    by_cases e : i = j
    · simp [a,e,diff]
    simpa [a,e] using sep i hi j hj e
  have lo : (∑ i ∈ I, ∑ j ∈ I, a i j) = s*I.card*((I.card:ℤ)-1) := by
    have r : ∀ i ∈ I, (∑ j ∈ I, a i j) = ((I.card:ℤ)-1)*s := by
      intro i hi
      rw [← sum_erase_add _ _ hi,show a i i = 0 by simp [a],add_zero]
      have c := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
      rw [sum_congr rfl (g := fun _ => s) (fun j hj => by
          simp [a,(mem_erase.mp hj).1.symm]),sum_const,nsmul_eq_mul,card_erase_of_mem hi,
          Int.natCast_sub c, Int.natCast_one]
    rw [sum_congr rfl r,sum_const,nsmul_eq_mul]
    grind
  let v := fun x => loadAt I F x * ((I.card:ℤ)-loadAt I F x)
  let w := fun x => ((I.card:ℤ)-2*p-1)*loadAt I F x + p*(p+1)
  have id (x : β) : w x - v x = (loadAt I F x-p)*(loadAt I F x-(p+1)) := by
    unfold w v
    grind
  have pt : ∀ x ∈ U, v x ≤ w x := by
    intro x _
    rw [← sub_nonneg,id]
    by_cases h : loadAt I F x ≤ p
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have up : (∑ x ∈ U, w x) =
      ((I.card:ℤ)-2*p-1)*(∑ x ∈ U, loadAt I F x)+p*(p+1)*U.card := by
    unfold w
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (U.card:ℤ)]
  have e : (∑ i ∈ I, ∑ j ∈ I, diff F i j) = ∑ x ∈ U, v x := coord I U F sub
  have rr := fun i hi => sum_le_sum (row i hi)
  have l := sum_le_sum rr
  have u := sum_le_sum pt
  rw [← lo,← up]
  refine ⟨l.trans (e.le.trans u),?_⟩
  constructor
  · intro eq
    have eq₁ := le_antisymm l (e.le.trans (u.trans eq.ge))
    have eq₂ := le_antisymm u (eq.ge.trans (l.trans e.le))
    refine ⟨fun i hi j hj ij => ?_,fun x hx => ?_⟩
    · have d := (sum_eq_sum_iff_of_le (row i hi)).mp
        ((sum_eq_sum_iff_of_le rr).mp eq₁ i hi) j hj
      simpa [a,ij] using d.symm
    have d := (sum_eq_sum_iff_of_le pt).mp eq₂ x hx
    have z := (id x).symm.trans (sub_eq_zero.mpr d.symm)
    simpa [sub_eq_zero] using (mul_eq_zero.mp z)
  · rintro ⟨d,h⟩
    refine Eq.trans ?_ (e.trans ?_)
    · refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
      by_cases eq : i = j
      · simp [a,eq,diff]
      simp [a,eq,d i hi j hj eq]
    refine sum_congr rfl (fun x hx => (sub_eq_zero.mp ?_).symm)
    rw [id]
    rcases h x hx with u | u <;> simp [u]
end Derived
