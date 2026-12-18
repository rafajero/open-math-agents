/- Erdős 628, XG112. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Rational fooling-set bound (classical), oriented triples for four colours.
Partial compatibility bounds only. See oneWay, selected, faceBound, cubic. -/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Finset.Powerset


/- Compatibility certificates. Rafael Jerônimo de Lima e Silva and Codex.
The squared bound is the classical fooling-set argument. -/
namespace E628.XG112
open Matrix Finset
noncomputable section
variable {I K J : Type} [Fintype I] [Fintype K]

theorem diagBound (L : Matrix I K ℚ) (R : Matrix K I ℚ)
    (diag : ∀ i, (L * R) i i ≠ 0)
    (off : ∀ i j, i ≠ j → (L * R) i j = 0) :
    Fintype.card I ≤ Fintype.card K := by
  classical
  let w := fun i => (L * R) i i
  have e : L * R = diagonal w := by
    ext i j
    by_cases h : i = j
    · subst j; simp [w]
    simp [off i j h,h]
  have a := (rank_mul_le_left L R).trans (rank_le_card_width L)
  rw [e,rank_diagonal] at a
  have h : ∀ i, w i ≠ 0 := diag
  simpa [h] using a

theorem triangleBound [LinearOrder I] (L : Matrix I K ℚ) (R : Matrix K I ℚ)
    (diag : ∀ i, (L * R) i i ≠ 0) (upper : (L * R).IsUpperTriangular) :
    Fintype.card I ≤ Fintype.card K := by
  have d : IsUnit (L * R) := by
    rw [isUnit_iff_isUnit_det,det_of_isUpperTriangular upper, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun i _ => diag i
  have h := (rank_mul_le_left L R).trans (rank_le_card_width L)
  rwa [rank_of_isUnit _ d] at h

theorem oneWay (U : Matrix I K ℚ) (V : Matrix K I ℚ)
    (diag : ∀ i, (U * V) i i ≠ 0)
    (off : ∀ i j, i ≠ j → (U * V) i j * (U * V) j i = 0) :
    Fintype.card I ≤ Fintype.card K ^ 2 := by
  let L : Matrix I (K × K) ℚ := of fun i p => U i p.1 * V p.2 i
  let R : Matrix (K × K) I ℚ := of fun p j => V p.1 j * U j p.2
  have h : ∀ i j, (L * R) i j = (U * V) i j * (U * V) j i := by
    intro i j
    simp only [mul_apply, Fintype.sum_prod_type, L, R, of_apply, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    ac_rfl
  rw [sq,← Fintype.card_prod]
  exact diagBound L R (fun i => by rw [h]; exact mul_ne_zero (diag i) (diag i))
    (fun i j k => by rw [h];exact off i j k)

theorem selected {X Y : Type} (U : Matrix X K ℚ) (V : Matrix K Y ℚ)
    (a : I → X) (b : I → Y)
    (diag : ∀ i, (U * V) (a i) (b i) ≠ 0)
    (off : ∀ i j, i ≠ j → (U * V) (a i) (b j) * (U * V) (a j) (b i) = 0) :
    Fintype.card I ≤ Fintype.card K ^ 2 :=
  oneWay (U.submatrix a id) (V.submatrix id b) diag off

def mark (f : Fin 4 → Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  of fun i j => if f i = j then 1 else 0

theorem mark_test (f : Fin 4 → Fin 4) : (mark f).det ≠ 0 ↔ Function.Injective f := by
  constructor
  · intro h i j e
    by_contra ne
    exact h (det_zero_of_row_eq ne (by ext k; simp [mark,e]))
  intro h
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)
  have k : mark f = (1 : Matrix (Fin 4) (Fin 4) ℚ).submatrix σ id := by
    ext i j
    simp [mark, one_apply,σ]
  rw [k,det_permute,det_one,mul_one]
  exact (Int.cast_ne_zero.mpr (Units.ne_zero _))

end
end E628.XG112


namespace E628.XG112
noncomputable section
open Matrix Finset
variable {X I : Type} [DecidableEq X]

def minor3 (f : Fin 3 → Fin 4) : Matrix (Fin 3) (Fin 3) ℚ :=
  of fun i j => if f i = j.succ then 1 else 0

theorem expand4 (f : Fin 4 → Fin 4) :
    (mark f).det = ∑ i : Fin 4, (-1 : ℚ) ^ (i : ℕ) *
      (minor3 (f ∘ i.succAbove)).det := by
  let A := (mark f).updateCol 0 (fun _ => 1)
  have k := det_updateCol_sum (mark f) 0 (fun _ => (1 : ℚ))
  have e : A.det = (mark f).det := by
    simpa [A,mark] using k
  rw [← e,det_succ_column_zero A]
  apply sum_congr rfl
  intro i _
  have sub : A.submatrix i.succAbove Fin.succ = minor3 (f ∘ i.succAbove) := by
    ext u v
    simp [A,minor3,mark]
  rw [sub]
  simp [A]

theorem factorFace (z : X) (D : Finset (Finset X))
    (order : ∀ s : ↥D, Fin 3 ≃ ↥s.val)
    (v : Fin 3 → X) (inj : Function.Injective v)
    (ok : z ∉ univ.image v → univ.image v ∈ D) :
    ∃ l : ↥D → ℚ, ∀ c : X → Fin 4, c z = 0 →
    (minor3 (c ∘ v)).det =
    ∑ s : ↥D, l s * (minor3 (fun i => c (order s i).val)).det := by
  classical
  by_cases h : z ∈ univ.image v
  · refine ⟨fun _ => 0,fun c cz => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    rw [det_eq_zero_of_row_eq_zero i (by intro j; simp [minor3,hi,cz,Ne.symm (Fin.succ_ne_zero j)])]
    simp
  let s : ↥D := ⟨univ.image v,ok h⟩
  let e : Fin 3 → ↥s.val := fun i => ⟨v i,mem_image_of_mem v (mem_univ i)⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ((order s).symm ∘ e)
    (Finite.injective_iff_bijective.mp ((order s).symm.injective.comp
      (show Function.Injective e from fun _ _ eq => inj (congrArg Subtype.val eq))))
  refine ⟨fun u => if s = u then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0,fun c _ => ?_⟩
  have a : minor3 (c ∘ v) =
      (minor3 (fun i => c (order s i).val)).submatrix σ id := by
    ext i j
    simp [σ,e,minor3]
  rw [a,det_permute]
  simp

theorem faceBound [Fintype I] (v : I → Fin 4 → X) (c : I → X → Fin 4)
    (diag : ∀ i, Function.Injective (c i ∘ v i))
    (off : ∀ i j, i ≠ j → ¬ Function.Injective (c j ∘ v i))
    (z : X) (D : Finset (Finset X)) (size : ∀ s ∈ D, s.card = 3)
    (keep : ∀ i (a : Fin 4), z ∉ univ.image (v i ∘ a.succAbove) →
      univ.image (v i ∘ a.succAbove) ∈ D) : Fintype.card I ≤ D.card := by
  classical
  let g : I → X → Fin 4 := fun i => Equiv.swap (c i z) 0 ∘ c i
  have inj : ∀ i j, Function.Injective (g j ∘ v i) ↔ Function.Injective (c j ∘ v i) :=
    fun i j => ⟨fun h _ _ e => h (congrArg (Equiv.swap (c j z) 0) e),
      fun h => (Equiv.swap (c j z) 0).injective.comp h⟩
  let u : ∀ s : ↥D, Fin 3 ≃ ↥s.val := fun s => (equivFinOfCardEq (size s s.property)).symm
  have vi (i : I) : Function.Injective (v i) :=
    fun _ _ h => diag i (congrArg (c i) h)
  have ex := fun i (a : Fin 4) => factorFace z D u (v i ∘ a.succAbove)
    ((vi i).comp Fin.succAbove_right_injective) (keep i a)
  choose l hl using ex
  let L : Matrix I ↥D ℚ := of fun i s => ∑ a : Fin 4, (-1 : ℚ) ^ (a : ℕ) * l i a s
  let P : Matrix ↥D I ℚ := of fun s j => (minor3 (fun a => g j (u s a).val)).det
  have factor (i j : I) : (L * P) i j = (mark (g j ∘ v i)).det := by
    rw [expand4,mul_apply]
    simp only [L,P,of_apply,sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro a _
    rw [Function.comp_assoc,hl i a (g j) (by simp [g]),mul_sum]
    simp only [mul_assoc]
  have b := diagBound L P (fun i => by rw [factor,mark_test,inj];exact diag i)
    (fun i j h => by
      rw [factor]
      by_contra ne
      exact off i j h ((inj i j).mp ((mark_test _).mp ne)))
  simpa using b

theorem cubic [Fintype I] [Fintype X] (v : I → Fin 4 → X) (c : I → X → Fin 4)
    (diag : ∀ i, Function.Injective (c i ∘ v i))
    (off : ∀ i j, i ≠ j → ¬ Function.Injective (c j ∘ v i)) :
    Fintype.card I ≤ (Fintype.card X - 1).choose 3 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl e => simp
  | inr e =>
    let z := v e.some 0
    have h := faceBound v c diag off z (powersetCard 3 (univ.erase z))
      (fun _ m => (mem_powersetCard.mp m).2) (by
        intro i a m
        refine mem_powersetCard.mpr ⟨?_,?_⟩
        · exact fun x o => mem_erase.mpr ⟨fun eq => m (eq ▸ o),mem_univ _⟩
        · have k : Function.Injective (v i) := fun _ _ t => diag i (congrArg (c i) t)
          rw [card_image_of_injective _ (k.comp Fin.succAbove_right_injective)]
          simp)
    simpa [card_powersetCard,card_erase_of_mem] using h

end
end E628.XG112

