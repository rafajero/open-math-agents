import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring
/-! Typed representatives for simultaneous tripod cuts.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Local selection only. -/
namespace E743.Joint

theorem compress {A : Type} [Finite A] {n : ℕ} (f : A → Fin n → ℚ) :
    ∃ (I : Type) (_ : Fintype I) (g : I → A), Function.Injective g ∧
    Fintype.card I ≤ n ∧ ∀ L : (Fin n → ℚ) →ₗ[ℚ] ℚ,
    (∃ x, L (f x) ≠ 0) → ∃ i, L (f (g i)) ≠ 0 := by
  obtain ⟨I,g,h,eq,li⟩ := exists_linearIndependent' ℚ f
  let inst : Finite I := Finite.of_injective g h
  let instF : Fintype I := Fintype.ofFinite I
  refine ⟨I,inferInstance,g,h,?_,?_⟩
  · simpa [Module.finrank_pi] using li.fintype_card_le_finrank
  intro L
  rintro ⟨x,hx⟩
  by_contra! bad
  have sub : Submodule.span ℚ (Set.range (f ∘ g)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact bad i
  rw [eq] at sub
  exact hx (sub (Submodule.subset_span (Set.mem_range_self x)))

def vec (a b l : ℚ) : Fin 12 → ℚ :=
  let s := a+b
  let t := a*b
  ![1,s,t,s*s,s*t,t*t,l,l*s,l*t,l*s*s,l*s*t,l*t*t]

def test (u v h : ℚ) : (Fin 12 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := (x 11 - h*x 5) - (u+v)*(x 10-h*x 4) +
    u*v*(x 9-h*x 3) + (u*u+v*v)*(x 8-h*x 2) -
    u*v*(u+v)*(x 7-h*x 1) + u*u*v*v*(x 6-h*x 0)
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem twelve (a b l u v h : ℚ) :
    test u v h (vec a b l) = (a-u)*(a-v)*(b-u)*(b-v)*(l-h) := by
  simp [test,vec]
  ring

def shortTest (u h : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x 3 - u*x 2 - h*x 1 + u*h*x 0
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem four (a l u h : ℚ) :
    shortTest u h ![1,a,l,a*l] = (a-u)*(l-h) := by
  simp [shortTest]
  ring

theorem cross {A B : Type} (a b x : A) (c d y : B)
    (ab : a ≠ b) (cd : c ≠ d) (h : x=a ∨ y=c) (k : x=b ∨ y=d) :
    (x=a ∧ y=d) ∨ (x=b ∧ y=c) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp_all

theorem pairEq (N x y : ℤ) (h : x < y) :
    min x (N-x) = min y (N-y) ↔ x+y=N := by omega

theorem shared (N L t : ℕ) (h : L ≤ N) (k : t ≤ N-L) :
    L ≤ N-t ∧ (N-t=L ↔ t=N-L) := by omega

theorem residual (m : ℕ) (c : Bool) (h : (if c then 4 else 5) ≤ m) :
    m - (if c then 4 else 5) = m-1-(if c then 3 else 4) := by
  cases c <;> simp <;> omega
theorem three {A : Type} (S : Finset A) (p : Fin 2 → A → Prop)
    (size : 3 ≤ S.card) (w : A) (good : ∀ i, ¬p i w)
    (cell : ∀ i, (∀ x y, p i x → p i y → x = y) ∨ (∀ x, p i x → p i w)) :
    ∃ x ∈ S, ∀ i, ¬p i x := by
  classical
  by_contra! bad
  have ex : ∀ x : S, ∃ i, p i x := fun x => bad x x.property
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y h
    have hy := hf y
    rw [← h] at hy
    rcases cell (f x) with u|u
    · exact Subtype.ext (u x y (hf x) hy)
    · exact (good _ (u _ hy)).elim
  have v := Fintype.card_le_of_injective f inj
  simp at v
  omega

end E743.Joint
