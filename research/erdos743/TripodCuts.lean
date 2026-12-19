import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring

/-! Local facts for joint cuts. Rafael Jerônimo de Lima e Silva with Codex. -/
namespace E743.Blocks

def hit {A L : Type} (f g : A → L) (w : A) (p : L) : Prop :=
  p = f w ∨ p = g w

theorem three {A L : Type} (f g : A → L) (a : A) :
    ∃ b c : A, ∀ p, (∀ w, hit f g w p) ↔ hit f g a p ∧ hit f g b p ∧ hit f g c p := by
  classical
  have select (p : L) : ∃ w, hit f g w p → ∀ v, hit f g v p := by
    by_cases h : ∀ v, hit f g v p
    · exact ⟨a, fun _ => h⟩
    obtain ⟨w, hw⟩ := Classical.not_forall.mp h
    exact ⟨w, fun e => (hw e).elim⟩
  obtain ⟨b,hb⟩ := select (f a)
  obtain ⟨c,hc⟩ := select (g a)
  refine ⟨b,c,fun p => ⟨fun h => ⟨h a,h b,h c⟩,?_⟩⟩
  rintro ⟨h,u,v⟩
  rcases h with rfl | rfl
  · exact hb u
  · exact hc v

theorem cover {A L : Type} (f g : A → L) (u v : L) :
    (∀ w, hit f g w u ∨ hit f g w v) ↔
    ∀ w, ¬hit f g w u → hit f g w v := by
  classical
  exact ⟨fun h w e => (h w).resolve_left e, fun h w => or_iff_not_imp_left.mpr (h w)⟩

theorem cut {N A B H t : ℕ} (h : A+B+H=N) (p : 0<t) (q : t<H) :
    A+1 ≤ A+t ∧ B+1 ≤ B+(H-t) ∧ A+t+(B+(H-t))=N ∧
    ∀ i : ℕ, i<N → (i<A+t ↔ ¬ N-1-i<B+(H-t)) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i hi
  omega

theorem residual {N A t p : ℕ} (h : A+t≤N) :
    min (A+t) (N-(A+t)) = p ↔
      2*p≤N ∧ (A+t=p ∨ A+t=N-p) := by omega

def rev (m i : ℕ) : ℕ :=
  if i+2≥m then 2*m-3-i else i-i%3+(2-i%3)

def sigma (m s : ℕ) : ℕ :=
  if s+1=m ∨ s%3=0 then s else if s%3=1 then s+1 else s-1

def zig (m i : ℕ) : ℤ := if i%2=0 then (i/2 : ℕ) else (m : ℤ)-1-(i/2 : ℕ)

theorem inverse {m i : ℕ} (hm : m%3=2) (hi : i < m) :
    rev m i < m ∧ rev m (rev m i)=i := by
  unfold rev
  split_ifs <;> omega

theorem steps {m s : ℕ} (hm : m%3=2) (h : 0<s) (hs : s < m) :
    0<sigma m s ∧ sigma m s < m ∧ sigma m (sigma m s)=s := by
  unfold sigma
  split_ifs <;> omega

set_option maxHeartbeats 2200000 in
theorem signed {m s : ℕ} (hm : m%3=2) (h : 0<s) (hs : s < m) :
    zig m (rev m s) - zig m (rev m (s-1)) =
    (if (s%2=1) ↔ s+1≠m then (m : ℤ)-sigma m s else (sigma m s : ℤ)-m) := by
  have e : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  rcases e with e|e|e <;> by_cases f : s+1=m <;> by_cases g : s%2=1 <;>
    unfold zig rev sigma <;> split_ifs <;> omega

end E743.Blocks
/-! Typed representatives for simultaneous tripod cuts.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Local selection only. -/
namespace E743.Six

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

def vec (a b : ℚ) : Fin 6 → ℚ :=
  let s := a+b
  let t := a*b
  ![1,s,t,s*s,s*t,t*t]

def test (u v : ℚ) : (Fin 6 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x 5 - (u+v)*x 4 + u*v*x 3 + (u*u+v*v)*x 2 -
    u*v*(u+v)*x 1 + u*u*v*v*x 0
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem identity (a b u v : ℚ) :
    test u v (vec a b) = (a-u)*(a-v)*(b-u)*(b-v) := by
  simp [test,vec]
  ring

theorem six {A : Type} [Finite A] (a b : A → ℚ) :
    ∃ (I : Type) (_ : Fintype I) (g : I → A), Function.Injective g ∧
    Fintype.card I ≤ 6 ∧ ∀ u v : ℚ,
    (∃ w, a w ≠ u ∧ a w ≠ v ∧ b w ≠ u ∧ b w ≠ v) →
    ∃ i, a (g i) ≠ u ∧ a (g i) ≠ v ∧ b (g i) ≠ u ∧ b (g i) ≠ v := by
  obtain ⟨I,h,g,inj,card,p⟩ := compress (fun w => vec (a w) (b w))
  refine ⟨I,h,g,inj,card,fun u v => ?_⟩
  simpa only [identity, ne_eq, mul_eq_zero, sub_eq_zero, not_or, and_assoc] using p (test u v)
end E743.Six
