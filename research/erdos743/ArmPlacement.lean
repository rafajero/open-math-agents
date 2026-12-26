import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-!
# Simultaneous placement of two-level rows with fixed entries
Rafael Jerônimo de Lima e Silva (@rafajero) with OpenAI Codex.

Auxiliary result for tree packing. Each row has an eligible set on which its
base is constant. Its large entries exceed the base by a common positive gap.
Fixed entries may be arbitrary and the budgets may differ by column.

The capacitated version of Hall's marriage theorem is proved below from
Mathlib's finite Hall theorem by slot expansion. The criterion is classical.
Theorem layerAF gives the exact cut test for the residual matrix.
Theorem permuteAF supplies actual permutations fixing all excluded sites.
Theorems fractionalAF and uniformAF give sufficient certificates.
In a pruning application the allowed permutations must preserve the core.
This file does not assert that the required cores or masks always exist.
-/
namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def loadZ (A : I → Finset J) (S : Finset I) (j : J) := (S.filter fun i => j ∈ A i).card
def CutZ (A : I → Finset J) (b : I → ℕ) (c : J → ℕ) :=
  ∀ S : Finset I, ∑ i ∈ S, b i ≤ ∑ j, min (c j) (loadZ A S j)
def FitsZ (A : I → Finset J) (b : I → ℕ) (c : J → ℕ) (B : I → Finset J) :=
  (∀ i, B i ⊆ A i ∧ (B i).card=b i) ∧ ∀ j, loadZ B Finset.univ j ≤ c j

omit [Fintype I] [DecidableEq I] in
theorem totalZ (A : I → Finset J) (S : Finset I) :
    ∑ i ∈ S, (A i).card = ∑ j, loadZ A S j := by
  simp only [loadZ,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  simp

omit [DecidableEq I] in
theorem needZ {A B : I → Finset J} {b : I → ℕ} {c : J → ℕ}
    (sol : FitsZ A b c B) : CutZ A b c := by
  intro S
  have e : ∑ i ∈ S, b i = ∑ i ∈ S, (B i).card :=
    sum_congr rfl (fun i _ => (sol.1 i).2.symm)
  rw [e,totalZ]
  apply Finset.sum_le_sum
  intro j _
  refine le_min (le_trans (card_le_card ?_) (sol.2 j)) (card_le_card ?_)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(sol.1 i).1 (mem_filter.mp hi).2⟩
end E743.Three

namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/- Complete each group of tickets that has at least one representative. -/
omit [Fintype I] in
theorem ticketsZ (b : I → ℕ) (s : Finset (Σ i, Fin (b i))) :
    s.card ≤ ∑ i ∈ s.image Sigma.fst, b i := by
  have incl : s ⊆ (s.image Sigma.fst).sigma (fun i => (univ : Finset (Fin (b i)))) := by
    intro x hx
    exact mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  simpa only [card_sigma,card_univ,Fintype.card_fin] using card_le_card incl

/-- Hall on physical cells. Each row claims its quota and each column reserves its excess. -/
theorem injectZ (A : I → Finset J) (b : I → ℕ) (c : J → ℕ) (cut : CutZ A b c) :
    ∃ f : ((Σ i, Fin (b i)) ⊕ (Σ j, Fin (loadZ A univ j - c j))) → I × J,
      Function.Injective f ∧
      (∀ i t, (f (.inl ⟨i,t⟩)).1 = i ∧ (f (.inl ⟨i,t⟩)).2 ∈ A i) ∧
      (∀ j t, (f (.inr ⟨j,t⟩)).2 = j ∧ j ∈ A (f (.inr ⟨j,t⟩)).1) := by
  let r (j : J) := loadZ A univ j - c j
  let near : ((Σ i, Fin (b i)) ⊕ (Σ j, Fin (r j))) → Finset (I × J)
    | .inl x => univ.filter (fun p => p.1 = x.1 ∧ p.2 ∈ A x.1)
    | .inr y => univ.filter (fun p => p.2 = y.1 ∧ y.1 ∈ A p.1)
  have hall : ∀ s : Finset ((Σ i, Fin (b i)) ⊕ (Σ j, Fin (r j))), s.card ≤ (s.biUnion near).card := by
    intro s
    let S := s.toLeft.image Sigma.fst
    let T := s.toRight.image Sigma.fst
    let U := s.biUnion near
    let col (j : J) := U.filter (fun p => p.2 = j)
    have splitU : U.card = ∑ j, (col j).card :=
      card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)
    have splitT : ∑ j ∈ T, r j = ∑ j, if j ∈ T then r j else 0 := by
      rw [← sum_filter]
      simp
    calc
      s.card = s.toLeft.card + s.toRight.card := card_toLeft_add_card_toRight.symm
      _ ≤ (∑ i ∈ S, b i) + ∑ j ∈ T, r j :=
        Nat.add_le_add (ticketsZ b s.toLeft) (ticketsZ r s.toRight)
      _ ≤ (∑ j, min (c j) (loadZ A S j)) + ∑ j ∈ T, r j :=
        Nat.add_le_add_right (cut S) _
      _ ≤ U.card := by
        rw [splitU, splitT, ← sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        have inj : Function.Injective (fun i : I => (i,j)) :=
          fun _ _ h => congrArg Prod.fst h
        by_cases hj : j ∈ T
        · rw [if_pos hj]
          have lim : loadZ A S j ≤ loadZ A univ j := by
            apply card_le_card
            intro i hi
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
          refine le_trans (b := loadZ A univ j) (by unfold r; omega) ?_
          obtain ⟨y,hy,ey⟩ := mem_image.mp hj
          apply card_le_card_of_injOn (fun i => (i,j)) _ inj.injOn
          intro i hi
          refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨.inr y,mem_toRight.mp hy,?_⟩,rfl⟩
          exact mem_filter.mpr ⟨mem_univ _,ey.symm,ey.symm ▸ (mem_filter.mp hi).2⟩
        rw [if_neg hj, Nat.add_zero]
        refine le_trans (min_le_right _ _) ?_
        apply card_le_card_of_injOn (fun i => (i,j)) _ inj.injOn
        intro i hi
        obtain ⟨hs,ha⟩ := mem_filter.mp hi
        obtain ⟨x,hx,ex⟩ := mem_image.mp hs
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨.inl x,mem_toLeft.mp hx,?_⟩,rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,ex.symm,ex.symm ▸ ha⟩
  obtain ⟨f,hf,hp⟩ := (all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  exact ⟨f,hf,fun i t => (mem_filter.mp (hp (.inl ⟨i,t⟩))).2,
    fun j t => (mem_filter.mp (hp (.inr ⟨j,t⟩))).2⟩
end E743.Three
namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
omit [Fintype J] in
theorem extractZ (A : I → Finset J) (b : I → ℕ) (c : J → ℕ)
    (f : ((Σ i, Fin (b i)) ⊕ (Σ j, Fin (loadZ A univ j - c j))) → I × J)
    (inj : Function.Injective f)
    (left : ∀ i t, (f (.inl ⟨i,t⟩)).1 = i ∧ (f (.inl ⟨i,t⟩)).2 ∈ A i)
    (right : ∀ j t, (f (.inr ⟨j,t⟩)).2 = j ∧ j ∈ A (f (.inr ⟨j,t⟩)).1) :
    ∃ B, FitsZ A b c B := by
  let B (i : I) := univ.image (fun t : Fin (b i) => (f (.inl ⟨i,t⟩)).2)
  have sub (i : I) : B i ⊆ A i := by
    intro j hj
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    exact (left i t).2
  refine ⟨B,fun i => ⟨sub i,?_⟩,?_⟩
  · unfold B
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro t u e
    have eq := inj (Prod.ext ((left i t).1.trans (left i u).1.symm) e)
    simpa using eq
  intro j
  let R := univ.image (fun t : Fin (loadZ A univ j - c j) => (f (.inr ⟨j,t⟩)).1)
  have cr : R.card = loadZ A univ j - c j := by
    unfold R
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro t u e
    have eq := inj (Prod.ext e ((right j t).1.trans (right j u).1.symm))
    simpa using eq
  let S := univ.filter (fun i => j ∈ B i)
  have dis : Disjoint S R := by
    rw [disjoint_left]
    intro i hi hr
    obtain ⟨u,_,e⟩ := mem_image.mp hr
    obtain ⟨t,_,q⟩ := mem_image.mp (mem_filter.mp hi).2
    have eq := inj (Prod.ext ((left i t).1.trans e.symm) (q.trans (right j u).1.symm))
    contradiction
  have incl : S ∪ R ⊆ univ.filter (fun i => j ∈ A i) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with hs|hr
    · exact sub i (mem_filter.mp hs).2
    obtain ⟨t,_,rfl⟩ := mem_image.mp hr
    exact (right j t).2
  have le := card_le_card incl
  rw [card_union_of_disjoint dis,cr] at le
  change loadZ B univ j + (loadZ A univ j - c j) ≤ loadZ A univ j at le
  omega
end E743.Three
namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem armsZ (A : I → Finset J) (b : I → ℕ) (c : J → ℕ) :
    (∃ B, FitsZ A b c B) ↔ CutZ A b c := by
  constructor
  · rintro ⟨B,h⟩
    exact needZ h
  intro cut
  obtain ⟨f,inj,L,R⟩ := injectZ A b c cut
  exact extractZ A b c f inj L R

end E743.Three
namespace E743.Three
open Finset

/-- Exchange the two differences, leaving all other labels undisturbed. -/
theorem permAA {J : Type} [DecidableEq J] (A U B : Finset J)
    (u : U ⊆ A) (b : B ⊆ A) (e : B.card = U.card) :
    ∃ τ : Equiv.Perm J, (∀ j, j ∉ A → τ j = j) ∧
      ∀ j, τ.symm j ∈ U ↔ j ∈ B := by
  let g := Finset.equivOfCardEq (card_sdiff_comm e.symm)
  let f (j : J) : J :=
    if h : j ∈ U \ B then (g ⟨j,h⟩).val
    else if h : j ∈ B \ U then (g.symm ⟨j,h⟩).val
    else j
  have go (x : ↥(U \ B)) : f x.val = (g x).val := by
    unfold f
    rw [dif_pos x.property]
  have back (y : ↥(B \ U)) : f y.val = (g.symm y).val := by
    have h : y.val ∉ U \ B :=
      fun hy => (mem_sdiff.mp y.property).2 (mem_sdiff.mp hy).1
    unfold f
    rw [dif_neg h,dif_pos y.property]
  have stay (j : J) (h : j ∉ U \ B) (k : j ∉ B \ U) : f j = j := by
    unfold f
    rw [dif_neg h,dif_neg k]
  have inv : Function.Involutive f := by
    intro j
    by_cases h : j ∈ U \ B
    · rw [go ⟨j,h⟩,back,g.symm_apply_apply]
    by_cases k : j ∈ B \ U
    · rw [back ⟨j,k⟩,go,g.apply_symm_apply]
    rw [stay j h k,stay j h k]
  refine ⟨inv.toPerm f,?_,?_⟩
  · intro j hj
    exact stay j (fun h => hj (u (mem_sdiff.mp h).1))
      (fun h => hj (b (mem_sdiff.mp h).1))
  intro j
  change f j ∈ U ↔ j ∈ B
  by_cases h : j ∈ U \ B
  · rw [go ⟨j,h⟩]
    exact iff_of_false (mem_sdiff.mp (g ⟨j,h⟩).property).2 (mem_sdiff.mp h).2
  by_cases k : j ∈ B \ U
  · rw [back ⟨j,k⟩]
    exact iff_of_true (mem_sdiff.mp (g.symm ⟨j,k⟩).property).1 (mem_sdiff.mp k).1
  rw [stay j h k]
  exact ⟨fun hu => Classical.byContradiction fun hb => h (mem_sdiff.mpr ⟨hu,hb⟩),
         fun hb => Classical.byContradiction fun hu => k (mem_sdiff.mpr ⟨hb,hu⟩)⟩
end E743.Three
namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def liftAF (F : I → J → ℕ) (B : I → Finset J) (d : ℕ) (i : I) (j : J) :=
  F i j + if j ∈ B i then d else 0

omit [Fintype J] [DecidableEq I] in
theorem columnAF (F : I → J → ℕ) (B : I → Finset J) (d : ℕ) (j : J) :
    ∑ i, liftAF F B d i j = (∑ i, F i j) + d * loadZ B univ j := by
  unfold liftAF
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  rfl

theorem layerAF (F : I → J → ℕ) (A : I → Finset J) (b : I → ℕ) (c : J → ℕ)
    (d : ℕ) (hd : 0 < d) (ok : ∀ j, ∑ i, F i j ≤ c j) :
    (∃ B : I → Finset J, (∀ i, B i ⊆ A i ∧ (B i).card = b i) ∧
      ∀ j, ∑ i, liftAF F B d i j ≤ c j) ↔ CutZ A b (fun j => (c j - ∑ i, F i j)/d) := by
  rw [← armsZ]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [columnAF,Nat.le_div_iff_mul_le hd,Nat.mul_comm d]
  have := ok j
  omega

def MovesAF (F : I → J → ℕ) (A U : I → Finset J) (d : ℕ) (w : I → J → ℕ) :=
  ∃ τ : I → Equiv.Perm J, (∀ i j, j ∉ A i → τ i j = j) ∧
    ∀ i j, w i j = liftAF F U d i ((τ i).symm j)

theorem permuteAF (F : I → J → ℕ) (A U : I → Finset J) (c : J → ℕ)
    (d : ℕ) (hd : 0 < d) (ok : ∀ j, ∑ i, F i j ≤ c j)
    (base : ∀ i j, j ∈ A i → ∀ l ∈ A i, F i j = F i l) (orig : ∀ i, U i ⊆ A i)
    (cut : CutZ A (fun i => (U i).card) (fun j => (c j - ∑ i, F i j)/d)) :
    ∃ B : I → Finset J, (∀ i, B i ⊆ A i) ∧ (∀ j, ∑ i, liftAF F B d i j ≤ c j) ∧
      MovesAF F A U d (liftAF F B d) := by
  obtain ⟨B,sub,cap⟩ := (layerAF F A _ c d hd ok).mpr cut
  choose τ keep high using fun i => permAA _ _ _ (orig i) (sub i).1 (sub i).2
  refine ⟨B,fun i => (sub i).1,cap,τ,keep,fun i j => ?_⟩
  simp only [liftAF,high,add_left_inj]
  by_cases h : (τ i).symm j ∈ A i
  · apply base i j _ _ h
    by_contra e
    rw [(τ i).symm_apply_eq.mpr (keep i j e).symm] at h
    contradiction
  exact congrArg (F i) (((τ i).apply_symm_apply j).symm.trans (keep i _ h))
end E743.Three
namespace E743.Three
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
theorem fractionalAF (A : I → Finset J) (b : I → ℕ) (c : J → ℕ)
    (L : ℕ) (pos : 0 < L) (v : I → J → ℕ)
    (cell : ∀ i j, v i j ≤ if j ∈ A i then L else 0)
    (row : ∀ i, L * b i ≤ ∑ j, v i j) (col : ∀ j, ∑ i, v i j ≤ L * c j) :
    CutZ A b c := by
  intro S
  apply Nat.le_of_mul_le_mul_left _ pos
  have dist {T : Type} (S : Finset T) (f : T → ℕ) : L * ∑ i ∈ S, f i = ∑ i ∈ S, L * f i := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s h ih => simp only [sum_insert h,Nat.mul_add,ih]
  rw [dist,dist]
  refine (sum_le_sum (s := S) (fun i _ => row i)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rcases le_total (c j) (loadZ A S j) with h|h
  · rw [min_eq_left h]
    exact (sum_le_sum_of_subset (subset_univ S)).trans (col j)
  rw [min_eq_right h]
  refine (sum_le_sum (s := S) (fun i _ => cell i j)).trans ?_
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  exact le_rfl

theorem uniformAF (A : I → Finset J) (b : I → ℕ) (c : J → ℕ)
    (L : ℕ) (pos : 0 < L) (v : I → ℕ) (cell : ∀ i, v i ≤ L)
    (row : ∀ i, L * b i ≤ (A i).card * v i)
    (col : ∀ j, ∑ i, (if j ∈ A i then v i else 0) ≤ L * c j) : CutZ A b c := by
  refine fractionalAF A b c L pos (fun i j => if j ∈ A i then v i else 0) ?_ ?_ col
  · intro i j
    split
    · exact cell i
    · exact le_rfl
  intro i
  rw [← sum_filter,sum_const,smul_eq_mul]
  simpa using row i
end E743.Three
