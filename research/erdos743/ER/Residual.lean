import FormalConjectures.ErdosProblems.«743»

/-!
# Assigning the remaining Walecki rows after repairs

Rafael Jerônimo de Lima e Silva with OpenAI Codex, December 2026.

The argument extends the nested lists in E743-554 and AD39.
The key is the length-pair index. Available rows are the type V.
The geometry giving the bounds is a separate, written argument.
No theorem here claims the full tree packing conjecture.
-/

namespace E743.ER03

open Finset

variable {I V : Type*} [Fintype I] [Fintype V]

/-- Assign different rows from possibly non-nested lists. It suffices
to control short indices from below and the missing rows at large
indices from above. The cardinalities of the two sides are equal. -/
theorem residualRows (key : I → ℕ) (A : I → Finset V) (R M T : ℕ)
    (inj : Function.Injective key) (cut : ∀ i, R < key i)
    (equal : Fintype.card I = Fintype.card V)
    (low : ∀ i, key i ≤ M → key i ≤ (A i).card + R)
    (high : ∀ i, M < key i → Fintype.card V ≤ (A i).card + (T - key i))
    (tail : ∀ i, M < key i →
      T - key i ≤ (univ.filter (fun j => key i < key j)).card) :
    ∃ f : I → V, Function.Bijective f ∧ ∀ i, f i ∈ A i := by
  classical
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion A).card := by
    intro S
    by_cases ne : S.Nonempty
    · obtain ⟨i, hi, hm⟩ := S.exists_max_image key ne
      have sub : A i ⊆ S.biUnion A := fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
      apply le_trans _ (card_le_card sub)
      by_cases small : key i ≤ M
      · have into : S.image key ⊆ Ioc R (key i) := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
          exact mem_Ioc.mpr ⟨cut j, hm j hj⟩
        have bound := card_le_card into
        rw [card_image_of_injective _ inj, Nat.card_Ioc] at bound
        have := low i small
        omega
      · let U := univ.filter (fun j => key i < key j)
        have sep : Disjoint S U := by
          refine disjoint_left.mpr ?_
          intro j hj hu
          exact Nat.not_lt_of_ge (hm j hj) (mem_filter.mp hu).2
        have bound := card_le_univ (S ∪ U)
        rw [card_union_of_disjoint sep] at bound
        have b : T - key i ≤ U.card := tail i (by omega)
        have := high i (by omega)
        omega
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f, hf, hA⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, equal⟩, hA⟩

/-- Counting the lost options by their projections. -/
theorem escape {X Y : Type*} (S : Finset X) (B : Finset Y) (f : X → Y)
    (inj : Set.InjOn f (↑S : Set X)) (room : B.card < S.card) :
    ∃ x ∈ S, f x ∉ B := by
  classical
  by_contra! bad
  have sub : S.image f ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact bad x hx
  have h := card_le_card sub
  rw [card_image_of_injOn inj] at h
  omega

/-- One occupied row cannot eliminate two distinct second-phase choices. -/
theorem oppositeRows (s v b c : ℤ) (neg : s - b < 0) (pos : 0 < 3*b + v)
    (neg' : s - c < 0) (pos' : 0 < 3*c + v)
    (y : ℤ) (hb : y = s - b ∨ y = 3*b + v)
    (hc : y = s - c ∨ y = 3*c + v) : b = c := by
  omega

theorem firstSwap (u h a D : ℤ) (hu : 1 ≤ u) (hh : 1000*u ≤ h)
    (ha : 3*u ≤ a) (ha' : a ≤ 54*u)
    (hd : -(3*u+1) ≤ D) (hd' : D ≤ 3*u+1) :
    let b := 3*a+1-D
    let E := 3*b-a+1
    a < b ∧ 2*b+2 ≤ h/2 ∧ 3*a-b+1 = D ∧ E = 8*a+4-3*D ∧
      D < E ∧ 0 < E ∧ E ≤ h/2-2 ∧ 2*b+2 < h-(a+b+2) := by
  dsimp
  omega

theorem secondSwap (u h i b x v D : ℤ) (hu : 1 ≤ u) (hh : 1000*u ≤ h)
    (hi : 1 ≤ i) (hi' : i ≤ 11*u) (hb : 17*u ≤ b) (hb' : b ≤ 152*u)
    (hx : -i-4 ≤ 2*x) (hx' : 2*x ≤ i)
    (hv : -i-4 ≤ 2*v) (hv' : 2*v ≤ i)
    (line : D = x-2-b-i ∨ D = x-2-b+i+1) :
    let E := 3*b+v+3
    i < 2*b+2 ∧ 2*b+2 ≤ h/2 ∧ -(h/2-2) ≤ D ∧ D < 0 ∧
      0 < E ∧ E ≤ h/2-2 ∧ 2*b+2 < h-(b+i+5) := by
  dsimp
  omega

theorem twoDescents (h u k j l : ℕ) (hu : 0 < u) (hh : 1000*u ≤ h)
    (hk : 5*k ≤ 4*h)
    (hj : j ≤ max 1 (3*k+10-2*h) + 66*u+6)
    (hl : l ≤ max 1 (3*j+10-2*h) + 66*u+6) :
    2*j ≤ h ∧ 4*l ≤ h := by
  omega

theorem donorRoom (h t b r : ℕ) (ht : 0 < t) (hh : 1000*t ≤ h)
    (hb : 3*b ≤ 2*h+1) (hr : h ≤ r + (b+1)/2) :
    2*(2*t+2)+1 ≤ r := by
  omega

end E743.ER03
