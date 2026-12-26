import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Interval.Finset.Nat
/- Rafael Jerônimo de Lima e Silva with OpenAI Codex.
   Consecutive windows with holes and forbidden representatives.
   The application to the Walecki construction also uses a separate affine certificate. -/
namespace WindowHall743
open Finset
variable {V : Type} [DecidableEq V]

theorem prefixBound (S : Finset ℕ) (k : ℕ) (large : 2 ≤ k)
    (bounds : ∀ i ∈ S, 2 ≤ i ∧ i ≤ k) :
    S.card + (if k - 1 ∈ S then 0 else 1) ≤ k - 1 + (if k = 2 then 1 else 0) := by
  have sub : S ⊆ Icc 2 k := fun i hi => mem_Icc.mpr (bounds i hi)
  have a := card_le_card sub
  rw [Nat.card_Icc] at a
  by_cases hx : k - 1 ∈ S
  · simp only [if_pos hx]
    omega
  simp only [if_neg hx]
  by_cases hk : k = 2
  · rw [if_pos hk]
    omega
  have s : S ⊆ (Icc 2 k).erase (k-1) := by
    intro i hi
    exact mem_erase.mpr ⟨fun h => hx (h ▸ hi),sub hi⟩
  have b := card_le_card s
  rw [card_erase_of_mem (mem_Icc.mpr (by omega)), Nat.card_Icc] at b
  omega

theorem windowCut (S B : Finset ℕ) (A : ℕ → Finset V) (U : Finset V)
    (hS : S.Nonempty) (lo : ∀ i ∈ S, 2 ≤ i) (apart : Disjoint S B)
    (length : ∀ i ∈ S, i ≤ (A i).card)
    (base : 2 ∈ S → 1 ≤ (A 2 \ U).card)
    (extra : ∀ i ∈ S, i-1 ∈ S → i+1 ≤ (A i ∪ A (i-1)).card)
    (loss : ∀ i ∈ S, (3 ≤ i) →
      ((A i ∪ A (i-1)) ∩ U).card ≤ 2 + (B ∩ Icc 2 (i-2)).card) :
    S.card ≤ (S.biUnion fun i => A i \ U).card := by
  let k := S.max' hS
  have hk : k ∈ S := max'_mem S hS
  have big := lo k hk
  let D := B ∩ Icc 2 (k-2)
  have sep : Disjoint S D := apart.mono_right inter_subset_left
  have bd : ∀ i ∈ S ∪ D, 2 ≤ i ∧ i ≤ k := by
    intro i hi
    rcases mem_union.mp hi with hx|hx
    · exact ⟨lo i hx, le_max' S i hx⟩
    · have h := mem_Icc.mp (mem_inter.mp hx).2
      omega
  have pre := prefixBound (S ∪ D) k big bd
  rw [card_union_of_disjoint sep] at pre
  have localSub (i : ℕ) (hi : i ∈ S) :
      A i \ U ⊆ S.biUnion (fun j => A j \ U) :=
    fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  by_cases eq : k = 2
  · have hs : 2 ∈ S := eq ▸ hk
    have a := (base hs).trans (card_le_card (localSub 2 hs))
    have small : S ⊆ Icc 2 2 := by
      intro i hi
      have e : i ≤ k := le_max' S i hi
      exact mem_Icc.mpr ⟨lo i hi,by omega⟩
    have u := card_le_card small
    rw [Nat.card_Icc] at u
    omega
  have le := loss k hk (by omega)
  change _ ≤ 2 + D.card at le
  rw [if_neg eq] at pre
  by_cases mem : k-1 ∈ S
  · have u := extra k hk mem
    have inc : (A k ∪ A (k-1)) \ U ⊆ S.biUnion (fun i => A i \ U) := by
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      rcases mem_union.mp a with v|v
      · exact localSub k hk (mem_sdiff.mpr ⟨v,b⟩)
      · exact localSub _ mem (mem_sdiff.mpr ⟨v,b⟩)
    have z := card_le_card inc
    have t := card_sdiff_add_card_inter (A k ∪ A (k-1)) U
    omega
  · have absent : k-1 ∉ S ∪ D := by
      intro e
      have v := (mem_union.mp e).resolve_left mem
      have w := mem_Icc.mp (mem_inter.mp v).2
      omega
    rw [if_neg absent] at pre
    have z := card_le_card (localSub k hk)
    have t := card_sdiff_add_card_inter (A k) U
    have r : A k ∩ U ⊆ (A k ∪ A (k-1)) ∩ U :=
      fun x e => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp e).1,(mem_inter.mp e).2⟩
    have v := (card_le_card r).trans le
    have b := length k hk
    omega

theorem assignWindows (S B : Finset ℕ) (A : ℕ → Finset V) (U : Finset V)
    (lo : ∀ i ∈ S, 2 ≤ i) (apart : Disjoint S B)
    (length : ∀ i ∈ S, i ≤ (A i).card)
    (base : 2 ∈ S → 1 ≤ (A 2 \ U).card)
    (extra : ∀ i ∈ S, i-1 ∈ S → i+1 ≤ (A i ∪ A (i-1)).card)
    (loss : ∀ i ∈ S, 3 ≤ i →
      ((A i ∪ A (i-1)) ∩ U).card ≤ 2 + (B ∩ Icc 2 (i-2)).card) :
    ∃ f : S → V, Function.Injective f ∧ ∀ i, f i ∈ A i.val \ U := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : S => A i.val \ U)).mp
  intro s
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  let T := s.image Subtype.val
  have sub : T ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.property
  have e : T.card = s.card := card_image_of_injective _ Subtype.val_injective
  rw [← e]
  refine (windowCut T B A U (ne.image _) (fun i hi => lo i (sub hi))
    (apart.mono_left sub) (fun i hi => length i (sub hi))
    (fun h => base (sub h)) (fun i hi h => extra i (sub hi) (sub h))
    (fun i hi => loss i (sub hi))).trans (card_le_card ?_)
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_biUnion.mpr ⟨i,hi,h⟩

theorem rankTest (e h k : ℕ) :
    min (2 * (e : ℤ) - 1) (2 * ((h : ℤ) - e)) ≤ k ↔
      e ≤ (k + 1) / 2 ∨ h ≤ e + k / 2 := by
  omega

theorem chargedWindows (S B : Finset ℕ) (A : ℕ → Finset V) (U F : Finset V)
    (charge : ℕ → V)
    (lo : ∀ i ∈ S, 2 ≤ i) (apart : Disjoint S B)
    (length : ∀ i ∈ S, i ≤ (A i).card)
    (base : 2 ∈ S → 1 ≤ (A 2 \ U).card)
    (extra : ∀ i ∈ S, i-1 ∈ S → i+1 ≤ (A i ∪ A (i-1)).card)
    (small : F.card ≤ 2) (cover : U ⊆ F ∪ B.image charge)
    (low : ∀ j ∈ B, 2 ≤ j)
    (late : ∀ i ∈ S, 3 ≤ i → ∀ j ∈ B, charge j ∈ A i ∪ A (i-1) → j+2 ≤ i) :
    ∃ f : S → V, Function.Injective f ∧ ∀ i, f i ∈ A i.val \ U := by
  apply assignWindows S B A U lo apart length base extra
  intro i hi big
  have sub : (A i ∪ A (i-1)) ∩ U ⊆ F ∪ (B ∩ Icc 2 (i-2)).image charge := by
    intro v hv
    obtain ⟨ha,hu⟩ := mem_inter.mp hv
    rcases mem_union.mp (cover hu) with h|h
    · exact mem_union_left _ h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have d := late i hi big j hj ha
    exact mem_union_right _ (mem_image.mpr ⟨j,
      mem_inter.mpr ⟨hj,mem_Icc.mpr ⟨low j hj,by omega⟩⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add small card_image_le))

theorem separate (D : Finset V) (P Q R T : Finset ℕ)
    (site row₁ row₂ : ℕ × ℕ → V)
    (room : P.card * Q.card + 2 * (R.card * T.card) < D.card) :
    ∃ v ∈ D, (∀ i ∈ P, ∀ j ∈ Q, v ≠ site (i,j)) ∧
      (∀ i ∈ R, ∀ j ∈ T, v ≠ row₁ (i,j) ∧ v ≠ row₂ (i,j)) := by
  let X := (P ×ˢ Q).image site
  let Y := (R ×ˢ T).image row₁
  let Z := (R ×ˢ T).image row₂
  have a : X.card ≤ P.card * Q.card := card_image_le.trans (le_of_eq (card_product _ _))
  have b : Y.card ≤ R.card * T.card := card_image_le.trans (le_of_eq (card_product _ _))
  have c : Z.card ≤ R.card * T.card := card_image_le.trans (le_of_eq (card_product _ _))
  have h : ¬ D ⊆ X ∪ (Y ∪ Z) := by
    intro hs
    have u := (card_le_card hs).trans (card_union_le X (Y ∪ Z))
    have w := card_union_le Y Z
    omega
  obtain ⟨v,hv,free⟩ := not_subset.mp h
  refine ⟨v,hv,?_,?_⟩
  · intro i hi j hj he
    exact free (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,he.symm⟩))
  · intro i hi j hj
    have e : (i,j) ∈ R ×ˢ T := mem_product.mpr ⟨hi,hj⟩
    exact ⟨fun he => free (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(i,j),e,he.symm⟩))), fun he => free (mem_union_right _
      (mem_union_right _ (mem_image.mpr ⟨(i,j),e,he.symm⟩)))⟩

def diff (m i j : ℕ) : ℕ := if j ≤ i then i-j else i+m-j

theorem collision (m i j k : ℕ) (hj : j < m) (hk : k < m)
    (eq : (j+k)%m = i) : k = diff m i j := by
  unfold diff
  by_cases h : j+k < m
  · rw [Nat.mod_eq_of_lt h] at eq
    split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
  split <;> omega

/-- P,Q are the finite marks and R,T the occupied rows in the two modules. -/
theorem shiftModules (h : ℕ) (P Q R T : Finset ℕ)
    (sites : ∀ j ∈ Q, j < 2*h) (rows : ∀ j ∈ T, j < h)
    (room : P.card * Q.card + 2 * (R.card * T.card) < 2*h) :
    ∃ k < 2*h, Disjoint P (Q.image fun j => (j+k)%(2*h)) ∧
      Disjoint R (T.image fun j => (j+k)%h) := by
  obtain ⟨k,hk,a,b⟩ := separate (range (2*h)) P Q R T
    (fun z => diff (2*h) z.1 z.2) (fun z => diff h z.1 z.2)
    (fun z => diff h z.1 z.2 + h) (by rw [card_range]; exact room)
  have sk := mem_range.mp hk
  refine ⟨k,sk,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro i hi hi'
    obtain ⟨j,hj,he⟩ := mem_image.mp hi'
    exact a i hi j hj (collision _ _ _ _ (sites j hj) sk he)
  · intro i hi hi'
    obtain ⟨j,hj,he⟩ := mem_image.mp hi'
    by_cases e : k < h
    · exact (b i hi j hj).1 (collision _ _ _ _ (rows j hj) e he)
    have f : (j+(k-h))%h = i := by
      rw [Nat.mod_eq_sub_mod (show h ≤ j+k by omega)] at he
      rwa [show j+(k-h) = j+k-h by omega]
    exact (b i hi j hj).2 (by
      have g := collision h i j (k-h) (rows j hj) (by omega) f
      change k = diff h i j + h
      omega)
end WindowHall743
