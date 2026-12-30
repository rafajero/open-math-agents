import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

/-! Erdős 743 · RC16. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Variable endpoints in the step of @kumagi. Finite counting under explicit
port hypotheses. The graph interpretation and probabilistic proof are separate. -/
namespace MovingEnds
open Finset
variable {I V T : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq T]

omit [DecidableEq I] in
theorem bill (A : Finset I) (F : Finset V) (f : I → V)
    (inj : Set.InjOn f (↑A : Set I)) :
    (A.filter fun i => f i ∈ F).card ≤ F.card := by
  apply card_le_card_of_injOn f
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact inj.mono (filter_subset _ _)

omit [DecidableEq T] in
/-- Each candidate uses its own row and may need a second row.
The tag on that second row specifies a leaf. -/
theorem chooseTurn (A used auxiliary : Finset I) (bad : Finset V)
    (tags : Finset T) (w : I → V) (owner : I → I) (tag : I → T)
    (hw : Set.InjOn w (↑A : Set I))
    (ht : ∀ i ∈ A, i ∈ auxiliary → tag i ∈ tags)
    (unique : ∀ i ∈ A, i ∈ auxiliary → ∀ j ∈ A, j ∈ auxiliary →
      owner i = owner j → tag i = tag j → w i = w j)
    (room : used.card + used.card * tags.card + bad.card < A.card) :
    ∃ i ∈ A, i ∉ used ∧ (i ∈ auxiliary → owner i ∉ used) ∧ w i ∉ bad := by
  let B := A.filter fun i => i ∈ auxiliary ∧ owner i ∈ used
  let C := A.filter fun i => w i ∈ bad
  have hb : B.card ≤ used.card * tags.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun i => (owner i, tag i))
    · intro i hi
      obtain ⟨ha,haux,hu⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨hu,ht i ha haux⟩
    · intro i hi j hj e
      obtain ⟨ha,haux,_⟩ := mem_filter.mp hi
      obtain ⟨hb,haux',_⟩ := mem_filter.mp hj
      exact hw ha hb (unique i ha haux j hb haux' (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hc : C.card ≤ bad.card := bill A bad w hw
  by_contra h
  have cover : A ⊆ used ∪ (B ∪ C) := by
    intro i hi
    by_cases u : i ∈ used
    · exact mem_union_left _ u
    by_cases v : i ∈ B
    · exact mem_union_right _ (mem_union_left _ v)
    have ok : i ∈ auxiliary → owner i ∉ used :=
      fun ha hu => v (mem_filter.mpr ⟨hi,ha,hu⟩)
    have c : w i ∈ bad := Classical.byContradiction fun hn => h ⟨i,hi,u,ok,hn⟩
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,c⟩))
  have := card_le_card cover
  have := card_union_le used (B ∪ C)
  have := card_union_le B C
  omega

theorem stepBudget (s r i j u p t : ℕ) (hr : 1 ≤ r) (hi : i < u) (hj : j ≤ p)
    (bound : (2*u+p-2)*(t+1)+r+u+2*p ≤ s+1) :
    (2*i+j)+(2*i+j)*t+(r+i+2*j-1) < s := by
  have he : 2*i+j ≤ 2*u+p-2 := by omega
  have hm := Nat.mul_le_mul_right t he
  rw [Nat.mul_add, Nat.mul_one] at bound
  omega

theorem pairBudget (a r i j u p : ℕ) (hr : 1 ≤ r) (hi : i ≤ u) (hj : j < p)
    (bound : r+3*u+3*p ≤ a+3) :
    (2*i+j)+(r+i+2*j-1) < a := by omega

omit [DecidableEq I] [DecidableEq V] [DecidableEq T] in
theorem endpointCount (sites : Finset V) (rows : Finset I) (slots : Finset T)
    (choices : Finset ℕ) (ends : Finset Bool) (f : V × ℕ → (I × Bool) × T)
    (maps : Set.MapsTo f (↑(sites ×ˢ choices) : Set (V × ℕ))
      (↑((rows ×ˢ ends) ×ˢ slots) : Set ((I × Bool) × T)))
    (inj : Set.InjOn f (↑(sites ×ˢ choices) : Set (V × ℕ)))
    (two : ends.card = 2) (tree : rows.card + 1 = sites.card) :
    choices.card ≤ 2*slots.card := by
  have h := card_le_card_of_injOn f maps inj
  rw [card_product, card_product, card_product, two, Nat.mul_assoc] at h
  by_contra hn
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hn) (show 0 < sites.card by omega)
  have le := Nat.mul_le_mul_right (2 * slots.card) (show rows.card ≤ sites.card by omega)
  omega

end MovingEnds
