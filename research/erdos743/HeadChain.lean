import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation

/-! Erdős 743 · RC17 · Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Fixed head, transitions between attachments as in the step of @kumagi.
The component interpretation is separate. -/
namespace HeadChain
open Finset
variable {V I : Type*}

theorem escape (R : V → V → Prop) (x c : V) :
    Relation.ReflTransGen R x c ↔
      ∀ S : Set V, x ∈ S → (∀ a ∈ S, ∀ b, R a b → b ∈ S) → c ∈ S := by
  constructor
  · intro h S hx hc
    induction h with
    | refl => exact hx
    | tail _ hab ih => exact hc _ ih _ hab
  · intro h
    exact h {y | Relation.ReflTransGen R x y} .refl (fun _ ha _ hab =>
      Relation.ReflTransGen.tail ha hab)

theorem choose [DecidableEq V] (heads bad : Finset V) (used : Finset I)
    (blocks : I → Finset V) (b : ℕ) (cap : ∀ i ∈ used, (blocks i).card ≤ b)
    (room : bad.card + used.card*b < heads.card) :
    ∃ w ∈ heads, w ∉ bad ∧ ∀ i ∈ used, w ∉ blocks i := by
  have h : (used.biUnion blocks).card ≤ used.card * b := by
    classical
    clear room
    induction used using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
      rw [biUnion_insert, card_insert_of_notMem hi, Nat.succ_mul]
      have h1 := card_union_le (blocks i) (U.biUnion blocks)
      have h2 := cap i (by simp)
      have h3 := ih (fun j hj => cap j (by simp [hj]))
      omega
  have lt : (bad ∪ used.biUnion blocks).card < heads.card := by
    have := card_union_le bad (used.biUnion blocks)
    omega
  obtain ⟨w,hw,hno⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨w,hw,fun h => hno (mem_union_left _ h),fun i hi h =>
    hno (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h⟩))⟩


/-- Put together the component permutations, keeping the hub outside. -/
theorem glue {K : Type*} (part : V → K) (f g : K → V → V)
    (stable : ∀ x, part (f (part x) x) = part x)
    (stable' : ∀ x, part (g (part x) x) = part x)
    (left : ∀ x, g (part x) (f (part x) x) = x)
    (right : ∀ x, f (part x) (g (part x) x) = x) :
    Function.Bijective (fun x => f (part x) x) := by
  constructor
  · intro x y h
    change f (part x) x = f (part y) y at h
    have e : part x = part y := by rw [← stable x,h,stable y]
    calc
      x = g (part x) (f (part x) x) := (left x).symm
      _ = y := by rw [h,e,left]
  · intro x
    exact ⟨g (part x) x, by dsimp; rw [stable',right]⟩

theorem internal {K : Type*} (part : V → K) (f : K → V → V)
    (R : V → V → Prop) (same : ∀ x y, R x y → part x = part y)
    (preserve : ∀ x y, part x = part y → R x y →
      R (f (part x) x) (f (part x) y)) (x y : V) (h : R x y) :
    R (f (part x) x) (f (part y) y) := by
  rw [← same x y h]
  exact preserve x y (same x y h) h

/-- Off the initial boundary, the only net new contact is at the fresh vertex. -/
theorem net (n : ℕ) (v : ℕ → V) (count : V → ℤ) (delta : ℕ → ℤ)
    (zero : delta 0 = 0)
    (step : ∀ i < n, delta (i+1) = delta i + count (v (i+1)) - count (v i)) :
    delta n + count (v 0) = count (v n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := ih (fun i hi => step i (by omega))
    have := step n (by omega)
    omega

/-- Any simultaneous reassignment omitting x must reach the fresh port c.
Sites are the old contacts with one fixed head. Unchanged contacts may stay. -/
theorem necessary [DecidableEq V] (sites : Finset V) (R : V → V → Prop)
    (x c : V) (hx : x ∈ sites) (f : V → V)
    (inj : Set.InjOn f (↑sites : Set V))
    (target : ∀ a ∈ sites, (f a ∈ sites ∨ f a = c) ∧ f a ≠ x)
    (allowed : ∀ a ∈ sites, f a = a ∨ R a (f a)) :
    Relation.ReflTransGen R x c := by
  classical
  apply (escape R x c).mpr
  intro S xs closed
  by_contra out
  let U := sites.filter (fun a => a ∈ S)
  have ux : x ∈ U := mem_filter.mpr ⟨hx,xs⟩
  have h : U.card ≤ (U.erase x).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hs,hm⟩ := mem_filter.mp ha
      have hf : f a ∈ S := (allowed a hs).elim (fun e => e.symm ▸ hm) (closed a hm _)
      have hu := (target a hs).1.resolve_right (fun e => out (e ▸ hf))
      exact mem_erase.mpr ⟨(target a hs).2,mem_filter.mpr ⟨hu,hf⟩⟩
    · exact inj.mono (filter_subset _ _)
  exact (Nat.not_le_of_lt (card_erase_lt_of_mem ux)) h
end HeadChain
