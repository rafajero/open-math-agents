import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

/-! Erdős 743 RC18 · Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Abstract reachability and resource bounds for the step of @kumagi. -/
namespace Protected
open Relation Finset
variable {V I : Type*}

theorem patch (R T : V → V → Prop) (c : V) (changed : V → Prop)
    (same : ∀ x y, R x y → ¬ changed x → T x y) :
    (∀ x, ReflTransGen R x c → ReflTransGen T x c) ↔
    ∀ x, changed x → ReflTransGen R x c → ReflTransGen T x c := by
  constructor
  · exact fun h x _ => h x
  intro h x hx
  induction hx using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbc ih =>
    by_cases e : changed a
    · exact h a e (.head hab hbc)
    · exact .head (same a b hab e) ih

theorem gain (R T : V → V → Prop) (c : V) (changed : V → Prop)
    (same : ∀ x y, T x y → ¬ changed x → R x y)
    (x : V) (old : ¬ ReflTransGen R x c) (new : ReflTransGen T x c) :
    ∃ y, changed y ∧ ¬ ReflTransGen R y c ∧ ReflTransGen T y c := by
  by_contra h
  apply old
  apply (patch T R c changed same).mpr _ x new
  intro y e hy
  exact Classical.byContradiction fun hn => h ⟨y,e,hn,hy⟩

theorem reserve (choices : Finset V) (used : Finset I) (hits : V → I → Prop)
    (unique : ∀ x ∈ choices, ∀ y ∈ choices, ∀ i, hits x i → hits y i → x = y)
    (room : used.card < choices.card) :
    ∃ x ∈ choices, ∀ i ∈ used, ¬ hits x i := by
  classical
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < choices.card by omega)
  obtain ⟨i,_,_⟩ := h x hx
  let _ : Nonempty I := ⟨i⟩
  choose! f hf hh using h
  have le : choices.card ≤ used.card := by
    apply card_le_card_of_injOn f
    · exact fun _ hx => hf _ hx
    · intro x hx y hy eq
      exact unique x hx y hy (f y) (eq ▸ hh x hx) (hh y hy)
  omega

theorem budget (d s r i j u p : ℕ) (hr : 1 ≤ r) (hi : i < u) (hj : j ≤ p)
    (room : d*(u-1)+r+u+3*p ≤ s+1) :
    d*i+j+(r+i+2*j-1) < s := by
  have := Nat.mul_le_mul_left d (show i ≤ u-1 by omega)
  omega

theorem replace [DecidableEq V] (old fresh rest : Finset V) (a b : V)
    (dis : Disjoint old rest) (absent : b ∉ rest)
    (inOld : a ∈ old) (change : fresh = insert b (old.erase a)) :
    Disjoint fresh rest ∧ fresh ∪ rest = insert b ((old ∪ rest).erase a) := by
  have out := Finset.disjoint_left.mp dis inOld
  rw [change]
  constructor
  · exact disjoint_insert_left.mpr ⟨absent,dis.mono_left (erase_subset _ _)⟩
  · ext x
    by_cases h : x = a
    · subst x
      simp [out]
    · simp [h]

end Protected
