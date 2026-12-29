import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Ordered centres of rows with small total defect
Rafael Jerônimo de Lima e Silva with OpenAI Codex.
A continuation of CoreEntry for the step of @kumagi (#371723).
The site count in a suffix controls how many earlier leaves can
have been lost to later centres. The last theorem transports spokes
at distinct centres simultaneously.
-/
namespace RankedCentres
open Finset
variable {V I : Type*}

/-- Earlier sites minus usable leaves. Each non-leaf neighbour
requires at least one edge away from the centre. -/
theorem veto [DecidableEq V] (old leaves : Finset V) (d suffix : ℕ)
    (enough : old.card ≤ leaves.card + 1 + 2*d)
    (lost : (leaves \ old).card ≤ suffix) :
    (old \ leaves).card ≤ 1 + 2*d + suffix := by
  have a := card_sdiff_add_card old leaves
  have b := card_sdiff_add_card leaves old
  rw [union_comm] at b
  omega

/-- For a suffix, the number of earlier edges touching its centres
bounds every set of leaf spokes of one earlier row lost there. -/
theorem charged [DecidableEq V] (old leaves : Finset V)
    (bad : Finset (V × V)) (v : V) (suffix : ℕ)
    (mark : ∀ x ∈ leaves, x ∉ old → (v,x) ∈ bad)
    (bound : bad.card ≤ suffix) :
    (leaves \ old).card ≤ suffix := by
  apply le_trans _ bound
  exact card_le_card_of_injOn (fun x => (v,x))
    (fun x hx => mark x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
    (fun _ _ _ _ e => (Prod.mk.inj e).2)

theorem tail (r q s m B : ℕ) (qr : q ≤ r)
    (width : r + B*(r-q) ≤ s) (room : (B+1)*r + 1 ≤ m+s) :
    B*q + 1 + (r + B*(r-q)) ≤ m+s ∧ r ≤ s := by
  have a : B*q + B*(r-q) = B*r := by
    rw [← Nat.mul_add, Nat.add_sub_of_le qr]
  rw [Nat.add_mul, one_mul] at room
  omega

/-- If the blocks for the second level absorb all early defects,
every later level consists entirely of ordinary stars. -/
theorem firstLayers (m s r q b a cost : ℕ)
    (level : b ≤ r-q) (qr : q ≤ r)
    (width : 2*r ≤ s+q) (padding : a+2*r ≤ s+2*q+b)
    (room : 2*r+cost+1 ≤ m+s) :
    r+(r-q) ≤ s ∧ a+(r-q)+(r-q-b) ≤ s ∧
    q+cost+1 + (r+(r-q)) ≤ m+s := by
  omega

theorem twoDouble (m s r q b : ℕ)
    (h : 2 ≤ r) (hq : 1 ≤ q) (hb : q < r → 1 ≤ b)
    (width : 2*r ≤ s+q) (room : 2*r+6 ≤ m+s) :
    2+2*r ≤ s+2*q+b ∧ 2*r+(2*1+1+2*1)+1 ≤ m+s := by
  by_cases p : q < r
  · have := hb p
    omega
  · omega

/-- A single leaf switch when adjoining the new vertex none. -/
def move [DecidableEq V] (x : V) (y : V) : Option V := if x = y then none else some y

theorem switchInj [DecidableEq V] (x : V) : Function.Injective (move x) := by
  intro a b h
  unfold move at h
  split at h <;> split at h <;> simp_all

/-- Extend a packing coloured by rows. The same injection is used
for both endpoints, and only on rows in the selected set. -/
def replant [DecidableEq V] [DecidableEq I] (S : Finset I) (leaf : I → V)
    (i : I) (x : V) := if i ∈ S then move (leaf i) x else some x

theorem inj [DecidableEq V] [DecidableEq I] (S : Finset I) (leaf : I → V)
    (i : I) : Function.Injective (replant S leaf i) := by
  intro x y e
  by_cases h : i ∈ S
  · simp only [replant,if_pos h] at e
    exact switchInj _ e
  · simpa [replant,h] using e

/-- An old adjacency can disappear only at the removed leaf.
The new adjacency at none is exactly the ray to the centre. -/
theorem row [DecidableEq V] [DecidableEq I] (S : Finset I) (leaf centre : I → V)
    (E : I → V → V → Prop) (i : I)
    (pendant : ∀ j ∈ S, ∀ b, E j (leaf j) b → b = centre j)
    (ne : ∀ j ∈ S, leaf j ≠ centre j)
    {x y : V} (e : E i x y) :
    (replant S leaf i x = some x ∨ (i ∈ S ∧ x = leaf i ∧ y = centre i ∧
      replant S leaf i x = none ∧ replant S leaf i y = some (centre i))) := by
  by_cases h : i ∈ S
  · by_cases eq : leaf i = x
    · subst x
      have t := pendant i h y e
      subst y
      exact .inr ⟨h,rfl,rfl,by simp [replant,move,h],by simp [replant,move,h,ne i h]⟩
    · exact .inl (by simp [replant,move,h,eq])
  · exact .inl (by simp [replant,h])

theorem transport [DecidableEq V] [DecidableEq I] (S : Finset I)
    (leaf centre : I → V) (E : I → V → V → Prop)
    (sym : ∀ j x y, E j x y → E j y x)
    (unique : ∀ i j x y, E i x y → E j x y → i = j)
    (pendant : ∀ j ∈ S, ∀ b, E j (leaf j) b → b = centre j)
    (ne : ∀ j ∈ S, leaf j ≠ centre j)
    (one : ∀ i ∈ S, ∀ j ∈ S, centre i = centre j → i = j)
    (i j : I) (x y u v : V) (e : E i x y) (e' : E j u v)
    (a : replant S leaf i x = replant S leaf j u)
    (b : replant S leaf i y = replant S leaf j v) : i = j := by
  have aux : ∀ x y u v, E i x y → E j u v →
      replant S leaf i x = replant S leaf j u →
      replant S leaf i y = replant S leaf j v → x = u ∨ i = j := by
    intro p q r t ei ej ha hb
    rcases row S leaf centre E i pendant ne ei with hi|⟨hi,_,_,hz,hw⟩ <;>
      rcases row S leaf centre E j pendant ne ej with hj|⟨hj,_,_,hz',hw'⟩
    · rw [hi,hj] at ha
      exact .inl (Option.some.inj ha)
    · rw [hi,hz'] at ha
      contradiction
    · rw [hz,hj] at ha
      contradiction
    · rw [hw,hw'] at hb
      exact .inr (one i hi j hj (Option.some.inj hb))
  rcases aux x y u v e e' a b with rfl|h
  · rcases aux y x v x (sym i _ _ e) (sym j _ _ e') b a with rfl|h
    · exact unique _ _ _ _ e e'
    · exact h
  · exact h

end RankedCentres
