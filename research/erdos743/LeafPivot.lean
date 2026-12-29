import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# A pivot without initial stars
Rafael Jerônimo de Lima e Silva with OpenAI Codex.
For the tree packing step of @kumagi (#371723), following TriplePivot.lean
and the sibling proof of @Furanmai (#372263).

In a decomposition of K_(2t+2), the blocked exterior sites have just two
distinguished trees H and J(x). H spans. All other trees use x as a leaf
when present. If J(x) has a leaf at x outside the two parents, move it to
copy B and use the freed vertex as a bridge. This file formalizes the
counting argument and local rules. Deriving the signatures from a packing
and constructing the embeddings are separate combinatorial arguments.
-/

namespace LeafPivot
open Finset
variable {V I : Type*}

/-- Parent pointers and a single additional edge cover at most a triangle. -/
theorem sparse (s : Finset V) (up : V → V) (a b : V)
    (cover : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      up x = y ∨ up y = x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    s.card ≤ 3 := by
  classical
  let f (x : V) := (x, up x)
  let g (x : V) := (up x, x)
  have sub : s.offDiag ⊆ (s.image f ∪ s.image g) ∪ {(a,b),(b,a)} := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
    rcases cover x hx y hy hne with e | e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,hx,by simp [f,e]⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,hy,by simp [g,e]⟩))
    · simp
    · simp
  have h := card_le_card sub
  rw [offDiag_card] at h
  have h₁ := card_union_le (s.image f ∪ s.image g) ({(a,b),(b,a)} : Finset (V × V))
  have h₂ := card_union_le (s.image f) (s.image g)
  have h₃ : (s.image f).card ≤ s.card := card_image_le
  have h₄ : (s.image g).card ≤ s.card := card_image_le
  have h₅ : ({(a,b),(b,a)} : Finset (V × V)).card ≤ 2 := by
    simpa using card_insert_le (a,b) ({(b,a)} : Finset (V × V))
  by_contra! he
  have := Nat.mul_le_mul_right s.card (show 4 ≤ s.card by omega)
  omega

/-- Outside H and T₂ at least one endpoint is internal. Its colour
must be J, in which the other endpoint cannot be a movable leaf. -/
theorem exceptions (s : Finset V) (up : V → V) (a b : V)
    (c : V → V → I) (J : V → I) (internal : V → I → Prop)
    (spec : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ¬ (up x = y ∨ up y = x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      let i := c x y
      (internal x i ∨ internal y i) ∧
      (internal x i → i = J x) ∧ (internal y i → i = J y) ∧
      (i = J x → internal y i) ∧ (i = J y → internal x i) ∧
      (i = J x → i = J y → False)) : s.card ≤ 3 := by
  apply sparse s up a b
  intro x hx y hy ne
  by_contra hn
  obtain ⟨h,l,r,u,v,z⟩ := spec x hx y hy ne hn
  rcases h with h | h
  · exact z (l h) (r (u (l h)))
  · exact z (l (v (r h))) (r h)

theorem pivot (s bad : Finset V) (p q : V) (k : V → ℕ) (t : ℕ)
    (ht : 6 ≤ t) (hs : s.card = 2*t+2)
    (mass : ∑ x ∈ s, k x = (t+1)*(2*t+3)-1)
    (few : bad.card ≤ 3) :
    ∃ x ∈ s, t+3 ≤ k x ∨ (t+2 ≤ k x ∧ x ≠ p ∧ x ≠ q ∧ x ∉ bad) := by
  classical
  by_contra hn
  let r := insert p (insert q bad)
  have hr : r.card ≤ 5 := by
    have h₁ := card_insert_le q bad
    have h₂ := card_insert_le p (insert q bad)
    unfold r
    omega
  have le : ∀ x ∈ s, k x ≤ t+1 + if x ∈ r then 1 else 0 := by
    intro x hx
    split
    · by_contra! e
      exact hn ⟨x,hx,.inl (by omega)⟩
    next h =>
      simp only [r, mem_insert, not_or] at h
      by_contra! e
      exact hn ⟨x,hx,.inr ⟨by omega,h.1,h.2.1,h.2.2⟩⟩
  have sum := sum_le_sum le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, hs] at sum
  have sub : (s.filter (· ∈ r)).card ≤ r.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  have lim : (∑ x ∈ s, k x) ≤ (2*t+2)*(t+1)+5 := by
    apply le_trans sum
    simpa using Nat.add_le_add_left (sub.trans hr) ((2*t+2)*(t+1))
  have poly : (t+1)*(2*t+3) = (2*t+2)*(t+1)+t+1 := by ring
  omega

theorem units (s : Finset I) (w : I → ℕ) (t : ℕ)
    (pos : ∀ i ∈ s, 1 ≤ w i) (size : s.card = t)
    (total : (∑ i ∈ s, w i) + (t+1) = 2*t+1) : ∀ i ∈ s, w i = 1 := by
  classical
  intro i hi
  have h : (s.erase i).card ≤ ∑ j ∈ s.erase i, w j := by
    simpa using (sum_le_sum (s := s.erase i) (f := fun _ => 1) (g := w)
      fun j hj => pos j (mem_erase.mp hj).2)
  have h₁ := sum_erase_add s w hi
  have h₂ := card_erase_of_mem hi
  have h₃ := pos i hi
  omega

/-- The columns of the leaf move are ordinary A, ordinary C, first
parent, second parent, bridge. The triangle AB, AC, BC gives respectively
the double star, subdivision and moved leaf. -/
inductive Role
  | old | dbl | sub | top
  deriving DecidableEq

open Role

def edge (i : Fin 5) (j : Fin 3) : Role :=
  if i = 0 then (if j = 0 then old else if j = 1 then dbl else sub)
  else if i = 1 then (if j = 0 then dbl else if j = 1 then sub else old)
  else if i = 2 then (if j = 0 then dbl else if j = 1 then top else old)
  else if i = 3 then (if j = 0 then top else if j = 1 then dbl else old)
  else (if j = 0 then dbl else sub)

theorem moveRule :
    (∀ i : Fin 5, (∃! j : Fin 3, edge i j = dbl) ∧
      (i ≠ 4 → ∃! j : Fin 3, edge i j = old) ∧
      (i.val < 2 → ∃! j : Fin 3, edge i j = sub) ∧
      (i = 2 ∨ i = 3 → ∃! j : Fin 3, edge i j = top)) ∧
      edge 4 1 = sub ∧ edge 4 2 = sub := by
  unfold ExistsUnique
  decide

theorem counts (a c t : ℕ) (ha : a = t) (hc : c = t+1) (ht : 4 ≤ t) :
    (c-3)+2 = t ∧ a+1 = t+1 ∧ c-3 = t-2 ∧ a+c = 2*t+1 := by omega

/-- Root first at the prescribed parent whenever possible. If e is the total
excess on r rich exterior sites, their outgoing budget is r*(v+4)-e.
The other two sites can each supply at most v+2 units of excess. -/
theorem envelope (r e t v : ℕ)
    (globalMass : t ≤ e+2*(v+2))
    (forests : r*r + 2*e ≤ r + 2*r*(v+4) + 2) :
    8*t ≤ 16*(v+2)+8+(2*v+9)*(2*v+9) := by
  have key : 4*r*(2*v+9) ≤ 4*(r*r)+(2*v+9)*(2*v+9) := by
    rcases le_total (2*r) (2*v+9) with h | h
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]
      have eq : 4*(r*r)+(2*r+d)*(2*r+d) = 4*r*(2*r+d)+d*d := by ring
      omega
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
      have eq : 4*(r*r)+(2*v+9)*(2*v+9) = 4*r*(2*v+9)+d*d := by
        calc
          _ = (2*r)*(2*r)+(2*v+9)*(2*v+9) := by ring
          _ = 2*(2*r)*(2*v+9)+d*d := by rw [hd]; ring
          _ = _ := by ring
      omega
  have eq : 4*r*(2*v+9) = 4*(r+2*r*(v+4)) := by ring
  omega

end LeafPivot
