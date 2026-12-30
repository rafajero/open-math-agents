import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Group.Basic

/-!
# Two disjoint detours in an additive group

Each ordinary index supplies two shifts. A move consumes the index, not just
the shift. A second detour must avoid both indices and the entire intermediate
column of the first. The caller supplies the allowable intermediate sites.
This is a selection lemma, independent of the realization of the moves by trees.

Rafael Jerônimo de Lima e Silva and OpenAI Codex.
-/

namespace PairedDetours

open Finset

variable {V I : Type*} [AddCommGroup V] [DecidableEq V]

omit [AddCommGroup V] in
theorem triple [Fintype V] (A B C : Finset V) :
    A.card + B.card + C.card ≤ (A ∩ B ∩ C).card + 2 * Fintype.card V := by
  have e := card_inter_add_card_union A B
  have f := card_inter_add_card_union (A ∩ B) C
  have g := card_le_univ (A ∪ B)
  have h := card_le_univ (A ∩ B ∪ C)
  omega

/-- One base column simultaneously supports two prescribed translates. -/
theorem place [Fintype V] (S : Finset V) (a b : V)
    (h : 2 * Fintype.card V < 3 * S.card) :
    ∃ x ∈ S, x + a ∈ S ∧ x + b ∈ S := by
  have ht := triple S (S.image (· - a)) (S.image (· - b))
  rw [card_image_of_injective _ sub_left_injective,
      card_image_of_injective _ sub_left_injective] at ht
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (S ∩ S.image (· - a) ∩
    S.image (· - b)).card by omega)
  obtain ⟨hx', hb⟩ := mem_inter.mp hx
  obtain ⟨hxS, ha⟩ := mem_inter.mp hx'
  obtain ⟨y, hy, hy'⟩ := mem_image.mp ha
  obtain ⟨z, hz, hz'⟩ := mem_image.mp hb
  exact ⟨x, hxS, by rw [← hy', sub_add_cancel]; exact hy,
    by rw [← hz', sub_add_cancel]; exact hz⟩

/-- Two disjoint lists of offsets. Doubled offsets in the first list
are distinct, and the second list is obtained by a single translation. -/
structure Offers (I V : Type*) [AddCommGroup V] where
  f : I → V
  g : I → V
  double : Function.Injective (fun i => f i + f i)
  separate : ∀ i j, f i ≠ g j
  gap : ∃ d, ∀ i, g i = f i + d

variable (D : Offers I V)

def Moves (J : Finset I) (x y : V) (i : I) : Prop :=
  i ∈ J ∧ (x + D.f i = y ∨ x + D.g i = y)

def offsets (J : Finset I) : Finset V := J.image D.f ∪ J.image D.g

theorem size (J : Finset I) : (offsets D J).card = 2 * J.card := by
  have hf : Function.Injective D.f := fun i j e => D.double (congrArg (fun a => a + a) e)
  obtain ⟨d, hd⟩ := D.gap
  have hg : Function.Injective D.g := by
    intro i j e
    rw [hd, hd] at e
    exact hf (add_right_cancel e)
  have dis : Disjoint (J.image D.f) (J.image D.g) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, he⟩ := mem_image.mp hz'
    exact D.separate i j he.symm
  unfold offsets
  rw [card_union_of_disjoint dis, card_image_of_injective J hf,
    card_image_of_injective J hg]
  omega

theorem decode {J : Finset I} {u x : V} (hu : u ∈ offsets D J) :
    ∃ i, Moves D J x (x + u) i := by
  rcases mem_union.mp hu with hf | hg
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    exact ⟨i, hi, Or.inl rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    exact ⟨i, hi, Or.inr rfl⟩

def same (J : Finset I) (x y : V) (f g : I → V) : Finset V :=
  (J.filter fun i => x + f i + g i = y).image (fun i => x + f i)

theorem same_bound (J : Finset I) (x y : V) (f g : I → V)
    (h : Function.Injective (fun i => f i + g i)) : (same J x y f g).card ≤ 1 := by
  refine card_image_le.trans (card_le_one.mpr ?_)
  intro i hi j hj
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  rw [add_assoc] at h1 h2
  exact h (add_left_cancel (h1.trans h2.symm))

def diagonal (J : Finset I) (x y : V) : Finset V :=
  (same J x y D.f D.f ∪ same J x y D.f D.g) ∪
  (same J x y D.g D.f ∪ same J x y D.g D.g)

theorem diagonal_bound (J : Finset I) (x y : V) : (diagonal D J x y).card ≤ 4 := by
  have h (f g : I → V) (df dg : V) (hf : ∀ i, f i = D.f i + df)
      (hg : ∀ i, g i = D.f i + dg) : (same J x y f g).card ≤ 1 := by
    apply same_bound
    intro i j e
    change f i + g i = f j + g j at e
    rw [hf, hf, hg, hg, add_add_add_comm (D.f i), add_add_add_comm (D.f j)] at e
    exact D.double (add_right_cancel e)
  obtain ⟨d, hd⟩ := D.gap
  have hf (i : I) : D.f i = D.f i + 0 := (add_zero _).symm
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (h _ _ 0 0 hf hf) (h _ _ 0 d hf hd)))
    ((card_union_le _ _).trans (Nat.add_le_add (h _ _ d 0 hd hf) (h _ _ d d hd hd))))

theorem same_mem (J : Finset I) (x y z : V) (f g : I → V) (i : I)
    (hi : i ∈ J) (e : x + f i = z) (e' : z + g i = y) : z ∈ same J x y f g :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, by rw [e, e']⟩, e⟩

theorem diagonal_mem {J : Finset I} {x y z : V} {i : I}
    (a : Moves D J x z i) (b : Moves D J z y i) : z ∈ diagonal D J x y := by
  rcases a with ⟨hi, e | e⟩ <;> rcases b with ⟨_, t | t⟩
  · exact mem_union_left _ (mem_union_left _ (same_mem J x y z _ _ i hi e t))
  · exact mem_union_left _ (mem_union_right _ (same_mem J x y z _ _ i hi e t))
  · exact mem_union_right _ (mem_union_left _ (same_mem J x y z _ _ i hi e t))
  · exact mem_union_right _ (mem_union_right _ (same_mem J x y z _ _ i hi e t))

theorem gap {α : Type*} [DecidableEq α] (S : Finset α) (a b : α) :
    S.card ≤ (S \ {a,b}).card + 2 := by
  have u' := card_sdiff_add_card_inter S {a,b}
  have t : (S ∩ {a,b}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans card_le_two
  omega

variable [Fintype V]

theorem detour (J : Finset I) (Y : Finset V) (x y : V)
    (h : 2 * Fintype.card V + 4 < 4 * J.card + Y.card) :
    ∃ z ∈ Y, ∃ i j, i ≠ j ∧ Moves D J x z i ∧ Moves D J z y j := by
  let A := (offsets D J).image (fun t => x + t)
  let B := (offsets D J).image (fun t => y - t)
  have ha : A.card = 2 * J.card := by
    exact (card_image_of_injective _ (add_right_injective x)).trans (size D J)
  have hb : B.card = 2 * J.card := by
    exact (card_image_of_injective _ sub_right_injective).trans (size D J)
  have ht := triple A B Y
  have hd := diagonal_bound D J x y
  obtain ⟨z, hz, he⟩ := exists_mem_notMem_of_card_lt_card
    (show (diagonal D J x y).card < (A ∩ B ∩ Y).card by omega)
  obtain ⟨hab, hy⟩ := mem_inter.mp hz
  obtain ⟨haz, hbz⟩ := mem_inter.mp hab
  obtain ⟨u, hu, et⟩ := mem_image.mp haz
  obtain ⟨v, hv, eu⟩ := mem_image.mp hbz
  obtain ⟨i, hi⟩ := decode D (x := x) hu
  obtain ⟨j, hj⟩ := decode D (x := z) hv
  rw [et] at hi
  rw [← eu, sub_add_cancel, eu] at hj
  exact ⟨z, hy, i, j, fun hij => he (diagonal_mem D hi (hij.symm ▸ hj)), hi, hj⟩

/-- The paired result forbids reusing either of the first two indices and
forbids both sites in its column (the other site is supplied by p). -/
theorem pair [DecidableEq I] (p : V → V) (J : Finset I) (Y : Finset V)
    (x y u v : V) (h : 2 * Fintype.card V + 14 < 4 * J.card + Y.card) :
    ∃ z ∈ Y, ∃ w ∈ Y, w ≠ z ∧ w ≠ p z ∧
      ∃ i j k l, i ≠ j ∧ k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
        Moves D J x z i ∧ Moves D J z y j ∧ Moves D J u w k ∧ Moves D J w v l := by
  obtain ⟨z, hz, i, j, hij, hi, hj⟩ := detour D J Y x y (by omega)
  have gj := gap J i j
  have gy := gap Y z (p z)
  obtain ⟨w, hw, k, l, hkl, ⟨hk, ek⟩, ⟨hl, el⟩⟩ :=
    detour D (J \ {i,j}) (Y \ {z,p z}) u v (by omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hw hk hl
  exact ⟨z, hz, w, hw.1, hw.2.1, hw.2.2, i, j, k, l, hij, hkl,
    hk.2.1, hk.2.2, hl.2.1, hl.2.2, hi, hj, ⟨hk.1, ek⟩, ⟨hl.1, el⟩⟩

end PairedDetours
