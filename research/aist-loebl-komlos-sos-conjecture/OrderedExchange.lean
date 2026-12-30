import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-!
# Simultaneous exchange with prescribed contacts

@rafajero and OpenAI Codex, 2026.
Motivated by Erdos 580 and the protected-row argument of @rafajero.
The Lean statement and reduction of the motivating problem are due to
@timlantin and @PhantasticUniverse. This file imports only Mathlib.
This is a conditional embedding tool, not a proof of the conjecture.
-/

namespace OrderedExchange
open Finset

variable {V : Type*} [LinearOrder V] {R : Finset V} {A : V → Finset V}
  {C : V → V → V → V → Prop} {k : ℕ}

/-- R indexes roles by their old positions. Outside R, menus use only free
positions. All unary requirements including edges to fixed vertices must
already be enforced by the menus. For i < j, C i x j y tests the required
contact at images x and y. It may accept equality since collisions are
excluded separately. -/
structure Certificate (R : Finset V) (A : V → Finset V)
    (C : V → V → V → V → Prop) (k : ℕ) : Prop where
  down : ∀ i ∈ R, ∀ x ∈ A i, x ∈ R → x < i
  keep : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ y, y = j ∨ y ∈ A j → i ≠ y → C i i j y
  spare : ∀ i ∈ R, ∀ f : V → V, (∀ j ∈ R, i < j → f j = j ∨ f j ∈ A j) →
    ∃ T ⊆ A i, k ≤ T.card ∧ ∀ x ∈ T, ∀ j ∈ R, i < j → C i x j (f j)

/-- A valid reassignment on S, avoiding F and respecting all pairs. -/
structure Realizes (S F : Finset V) (A : V → Finset V)
    (C : V → V → V → V → Prop) (f : V → V) : Prop where
  allowed : ∀ i ∈ S, f i = i ∨ f i ∈ A i
  avoids : ∀ i ∈ S, f i ∉ F
  inj : Set.InjOn f S
  respects : ∀ i ∈ S, ∀ j ∈ S, i < j → C i (f i) j (f j)

/-- Covering every processed original position bounds the remaining
obstructions independently of the length of an exchange chain. -/
theorem blocked_bound {S F : Finset V} {f : V → V}
    (h : S ⊆ F ∪ S.image f) : ((F ∪ S.image f) \ S).card ≤ F.card := by
  have h₁ := card_sdiff_add_card_eq_card h
  have h₂ := card_union_le F (S.image f)
  have h₃ : (S.image f).card ≤ S.card := card_image_le
  omega

/-- Any prescribed set of at most k positions can be freed at once.
Every moved role was either requested or displaced by another role. -/
theorem simultaneous (cert : Certificate R A C k) (F : Finset V) (hF : F.card ≤ k) :
    ∃ f, Realizes R F A C f ∧ R ⊆ F ∪ R.image f := by
  suffices aux : ∀ S : Finset V, S ⊆ R →
      ∃ f, Realizes S F A C f ∧ S ⊆ F ∪ S.image f from aux R (by exact Subset.rfl)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub
    by_cases hn : S.Nonempty
    · let i := S.min' hn
      have hi : i ∈ S := min'_mem S hn
      have hiR := sub hi
      let L := S.erase i
      have lr : L ⊆ R := (erase_subset i S).trans sub
      have gt : ∀ j ∈ L, i < j := by
        intro j hj
        obtain ⟨hne, hm⟩ := mem_erase.mp hj
        exact lt_of_le_of_ne (S.min'_le j hm) (Ne.symm hne)
      have ni : i ∉ L := notMem_erase i S
      obtain ⟨f, hf, hc⟩ := ih L (erase_ssubset hi) lr
      let B := F ∪ L.image f
      obtain ⟨z, hz, safe, stayed, edge⟩ : ∃ z, (z = i ∨ z ∈ A i) ∧ z ∉ B ∧
          (i ∉ B → z = i) ∧ ∀ j ∈ L, C i z j (f j) := by
        by_cases blk : i ∈ B
        · let g : V → V := fun j => if j ∈ L then f j else j
          obtain ⟨T, ta, tk, tc⟩ := cert.spare i hiR g (by
            intro j _ _
            by_cases hj : j ∈ L
            · simpa only [g, if_pos hj] using hf.allowed j hj
            · exact Or.inl (if_neg hj))
          have bound : (B \ L).card ≤ k := (blocked_bound hc).trans hF
          have ib : i ∈ B \ L := mem_sdiff.mpr ⟨blk, ni⟩
          have small : ((B \ L).erase i).card < T.card :=
            lt_of_lt_of_le (card_erase_lt_of_mem ib) (bound.trans tk)
          obtain ⟨x, xt, xn⟩ := exists_mem_notMem_of_card_lt_card small
          refine ⟨x, Or.inr (ta xt), ?_, fun h => (h blk).elim, ?_⟩
          · intro xb
            apply xn
            refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨xb, ?_⟩⟩
            · intro eq
              subst x
              exact lt_irrefl i (cert.down i hiR i (ta xt) hiR)
            · intro xl
              exact lt_asymm (gt x xl) (cert.down i hiR x (ta xt) (lr xl))
          · intro j hj
            simpa only [g, if_pos hj] using tc x xt j (lr hj) (gt j hj)
        · refine ⟨i, Or.inl rfl, blk, fun _ => rfl, ?_⟩
          intro j hj
          apply cert.keep i hiR j (lr hj) (gt j hj) _ (hf.allowed j hj)
          exact fun e => blk (mem_union_right _ (mem_image.mpr ⟨j, hj, e.symm⟩))
      let p : V → V := Function.update f i z
      have pi : p i = z := Function.update_self _ _ _
      have pl : ∀ j ∈ L, p j = f j := fun _ hj =>
        Function.update_of_ne (mem_erase.mp hj).1 _ _
      have splitS : ∀ j ∈ S, j = i ∨ j ∈ L := by
        intro j hj
        exact or_iff_not_imp_left.mpr fun ne => mem_erase.mpr ⟨ne,hj⟩
      have diff : ∀ j ∈ L, p i ≠ p j := by
        intro j hj e
        rw [pi, pl j hj] at e
        exact safe (mem_union_right _ (mem_image.mpr ⟨j, hj, e.symm⟩))
      refine ⟨p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        rcases splitS j hj with rfl | h
        · rw [pi]
          exact hz
        · rw [pl j h]
          exact hf.allowed j h
      · intro j hj
        rcases splitS j hj with rfl | h
        · rw [pi]
          exact fun h => safe (mem_union_left _ h)
        · rw [pl j h]
          exact hf.avoids j h
      · intro j hj m hm e
        rcases splitS j hj with rfl | a <;> rcases splitS m hm with rfl | b
        · rfl
        · exact (diff _ b e).elim
        · exact (diff _ a e.symm).elim
        · rw [pl j a, pl m b] at e
          exact hf.inj a b e
      · intro j hj m hm jlt
        have ml : m ∈ L := mem_erase.mpr ⟨(lt_of_le_of_lt (S.min'_le j hj) jlt).ne', hm⟩
        rw [pl m ml]
        rcases splitS j hj with rfl | a
        · rw [pi]
          exact edge m ml
        · rw [pl j a]
          exact hf.respects j a m ml jlt
      · intro j hj
        have old : j ∈ B ∨ p j = j := by
          rcases splitS j hj with rfl | a
          · exact or_iff_not_imp_left.mpr fun h => pi.trans (stayed h)
          · exact Or.inl (hc a)
        rcases old with h | e
        · rcases mem_union.mp h with a | b
          · exact mem_union_left _ a
          · obtain ⟨x, xl, e⟩ := mem_image.mp b
            exact mem_union_right _ (mem_image.mpr ⟨x, mem_of_mem_erase xl, (pl x xl).trans e⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨j,hj,e⟩)
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨id, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩

/-- In a rooted forest ordered children first, at most one later vertex
can impose a nontrivial test. Check each of its images separately. -/
theorem of_forest
    (down : ∀ i ∈ R, ∀ x ∈ A i, x ∈ R → x < i)
    (keep : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ y, y = j ∨ y ∈ A j → i ≠ y → C i i j y)
    (base : ∀ i ∈ R, k ≤ (A i).card)
    (parent : ∀ i ∈ R, ∃ p, ∀ j ∈ R, i < j → j ≠ p →
      ∀ x ∈ A i, ∀ y, y = j ∨ y ∈ A j → C i x j y)
    (localTest : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ y, y = j ∨ y ∈ A j →
      ∃ T ⊆ A i, k ≤ T.card ∧ ∀ x ∈ T, C i x j y) :
    Certificate R A C k := by
  refine ⟨down, keep, ?_⟩
  intro i hi f hf
  obtain ⟨p, hp⟩ := parent i hi
  by_cases h : p ∈ R ∧ i < p
  · obtain ⟨T, ta, size, ok⟩ := localTest i hi p h.1 h.2 _ (hf p h.1 h.2)
    refine ⟨T, ta, size, ?_⟩
    intro x hx j hj ij
    by_cases e : j = p
    · subst j
      exact ok x hx
    · exact hp j hj ij e x (ta hx) _ (hf j hj ij)
  · refine ⟨A i, Subset.rfl, base i hi, ?_⟩
    intro x hx j hj ij
    have ne : j ≠ p := fun e => h (e ▸ (show j ∈ R ∧ i < j from ⟨hj, ij⟩))
    exact hp j hj ij ne x hx _ (hf j hj ij)

/-- For arbitrary contact graphs, an additive bound on losses suffices.
B i j y lists exceptions in the menu of i when j receives image y. -/
theorem of_losses (B : V → V → V → Finset V) (d : V → V → ℕ)
    (down : ∀ i ∈ R, ∀ x ∈ A i, x ∈ R → x < i)
    (keep : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ y, y = j ∨ y ∈ A j → i ≠ y → C i i j y)
    (safe : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ y, y = j ∨ y ∈ A j →
      (B i j y).card ≤ d i j ∧ ∀ x ∈ A i, x ∉ B i j y → C i x j y)
    (budget : ∀ i ∈ R, k + ∑ j ∈ R.filter (i < ·), d i j ≤ (A i).card) :
    Certificate R A C k := by
  refine ⟨down, keep, ?_⟩
  intro i hi f hf
  let J := R.filter (i < ·)
  let D := J.biUnion (fun j => B i j (f j))
  have bound : D.card ≤ ∑ j ∈ J, d i j := by
    apply le_trans (card_biUnion_le (s := J) (t := fun j => B i j (f j)))
    apply sum_le_sum
    intro j hj
    obtain ⟨jr, ij⟩ := mem_filter.mp hj
    exact (safe i hi j jr ij _ (hf j jr ij)).1
  refine ⟨A i \ D, sdiff_subset, ?_, ?_⟩
  · have b : k + ∑ j ∈ J, d i j ≤ (A i).card := budget i hi
    have := card_le_card_sdiff_add_card (s := A i) (t := D)
    omega
  · intro x hx j jr ij
    obtain ⟨xa, xd⟩ := mem_sdiff.mp hx
    apply (safe i hi j jr ij _ (hf j jr ij)).2 x xa
    intro bad
    exact xd (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨jr, ij⟩, bad⟩)

/-- Install a new family of labelled requests after a single exchange.
The lists encode the requests' own constraints against the fixed exterior.
Cross-edges to moving roles require an additional compatibility check. -/
theorem extend_hall {ι : Type*} [Fintype ι] (cert : Certificate R A C k)
    (L : ι → Finset V) (size : Fintype.card ι ≤ k)
    (hall : ∀ s : Finset ι, s.card ≤ (s.biUnion L).card) :
    ∃ g : ι → V, Function.Injective g ∧ (∀ i, g i ∈ L i) ∧
      ∃ f, Realizes R (univ.image g) A C f := by
  obtain ⟨g, inj, good⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have small : (univ.image g).card ≤ k :=
    card_image_le.trans (by simpa using size)
  obtain ⟨f, ok, _⟩ := simultaneous cert _ small
  exact ⟨g, inj, good, f, ok⟩

/-- Graph interpretation. E is the required relation on original positions,
G the host relation, and D contains the fixed exterior positions. -/
theorem preserve_edges (E G : V → V → Prop) (D : Finset V)
    (symE : ∀ x y, E x y → E y x) (symG : ∀ x y, G x y → G y x)
    (cert : Certificate R A (fun i x j y => x = y ∨ (E i j → G x y)) k)
    (outside : ∀ i ∈ R, ∀ x, x = i ∨ x ∈ A i → x ∉ D ∧ ∀ d ∈ D, E i d → G x d)
    (F : Finset V) (hF : F.card ≤ k) :
    ∃ f : V → V, Set.InjOn f R ∧ (∀ i ∈ R, f i ∉ F ∪ D) ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → E i j → G (f i) (f j)) ∧
      (∀ i ∈ R, ∀ d ∈ D, E i d → G (f i) d) := by
  obtain ⟨f, h, _⟩ := simultaneous cert F hF
  refine ⟨f, h.inj, ?_, ?_, ?_⟩
  · intro i hi bad
    exact (mem_union.mp bad).elim (h.avoids i hi) (outside i hi _ (h.allowed i hi)).1
  · have forward : ∀ i ∈ R, ∀ j ∈ R, i < j → E i j → G (f i) (f j) := by
      intro i hi j hj ij
      exact (h.respects i hi j hj ij).resolve_left fun eq => ij.ne (h.inj hi hj eq)
    intro i hi j hj ne e
    rcases lt_or_gt_of_ne ne with ij | ji
    · exact forward i hi j hj ij e
    · exact symG _ _ (forward j hj i hi ji (symE _ _ e))
  · intro i hi
    exact (outside i hi _ (h.allowed i hi)).2

omit [LinearOrder V] in
/-- A local obstruction. To use old position i for a new role, an
injective reassignment moving only role i would have to place it outside
the old set, with both of its prescribed contacts. -/
theorem no_single (G : V → V → Prop) {i a b : V} (hi : i ∈ R)
    (ha : a ∈ R) (hb : b ∈ R) (na : a ≠ i) (nb : b ≠ i)
    (blocked : ∀ z, z ∉ R → G a z → G b z → False)
    (f : V → V) (inj : Set.InjOn f R) (free : ∀ x ∈ R, f x ≠ i)
    (fix : ∀ x ∈ R, x ≠ i → f x = x)
    (ca : G (f a) (f i)) (cb : G (f b) (f i)) : False := by
  have out : f i ∉ R := by
    intro h
    have e := fix (f i) h (free i hi)
    exact free i hi (inj h hi e)
  rw [fix a ha na] at ca
  rw [fix b hb nb] at cb
  exact blocked (f i) out ca cb

end OrderedExchange
