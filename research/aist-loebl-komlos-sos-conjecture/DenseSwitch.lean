import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Card

/-!
# Switching a vertex inside its class while fixing anchors

Rafael Jeronimo de Lima e Silva (@rafajero) with OpenAI Codex, 2026.
The roles are named by their current sites. E is the set of demands already
processed, including the demands at the new vertex. Same-class edges require
an additional exclusion: exchanging the two ends cannot repair their edge.
Related to degree-sum switching for forest packing (Brandt, Kaul and colleagues).
-/

namespace DenseSwitch
open Finset

variable {V : Type*} [DecidableEq V] {E G : V → V → Prop}
  {M F R C : Finset V} {v w : V}

/-- Count the candidate at the bad edge twice. -/
theorem find_partner (vf : v ∈ F) (vr : v ∈ R)
    (size : F.card + R.card + C.card ≤ M.card) :
    ∃ w ∈ M, w ∉ F ∧ w ∉ R ∧ w ∉ C := by
  have pos : 0 < (F ∩ R).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨vf, vr⟩⟩
  have eq := card_union_add_card_inter F R
  have le := card_union_le (F ∪ R) C
  have cut : ((F ∪ R) ∪ C).card < M.card := by omega
  obtain ⟨w, wm, ok⟩ := exists_mem_notMem_of_card_lt_card cut
  simp only [mem_union, not_or] at ok
  exact ⟨w, wm, ok.1.1, ok.1.2, ok.2⟩

/-- The two tests concern unchanged ends. The third one protects the edge
between the exchanged roles. -/
theorem switch_edges (es : ∀ i j, E i j → E j i) (gs : ∀ i j, G i j → G j i)
    (irr : ∀ i, ¬ E i i)
    (old : ∀ i j, i ≠ v → j ≠ v → E i j → G i j)
    (front : ∀ u, E v u → u ≠ w → G w u)
    (back : ∀ u, E w u → u ≠ v → G v u)
    (pair : E v w → G v w) :
    ∀ i j, E i j → G (Equiv.swap v w i) (Equiv.swap v w j) := by
  intro i j edge
  by_cases iv : i = v
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases jw : j = w
    · subst j
      rw [Equiv.swap_apply_right]
      exact gs _ _ (pair edge)
    have jv : j ≠ v := by rintro rfl; exact irr _ edge
    rw [Equiv.swap_apply_of_ne_of_ne jv jw]
    exact front j edge jw
  by_cases iw : i = w
  · subst i
    rw [Equiv.swap_apply_right]
    by_cases jv : j = v
    · subst j
      rw [Equiv.swap_apply_left]
      exact pair (es _ _ edge)
    have jw : j ≠ w := by rintro rfl; exact irr _ edge
    rw [Equiv.swap_apply_of_ne_of_ne jv jw]
    exact back j edge jv
  rw [Equiv.swap_apply_of_ne_of_ne iv iw]
  by_cases jv : j = v
  · subst j
    rw [Equiv.swap_apply_left]
    exact gs _ _ (front i (es _ _ edge) iw)
  by_cases jw : j = w
  · subst j
    rw [Equiv.swap_apply_right]
    exact gs _ _ (back i (es _ _ edge) iv)
  rw [Equiv.swap_apply_of_ne_of_ne jv jw]
  exact old i j iv jv edge

/-- For a failed insertion, the families contain all forward losses,
reverse losses, and failed partners in the same class, respectively. -/
theorem repair (es : ∀ i j, E i j → E j i) (gs : ∀ i j, G i j → G j i)
    (irr : ∀ i, ¬ E i i) (vm : v ∈ M)
    (old : ∀ i j, i ≠ v → j ≠ v → E i j → G i j)
    (failure : ∃ u, E v u ∧ ¬ G v u)
    (front : ∀ x ∈ M, ∀ u, E v u → x ≠ u → ¬ G x u → x ∈ F)
    (back : ∀ x ∈ M, ∀ u, E x u → v ≠ u → ¬ G v u → x ∈ R)
    (pair : ∀ x ∈ M, E v x → ¬ G v x → x ∈ C)
    (size : F.card + R.card + C.card ≤ M.card) :
    ∃ f : Equiv.Perm V, (∀ x, x ∉ M → f x = x) ∧
      (∀ i j, E i j → G (f i) (f j)) ∧
      ∃ w ∈ M, w ≠ v ∧ f = Equiv.swap v w := by
  obtain ⟨u, eu, gu⟩ := failure
  have vu : v ≠ u := by rintro rfl; exact irr _ eu
  have vf := front v vm u eu vu gu
  have vr := back v vm u eu vu gu
  obtain ⟨w, wm, wf, wr, wc⟩ := find_partner vf vr size
  have ne : w ≠ v := fun h => wf (h.symm ▸ vf)
  refine ⟨Equiv.swap v w, ?_, ?_, w, wm, ne, rfl⟩
  · intro x xm
    exact Equiv.swap_apply_of_ne_of_ne (fun h => xm (h.symm ▸ vm))
      (fun h => xm (h.symm ▸ wm))
  apply switch_edges es gs irr old
  · exact fun t et tw => Classical.byContradiction fun h => wf (front w wm t et (Ne.symm tw) h)
  · exact fun t et tv => Classical.byContradiction fun h => wr (back w wm t et (Ne.symm tv) h)
  · exact fun et => Classical.byContradiction fun h => wc (pair w wm et h)

/-- The reverse loss needs only two slots per forbidden site plus
the excess degrees at those sites. A saved incidence pays for a partner. -/
theorem switch_budget {J L : Finset V} {A B : V → Finset V}
    {p k e s : ℕ} (jk : J.card ≤ k) (lp : L.card ≤ p)
    (front : F ⊆ J.biUnion A) (small : ∀ i ∈ J, (A i).card ≤ p)
    (back : R ⊆ L.biUnion B)
    (degrees : (∑ i ∈ L, (B i).card) + s ≤ 2 * L.card + e)
    (room : k*p + 2*p + e + C.card ≤ M.card + s) :
    F.card + R.card + C.card ≤ M.card := by
  have hf := (card_le_card front).trans card_biUnion_le
  have hr := (card_le_card back).trans card_biUnion_le
  have ht := sum_le_card_nsmul J (fun i => (A i).card) p small
  rw [Nat.nsmul_eq_mul] at ht
  have hk := Nat.mul_le_mul_right p jk
  omega

/-- A family of available exterior sites must contain a site used
by two distinct free rows if the incidence count exceeds its size. -/
theorem two_contacts (X U : Finset V) (A : V → Finset V) (m : ℕ)
    (inside : ∀ x ∈ X, A x ⊆ U) (enough : ∀ x ∈ X, m ≤ (A x).card)
    (strict : U.card < X.card * m) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ∃ u ∈ U, u ∈ A x ∧ u ∈ A y := by
  by_contra h
  have dis : (↑X : Set V).PairwiseDisjoint A := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro u ux uy
    exact h ⟨x, hx, y, hy, ne, u, inside x hx ux, ux, uy⟩
  have ss : X.biUnion A ⊆ U := by
    intro u hu
    obtain ⟨x, hx, ux⟩ := mem_biUnion.mp hu
    exact inside x hx ux
  have ht : (∑ _x ∈ X, m) ≤ ∑ x ∈ X, (A x).card := sum_le_sum enough
  rw [sum_const, Nat.nsmul_eq_mul] at ht
  have le := card_le_card ss
  rw [card_biUnion dis] at le
  exact (not_lt_of_ge (ht.trans le)) strict

/-- With i triples already used, count free incidences and free sites. -/
theorem triple_step {r q i u : ℕ} (base : 3*q ≤ r) (left : i + 2 ≤ q)
    (side : u + 5*q ≤ 3*r + 9) :
    u - i < (r - 2*i) * (q + 1 - i) := by
  have mul := Nat.mul_le_mul_left (r - 2*i) (show 3 ≤ q + 1 - i by omega)
  omega

/-- A forest matching obtained from w ≤ 2m + e has enough edges. -/
theorem forest_pairs {r q b l t m w c e : ℕ}
    (size : 3*q ≤ r) (br : r ≤ b) (few : t < q)
    (count : b ≤ w + l + c) (excess : c + e + 2 ≤ t)
    (cover : w ≤ 2*m + e) : q - l ≤ m := by
  omega

/-- Larger side for a pruning variant: even after deleting up to l-1
matching edges, there are enough disjoint pairs. -/
theorem pruned_pairs {r q b l t m w c e : ℕ}
    (size : 4*q ≤ r) (br : r ≤ b) (few : t < q) (leaves : l ≤ t)
    (count : b ≤ w + l + c) (excess : c + e + 2 ≤ t)
    (cover : w ≤ 2*m + e) : q ≤ m := by
  omega

/-- The first, largest column can go in an unused site. Afterwards at
most max 2 (l-delta) earlier rows are required for any column. -/
theorem two_loss_budgets {r q a b l t d x y : ℕ}
    (large : 5 ≤ q) (size : 3*q ≤ r) (br : r ≤ b)
    (diff : b = a + d) (few : t < q) (leaves : l ≤ t)
    (row : x + l + 1 = t + d) (col : y + d + 1 = l) :
    2 * (y + 2) < b - q ∧ 6 + y ≤ a - 2*(q-l) ∧
      2 * max 2 (l-d) + 4 + x ≤ b - q := by
  omega

/-- When at least q leaves can be paid at the end, either the low
positions have p spare sites or switching works in that class. -/
theorem leaf_budgets {r q p t K : ℕ} (half : 2*r ≤ K)
    (big : q + 5*p ≤ r + 2) (space : 2*q + 4*p ≤ r + 3) (many : q ≤ t)
    (cap : t + 3*p ≤ r + 2) :
    (t + 3*p < r + 2 ∧ (q + p ≤ t ∨ 3*p + t ≤ K-r-q+2)) ∨
    (t + 3*p = r + 2 ∧ q + 2*p ≤ t) := by
  omega

/-- Arithmetic when each later column has at most two anchored
neighbors and at most one earlier neighbor in the remaining forest. -/
theorem variable_budgets {r q p a b l t d x y : ℕ}
    (cap : 5*p + 2*q ≤ r + 3) (br : r ≤ b)
    (diff : b = a + d) (few : t < q) (leaves : l ≤ t)
    (row : x + l + 1 = t + d) (col : y + d + 1 = l) :
    3*p + y ≤ a - 2*(q-l) ∧ 5*p + x ≤ b - q := by
  omega

end DenseSwitch
