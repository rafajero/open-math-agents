import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Leaf deletion and singleton certificates. -/
-- Leaf deletion and singleton certificates by @rafajero with Codex.
-- Feasibility predicate from @kasugan0-haruka, Left to Solve #159108.
namespace LeafCertificate743
open SimpleGraph
open scoped Classical

theorem cut {I W : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i))
    (f : ∀ i, V i → W) (inj : ∀ i, Function.Injective (f i))
    (sep : ∀ i j, i ≠ j → Disjoint ((G i).map (f i)).edgeSet ((G j).map (f j)).edgeSet)
    (l p : ∀ i, V i) (adj : ∀ i, (G i).Adj (l i) (p i)) :
    let e := fun i => s(f i (p i), f i (l i))
    Function.Injective e ∧ ∃ C : I → Set (Sym2 W),
      (∀ i x y, x ≠ l i → y ≠ l i → (G i).Adj x y → s(f i x, f i y) ∈ C i) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (∀ i j, e i ∉ C j) := by
  intro e
  let E := fun i => ((G i).map (f i)).edgeSet
  have mem (i) : e i ∈ E i := map_adj_apply' (adj i).symm ((inj i).ne (adj i).symm.ne)
  have distinct : Function.Injective e := by
    intro i j h
    by_contra ne
    exact Set.disjoint_left.mp (sep i j ne) (mem i) (h.symm ▸ mem j : e i ∈ E j)
  refine ⟨distinct, fun i => E i \ {e i}, ?_, ?_, ?_⟩
  · intro i x y hx hy a
    refine ⟨map_adj_apply' a ((inj i).ne a.ne), ?_⟩
    intro bad
    change s(f i x, f i y) = s(f i (p i), f i (l i)) at bad
    rcases Sym2.eq_iff.mp bad with h | h
    · exact hy (inj i h.2)
    · exact hx (inj i h.1)
  · exact fun i j ne => Set.disjoint_left.mpr fun _ x y =>
      Set.disjoint_left.mp (sep i j ne) x.1 y.1
  · intro i j h
    by_cases eq : i = j
    · subst j
      exact h.2 rfl
    exact Set.disjoint_left.mp (sep i j eq) (mem i) h.1

theorem singletonCard {I E : Type*} [DecidableEq E] {e : I → E}
    (h : Function.Injective e) (S : Finset I) :
    (S.biUnion fun i => ({e i} : Finset E)).card = S.card := by
  have eq : (S.biUnion fun i => ({e i} : Finset E)) = S.image e := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image, eq_comm]
  rw [eq, Finset.card_image_of_injective S h]


-- Adapted update_injective, classify_edge and reattachment argument from
-- @kasugan0-haruka, Left to Solve #159108 (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/pull/159108
private theorem update_injective {V W : Type*} [DecidableEq V] {f : V → W}
    (hf : Function.Injective f) (l : V) (w : W) (fresh : ∀ x, x ≠ l → w ≠ f x) :
    Function.Injective (Function.update f l w) := by
  intro x y h
  by_cases hx : x = l
  · by_cases hy : y = l
    · exact hx.trans hy.symm
    · exact False.elim (fresh y hy (by simpa [hx, Function.update_of_ne hy] using h))
  · by_cases hy : y = l
    · exact False.elim (fresh x hx (by simpa [hy, Function.update_of_ne hx] using h.symm))
    · exact hf (by simpa [Function.update_of_ne hx, Function.update_of_ne hy] using h)

private theorem classify_edge {V W : Type*} [DecidableEq V] (G : SimpleGraph V)
    (l p : V) (hp : p ≠ l) (unique : ∀ v, G.Adj l v → v = p)
    (f : V → W) (w : W) (C : Set (Sym2 W))
    (internal : ∀ x y, x ≠ l → y ≠ l → G.Adj x y → s(f x, f y) ∈ C)
    {e : Sym2 W} (he : e ∈ (G.map (Function.update f l w)).edgeSet) :
    e ∈ C ∨ e = s(f p, w) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    change (G.map (Function.update f l w)).Adj a b at he
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' (Function.update f l w) G a b).mp he
    by_cases hx : x = l
    · subst x
      have hy := unique y hxy
      subst y
      right
      simpa [Function.update_of_ne hp] using (Sym2.eq_swap (a := w) (b := f p))
    · by_cases hy : y = l
      · subst y
        have hxp := unique x hxy.symm
        subst x
        right
        simp [Function.update_of_ne hp]
      · left
        simpa [Function.update_of_ne hx, Function.update_of_ne hy] using internal x y hx hy hxy


/-- Arbitrary finite guest families with one designated pendant edge per guest.
The assignment is free to change both the cores and the options. -/
theorem packing_iff_hall {I W : Type*} [Fintype I] {V : I → Type*}
    (G : ∀ i, SimpleGraph (V i)) (l p : ∀ i, V i)
    (a : ∀ i, (G i).Adj (l i) (p i))
    (unique : ∀ i x, (G i).Adj (l i) x → x = p i) :
    (∃ f : ∀ i, V i → W, (∀ i, Function.Injective (f i)) ∧
      ∀ i j, i ≠ j → Disjoint ((G i).map (f i)).edgeSet ((G j).map (f j)).edgeSet) ↔
    ∃ (f : ∀ i, V i → W) (C : I → Set (Sym2 W)) (A : I → Finset W),
      (∀ i, Function.Injective (f i)) ∧
      (∀ i x y, x ≠ l i → y ≠ l i → (G i).Adj x y → s(f i x, f i y) ∈ C i) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i w, w ∈ A i → ∀ x, x ≠ l i → w ≠ f i x) ∧
      (∀ i w, w ∈ A i → ∀ j, s(f i (p i), w) ∉ C j) ∧
      (∀ S : Finset I, S.card ≤ (S.biUnion fun i =>
        (A i).image fun w => s(f i (p i), w)).card) := by
  constructor
  · rintro ⟨f, inj, sep⟩
    obtain ⟨distinct, C, inside, apart, free⟩ := cut G f inj sep l p a
    refine ⟨f, C, fun i => {f i (l i)}, inj, inside, apart, ?_, ?_, ?_⟩
    · intro i w hw x hx
      rw [Finset.mem_singleton.mp hw]
      exact (inj i).ne (Ne.symm hx)
    · intro i w hw
      rw [Finset.mem_singleton.mp hw]
      exact free i
    · intro S
      simpa only [Finset.image_singleton] using (singletonCard distinct S).symm.le
  rintro ⟨f, C, A, inj, inside, apart, fresh, free, hall⟩
  let D := fun i => (A i).image fun w => s(f i (p i), w)
  obtain ⟨e, einj, he⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp hall
  have avail (i : I) : ∃ w ∈ A i, s(f i (p i), w) = e i := Finset.mem_image.mp (he i)
  choose w hw eqe using avail
  refine ⟨fun i => Function.update (f i) (l i) (w i),
    fun i => update_injective (inj i) _ _ (fresh i _ (hw i)), ?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases classify_edge _ _ _ (a i).symm.ne (unique i) _ _ _ (inside i) hi with hi | hi <;>
    rcases classify_edge _ _ _ (a j).symm.ne (unique j) _ _ _ (inside j) hj with hj | hj
  · exact Set.disjoint_left.mp (apart i j ne) hi hj
  · exact free j _ (hw j) i (hj ▸ hi)
  · exact free i _ (hw i) j (hi ▸ hj)
  · exact ne (einj ((eqe i).symm.trans (hi.symm.trans (hj.trans (eqe j)))))

end LeafCertificate743
