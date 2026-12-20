import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Common extensions of colourings across independent groups
Rafael Jerônimo de Lima e Silva with Codex. Auxiliary result for Erdős 628.
The palette, graph and indexing type can be infinite. Every group must have a
designated vertex seeing every exterior colour, possibly dependent on the
colouring. In this case a single extension deleting at most one vertex per
group is equivalent to uniqueness of the saturated vertex in each group.
This criterion concerns a prescribed exterior colouring. Existence of a
suitable exterior colouring and the graph partition problem remain separate.
-/
namespace CommonExtension

variable {V I C : Type*} (G : SimpleGraph V) (Y : Set V) (M : I → Set V)
  (q : V → C)

def ProperOn (D : Set V) (f : V → C) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y

def Full (x : V) : Prop :=
  ∀ c : C, ∃ y ∈ Y, G.Adj x y ∧ q y = c

def Extends (D : Set V) : Prop :=
  ∃ f : V → C, ProperOn G (Y ∪ D) f ∧ ∀ y ∈ Y, f y = q y

theorem extension_iff {D : Set V} (proper : ProperOn G Y q)
    (stable : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) :
    Extends G Y q D ↔ ∀ x ∈ D, ¬ Full G Y q x := by
  classical
  constructor
  · rintro ⟨f, hf, hq⟩ x hx all
    obtain ⟨y, hy, e, c⟩ := all (f x)
    exact hf x (.inr hx) y (.inl hy) e ((hq y hy).trans c).symm
  intro h
  have miss (x : V) : ∃ c : C, x ∈ D → ∀ y ∈ Y, G.Adj x y → c ≠ q y := by
    by_cases hx : x ∈ D
    · have a := h x hx
      unfold Full at a
      push Not at a
      obtain ⟨c, hc⟩ := a
      exact ⟨c, fun _ y hy e => (hc y hy e).symm⟩
    exact ⟨q x, fun hm => (hx hm).elim⟩
  choose c hc using miss
  let f := fun x => if x ∈ Y then q x else c x
  have old (x) (hx : x ∈ Y) : f x = q x := if_pos hx
  have diff (x) (hx : x ∈ Y ∪ D) (nx : x ∉ Y) (y) (hy : y ∈ Y)
      (e : G.Adj x y) : f x ≠ f y := by
    rw [old y hy, show f x = c x from if_neg nx]
    exact hc x (hx.resolve_left nx) y hy e
  refine ⟨f, ?_, old⟩
  intro x hx y hy e
  by_cases a : x ∈ Y
  · by_cases b : y ∈ Y
    · rw [old x a, old y b]
      exact proper x a y b e
    exact (diff y hy b x a e.symm).symm
  by_cases b : y ∈ Y
  · exact diff x hx a y b e
  exact (stable x (hx.resolve_left a) y (hy.resolve_left b) e).elim

theorem common_iff (O : I → Set V) (proper : ProperOn G Y q)
    (stable : ∀ i, ∀ x ∈ M i, ∀ j, ∀ y ∈ M j, ¬ G.Adj x y)
    (hit : ∀ i, ∃ x ∈ M i, x ∈ O i ∧ Full G Y q x) :
    (∃ b : I → V, (∀ i, b i ∈ M i) ∧
      Extends G Y q {x | ∃ i, x ∈ M i ∧ x ≠ b i}) ↔
    ∀ i, ∃ x ∈ M i, x ∈ O i ∧ Full G Y q x ∧
      ∀ y ∈ M i, Full G Y q y → y = x := by
  have iffB (b : I → V) :
      Extends G Y q {x | ∃ i, x ∈ M i ∧ x ≠ b i} ↔
        ∀ i, ∀ x ∈ M i, Full G Y q x → x = b i := by
    rw [extension_iff G Y q proper (by
      rintro x ⟨i, hx, _⟩ y ⟨j, hy, _⟩
      exact stable i x hx j y hy)]
    constructor
    · exact fun h i x hx a => Classical.byContradiction fun ne => h x ⟨i, hx, ne⟩ a
    · rintro h x ⟨i, hx, ne⟩ a
      exact ne (h i x hx a)
  constructor
  · rintro ⟨b, _, e⟩ i
    obtain ⟨x, hx, ox, a⟩ := hit i
    have only := (iffB b).mp e i
    exact ⟨x, hx, ox, a, fun y hy f => (only y hy f).trans (only x hx a).symm⟩
  intro h
  choose b hb using h
  exact ⟨b, fun i => (hb i).1, (iffB b).mpr fun i => (hb i).2.2.2⟩

end CommonExtension
