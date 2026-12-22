import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Relation

/-!
# Patching a graph coloring from one prescribed vertex

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
An auxiliary result from work on Erdős 628. No full partition claim.

Use g at i, and either g or f at each other vertex. The old coloring f
is proper off i. The replacement g takes values in the palette but may
contain conflicts. A patch exists exactly when the directed closure of
i contains no entire conflicting edge of g.

For a spanning subgraph J on which g is proper, suppose every proper
coloring of J on K identifies the ends of an edge uv in G. Then u is
reachable in J exactly when u is the source or its color changes.
This holds simultaneously for every such edge with the same f and g.
-/

namespace ColoringPatch
open Finset
variable {V : Type*} {G J : SimpleGraph V} {K : Finset V} {f g : V → ℕ}
  {P : Finset ℕ} {u v : V}

/-- A proper coloring with the allowed palette on the indicated vertex set. -/
def Paint (G : SimpleGraph V) (F : Finset V) (f : V → ℕ) (P : Finset ℕ) :=
  (∀ x ∈ F, f x ∈ P) ∧ (∀ x ∈ F, ∀ y ∈ F, G.Adj x y → f x ≠ f y)

def Trail (G : SimpleGraph V) (K : Finset V) (f g : V → ℕ) (i : V) :=
  Relation.ReflTransGen (fun r s => r ∈ K ∧ s ∈ K ∧ G.Adj r s ∧ g r = f s) i

variable {i : V}

variable [DecidableEq V]
theorem patchIff (pa : Paint G (K.erase i) f P) (colors : ∀ v ∈ K, g v ∈ P) :
    (∃ A ⊆ K, (i ∈ K → i ∈ A) ∧
      Paint G K (fun v => if v ∈ A then g v else f v) P) ↔
    ¬ ∃ u ∈ K, ∃ v ∈ K, G.Adj u v ∧ g u = g v ∧
      Trail G K f g i u ∧ Trail G K f g i v := by
  classical
  constructor
  · rintro ⟨A,_,ini,h⟩ ⟨u,ku,v,kv,e,w,p,q⟩
    have closed (t) (r : Trail G K f g i t) (l : t ∈ K) : t ∈ A := by
      induction r with
      | refl => exact ini l
      | tail _ d ih =>
        by_contra n
        have b := h.2 _ d.1 _ l d.2.2.1
        simp only [if_pos (ih d.1),if_neg n] at b
        exact b d.2.2.2
    have b := h.2 _ ku _ kv e
    simp only [if_pos (closed u p ku),if_pos (closed v q kv)] at b
    exact b w
  intro bad
  let A := K.filter (Trail G K f g i)
  have ini (l : i ∈ K) : i ∈ A := mem_filter.mpr ⟨l,.refl⟩
  have o (v) (l : v ∈ K) (n : v ∉ A) : v ∈ K.erase i :=
    mem_erase.mpr ⟨by rintro rfl; exact n (ini l),l⟩
  have cut (u v) (a : u ∈ A) (k : v ∈ K) (n : v ∉ A) (e : G.Adj u v) : g u ≠ f v :=
    fun w => n (mem_filter.mpr ⟨k,Relation.ReflTransGen.tail (mem_filter.mp a).2
      ⟨(mem_filter.mp a).1,k,e,w⟩⟩)
  refine ⟨A,filter_subset _ _,ini,?_,?_⟩
  · intro v l
    dsimp only
    split
    · exact colors v l
    exact pa.1 v (o v l ‹_›)
  intro u ku v kv e
  dsimp only
  split_ifs with a b b
  · exact fun w => bad ⟨u,ku,v,kv,e,w,(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  · exact cut u v a kv b e
  · exact (cut v u b ku a e.symm).symm
  exact pa.2 u (o u ku a) v (o v kv b) e

theorem simultaneousReach (le : J ≤ G) (pf : Paint G (K.erase i) f P)
    (pg : Paint J K g P) (ku : u ∈ K) (kv : v ∈ K) (uv : G.Adj u v)
    (lock : ∀ h, Paint J K h P → h u = h v) :
    Trail J K f g i u ↔ u = i ∨ f u ≠ g u := by
  classical
  let R := Trail J K f g i
  constructor
  · intro p
    cases p with
    | refl => exact .inl rfl
    | tail _ d =>
      exact .inr (fun h => pg.2 _ d.1 _ d.2.1 d.2.2.1 (d.2.2.2.trans h))
  intro dis
  have src : R i := Relation.ReflTransGen.refl
  let h (w : V) := if R w then g w else f w
  have o (w) (l : w ∈ K) (n : ¬ R w) : w ∈ K.erase i :=
    mem_erase.mpr ⟨fun e => n (e.symm ▸ src),l⟩
  have cut (a b) (l : a ∈ K) (k : b ∈ K) (p : R a) (n : ¬ R b) (e : J.Adj a b) :
      g a ≠ f b := fun w => n (Relation.ReflTransGen.tail p ⟨l,k,e,w⟩)
  have ph : Paint J K h P := by
    constructor
    · intro t l
      simp only [h]
      split
      · exact pg.1 t l
      exact pf.1 t (o t l ‹_›)
    intro a l b k e
    simp only [h]
    split_ifs with p q q
    · exact pg.2 _ l _ k e
    · exact cut a b l k p q e
    · exact (cut b a k l q p e.symm).symm
    exact pf.2 _ (o a l p) _ (o b k q) (le e)
  change R u
  by_contra n
  have w := lock h ph
  by_cases q : R v
  · have d : f u = g v := by simpa [h,n,q] using w
    exact (dis.resolve_left (ne_of_mem_erase (o u ku n))) (d.trans (lock g pg).symm)
  exact pf.2 _ (o u ku n) _ (o v kv q) uv (by simpa [h,n,q] using w)

end ColoringPatch
