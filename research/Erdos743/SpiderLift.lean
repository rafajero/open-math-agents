import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Interval.Set.Basic

/-!
# Simultaneous leaf exchanges for a spanning spider

Erdős 743, AD95. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Given an edge-disjoint packing of the smaller trees off the center,
move a selected family of leaves to the center in a single step. The top graph
can use the vacated edges and the unused spokes. The Walecki realization of
the initial data is a separate mathematical step.
-/

namespace E743.SpiderLift

open scoped Sym2

variable {n : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

abbrev Ix (n : ℕ) := ↥(Set.Icc 2 n)

/-- Initial embeddings, chosen leaves and proposed top graph. -/
structure Plan (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) where
  hub : Fin n
  f : (i : Ix n) → Fin i.val → Fin n
  inj : ∀ i, Function.Injective (f i)
  off : ∀ i : Ix n, i.val < n → ∀ v, f i v ≠ hub
  old : ∀ i j : Ix n, i.val < j.val → j.val < n →
    Disjoint ((T i.val).map (f i)).edgeSet ((T j.val).map (f j)).edgeSet
  active : Ix n → Prop
  small : ∀ i, active i → i.val < n
  x : Ix n → Fin n
  y : Ix n → Fin n
  leaf : ∀ i, active i → ∀ v, ((T i.val).map (f i)).Adj (x i) v ↔ v = y i
  distinct : ∀ i j, active i → active j → y i = y j → i = j
  top : ∀ j : Ix n, j.val = n → ∀ e ∈ ((T j.val).map (f j)).edgeSet,
    (∃ i, active i ∧ e = s(x i, y i)) ∨
    (∃ v, e = s(hub, v) ∧ ∀ i, active i → v ≠ y i)

namespace Plan

variable (p : Plan n T)

open Classical in
noncomputable def move (i : Ix n) (a : Fin i.val) : Fin n :=
  if p.active i ∧ p.f i a = p.x i then p.hub else p.f i a

theorem injective (i : Ix n) : Function.Injective (p.move i) := by
  intro a b eq
  unfold move at eq
  split at eq <;> split at eq
  · rename_i h k
    exact p.inj i (h.2.trans k.2.symm)
  · rename_i h _
    exact (p.off i (p.small i h.1) b eq.symm).elim
  · rename_i _ h
    exact (p.off i (p.small i h.1) a eq).elim
  · exact p.inj i eq

theorem noSpoke (i : Ix n) (hi : i.val < n) (v : Fin n) :
    s(p.hub, v) ∉ ((T i.val).map (p.f i)).edgeSet := by
  intro h
  obtain ⟨_, a, _, _, ha, _⟩ :=
    (SimpleGraph.map_adj' _ _ _ _).mp ((SimpleGraph.mem_edgeSet _).mp h)
  exact p.off i hi a ha

theorem vacated (i : Ix n) (hi : p.active i) :
    s(p.x i, p.y i) ∈ ((T i.val).map (p.f i)).edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr ((p.leaf i hi _).mpr rfl)

theorem oldUnique (i j : Ix n) (hi : i.val < n) (hj : j.val < n)
    {e : Sym2 (Fin n)} (a : e ∈ ((T i.val).map (p.f i)).edgeSet)
    (b : e ∈ ((T j.val).map (p.f j)).edgeSet) : i = j := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (Set.disjoint_left.mp (p.old i j h hj) a b).elim
  · exact Subtype.ext h
  · exact (Set.disjoint_left.mp (p.old j i h hi) b a).elim

theorem classify (i : Ix n) (e : Sym2 (Fin n))
    (h : e ∈ ((T i.val).map (p.move i)).edgeSet) :
    (e ∈ ((T i.val).map (p.f i)).edgeSet ∧
      (p.active i → e ≠ s(p.x i, p.y i))) ∨
    (p.active i ∧ e = s(p.hub, p.y i)) := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨_, u, v, huv, rfl, rfl⟩ :=
      (SimpleGraph.map_adj' _ _ _ _).mp ((SimpleGraph.mem_edgeSet _).mp h)
    have adj : ((T i.val).map (p.f i)).Adj (p.f i u) (p.f i v) :=
      SimpleGraph.map_adj_apply' huv (fun eq => huv.ne (p.inj i eq))
    unfold move
    split
    · rename_i hu
      have a := (p.leaf i hu.1 _).mp (hu.2 ▸ adj)
      have b : p.f i v ≠ p.x i :=
        fun eq => adj.ne (hu.2.trans eq.symm)
      right
      exact ⟨hu.1, by rw [if_neg (fun hv => b hv.2), a]⟩
    · rename_i hu
      split
      · rename_i hv
        have a := (p.leaf i hv.1 _).mp (hv.2 ▸ adj.symm)
        right
        exact ⟨hv.1, by rw [a, Sym2.eq_swap]⟩
      · rename_i hv
        refine Or.inl ⟨(SimpleGraph.mem_edgeSet _).mpr adj, ?_⟩
        intro act eq
        rcases Sym2.eq_iff.mp eq with e | e
        · exact hu ⟨act, e.1⟩
        · exact hv ⟨act, e.2⟩

theorem lowerDisjoint (i j : Ix n) (lt : i.val < j.val) (hj : j.val < n) :
    Disjoint ((T i.val).map (p.move i)).edgeSet
      ((T j.val).map (p.move j)).edgeSet := by
  have hi := lt_trans lt hj
  refine Set.disjoint_left.mpr ?_
  intro e a b
  rcases p.classify i e a with ⟨ha, _⟩ | ⟨ai, rfl⟩ <;>
    rcases p.classify j _ b with ⟨hb, _⟩ | ⟨aj, eq⟩
  · exact Set.disjoint_left.mp (p.old i j lt hj) ha hb
  · exact p.noSpoke i hi _ (eq ▸ ha)
  · exact p.noSpoke j hj _ hb
  · have same : p.y i = p.y j := by
      rcases Sym2.eq_iff.mp eq with e | e
      · exact e.2
      · exact e.2.trans e.1
    have h := p.distinct i j ai aj same
    subst j
    exact lt_irrefl _ lt

theorem topDisjoint (i j : Ix n) (lt : i.val < j.val) (hj : j.val = n) :
    Disjoint ((T i.val).map (p.move i)).edgeSet
      ((T j.val).map (p.move j)).edgeSet := by
  have hi : i.val < n := lt.trans_eq hj
  have hj' : ¬ p.active j := fun h => (ne_of_lt (p.small j h)) hj
  have stable : p.move j = p.f j := by
    funext v
    simp [move, hj']
  rw [stable]
  refine Set.disjoint_left.mpr ?_
  intro e a b
  rcases p.top j hj e b with ⟨k, ak, rfl⟩ | ⟨v, rfl, spare⟩
  · have orig := p.vacated k ak
    rcases p.classify i _ a with ⟨ha, keep⟩ | ⟨_, eq⟩
    · have h := p.oldUnique i k hi (p.small k ak) ha orig
      subst k
      exact keep ak rfl
    · exact p.noSpoke k (p.small k ak) _ (eq ▸ orig)
  · rcases p.classify i _ a with ⟨ha, _⟩ | ⟨ai, eq⟩
    · exact p.noSpoke i hi _ ha
    · apply spare i ai
      rcases Sym2.eq_iff.mp eq with e | e
      · exact e.2
      · exact e.2.trans e.1

include p in
theorem realize : ∃ f : (k : Ix n) → Fin k.val → Fin n, (∀ k, Function.Injective (f k)) ∧
    ∀ k l : Ix n, k.val < l.val →
      Disjoint ((T k.val).map (f k)).edgeSet ((T l.val).map (f l)).edgeSet := by
  refine ⟨p.move, p.injective, ?_⟩
  intro i j lt
  rcases lt_or_eq_of_le j.property.2 with h | h
  · exact p.lowerDisjoint i j lt h
  · exact p.topDisjoint i j lt h

-- The right-hand side of Erdos743.IsPacking specialized to Set.Icc 2 n,
-- unfolded to keep imports small. Definition by the Formal Conjectures authors,
-- FormalConjectures/ErdosProblems/743.lean (Apache 2.0).
include p in
theorem toIsPacking :
    ∃ f : (k : ↥(Set.Icc 2 n)) → Fin k → Fin n,
      (∀ k : ↥(Set.Icc 2 n), Function.Injective (f k)) ∧
      ∀ k l : ↥(Set.Icc 2 n), (k : ℕ) < (l : ℕ) →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := p.realize

end Plan
end E743.SpiderLift
