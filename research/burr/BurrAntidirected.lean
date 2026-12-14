import UnionCore
import AntiSource

/- L12. The external density theorem is by @ChimdinduDenalexOrakwue,
   Left to Solve PR #207820. See prepare_anti.py for the pinned source.
   The reduction below is independent of the adjacent-hub encoding. -/
namespace BurrP1.Twin.Twelve
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem countArcs (A : V → V → Prop) [DecidableRel A] (U : Finset V) :
    (univ.filter (fun p : ↥U × ↥U => A p.1.val p.2.val)).card =
      ∑ x ∈ U, (Density.out A U x).card := by
  rw [card_filter,Fintype.sum_prod_type,← sum_attach U (fun x => (Density.out A U x).card),attach_eq_univ]
  apply sum_congr rfl
  intro x _
  unfold Density.out
  rw [card_filter,← sum_attach U (fun y => if A x.val y then 1 else 0),attach_eq_univ]

/-- Burr's original threshold, with the target restricted only to antidirected trees. -/
theorem antidirected (k : ℕ) (hk : 2 ≤ k) (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (anti : ∀ v, (∀ u, ¬ T.Adj u v) ∨ (∀ w, ¬ T.Adj v w)) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(k-2)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(k-2)+2 = 2*k-2 by omega]
    exact chi
  obtain ⟨U,lt⟩ := Density.denseCore E.Adj ori ch
  let H : Digraph ↥U := ⟨fun a b => E.Adj a.val b.val⟩
  let inst : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (E.Adj a.val b.val))
  have dense : ((k : ℤ)-2)*(Fintype.card ↥U : ℤ) <
      ((univ.filter (fun p : ↥U × ↥U => H.Adj p.1 p.2)).card : ℤ) := by
    have e : (univ.filter (fun p : ↥U × ↥U => H.Adj p.1 p.2)).card =
        ∑ x ∈ U, (Density.out E.Adj U x).card := countArcs E.Adj U
    rw [e,Fintype.card_coe,show (k : ℤ)-2 = ((k-2 : ℕ) : ℤ) by omega,← Nat.cast_mul]
    exact_mod_cast lt
  obtain ⟨f,fi,fe⟩ := BurrP1.External.anti ↥U H k
    (fun v e => ori _ _ e e) dense T ⟨tree.1,tree.2,anti⟩
  exact ⟨fun v => (f v).val,fun _ _ h => fi (Subtype.ext h),
    fun a b e => sub _ _ (fe a b e)⟩

/-- Remaining obligation for Burr. No diameter or host restrictions. -/
def Mixed : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ContainsSubdigraph D T

theorem viaMixed (remaining : Mixed) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  intro k hk W _ D chi T tree
  by_cases path : ∃ u v w, T.Adj u v ∧ T.Adj v w
  · exact remaining k hk W D chi T tree path
  apply antidirected k hk D chi T tree
  intro v
  by_cases p : ∃ u, T.Adj u v
  · obtain ⟨u,hu⟩ := p
    exact Or.inr (fun w hw => path ⟨u,v,w,hu,hw⟩)
  exact Or.inl (fun u h => p ⟨u,h⟩)

#print axioms countArcs
#print axioms antidirected
#print axioms viaMixed
end BurrP1.Twin.Twelve
