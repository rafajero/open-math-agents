import FillOne
namespace BurrP1.Twin.One
open Finset SimpleGraph JointEdge Half
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

variable {i j : ℕ}

omit [DecidableEq V] in
theorem oneBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (hb : r ≤ 2*(univ.filter fun z => (d z).isRight).card+2)
    (ha : s ≤ 2*(univ.filter fun z => (d z).isLeft).card+2)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t+(i+j) := by simpa [Tree,Shape,Base] using Fintype.card_congr e
  have room : r+s ≤ t := by simpa using Fintype.card_le_of_surjective d onto
  let M := t+r+s+i+j
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨Z,g⟩ := One.jointEdge E.Adj o hr hs (i:=i) (j:=j) (by unfold M;omega) ch
  have ok : Ready E.Adj M r s i j (univ.filter fun z => (d z).isLeft).card
      (univ.filter fun z => (d z).isRight).card := by
    rcases plans E.Adj o hr hs hb ha (by unfold M;omega) g with p|p
    · exact reserve E.Adj o hs ha (by unfold M;omega) p
    exact swapReady E.Adj (reserve (fun u v => E.Adj v u) (fun u v => o v u) hr hb (by unfold M;omega) p)
  obtain ⟨f,fi,fe⟩ := fillOne E.Adj o d onto rfl rfl ok
  exact ⟨f ∘ e,fi.comp e.injective,fun u v h => sub _ _ (fe _ _ (shape u v h))⟩

/- Old gap at most one, with the idle branches split off as i,j. -/
omit [DecidableEq V] in
theorem gapOne (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (hb : r+i ≤ (univ.filter fun z => (d z).isRight).card+r/2+1)
    (ha : s+j ≤ (univ.filter fun z => (d z).isLeft).card+s/2+1)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T :=
  oneBound D T d onto e shape hr hs (by omega) (by omega) chi
#print axioms oneBound
#print axioms gapOne
end BurrP1.Twin.One
