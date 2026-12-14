import UnionFill
namespace BurrP1.Twin.Eleven
open Finset SimpleGraph JointEdge Half
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

variable {i j : ℕ}

omit [DecidableEq V] in
/-- Exact Burr threshold for the full adjacent-hub family, with positive parent counts and arbitrary loads. -/
theorem freeBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t+(i+j) := by simpa [One.Tree,Shape,Base] using Fintype.card_congr e
  have room : r+s ≤ t := by simpa using Fintype.card_le_of_surjective d onto
  let M := t+r+s+i+j
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨Z,g⟩ := Eleven.jointEdge E.Adj o hr hs (i:=i) (j:=j) (by unfold M;omega) ch
  have ok : JointReady E.Adj M r s i j := by
    rcases Eleven.plans E.Adj o (by unfold M;omega) g with p|p
    · exact Eleven.reserve E.Adj o (by unfold M;omega) p
    exact Eleven.swapReady E.Adj (Eleven.reserve (fun u v => E.Adj v u) (fun u v => o v u) (by unfold M;omega) p)
  obtain ⟨f,fi,fe⟩ := fillUnion E.Adj o d onto rfl rfl hr hs ok
  exact ⟨f ∘ e,fi.comp e.injective,fun u v h => sub _ _ (fe _ _ (shape u v h))⟩

#print axioms freeBound
end BurrP1.Twin.Eleven
