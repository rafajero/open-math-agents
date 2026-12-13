import WidePlan
namespace BurrP1.Twin.Eight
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
theorem wideBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (hb : r ≤ 2*(univ.filter fun z => (d z).isRight).card+4)
    (ha : s ≤ 2*(univ.filter fun z => (d z).isLeft).card+4)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t+(i+j) := by simpa [One.Tree,Shape,Base] using Fintype.card_congr e
  have room : r+s ≤ t := by simpa using Fintype.card_le_of_surjective d onto
  have pa : 0 < (univ.filter fun z => (d z).isLeft).card := by
    obtain ⟨z,h⟩ := onto (.inl ⟨0,hr⟩)
    exact card_pos.mpr ⟨z,by simp [h]⟩
  have pb : 0 < (univ.filter fun z => (d z).isRight).card := by
    obtain ⟨z,h⟩ := onto (.inr ⟨0,hs⟩)
    exact card_pos.mpr ⟨z,by simp [h]⟩
  let M := t+r+s+i+j
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨Z,g⟩ := Eight.jointEdge E.Adj o hr hs (i:=i) (j:=j) (by unfold M;omega) ch
  have ok : Ready E.Adj M r s i j (univ.filter fun z => (d z).isLeft).card
      (univ.filter fun z => (d z).isRight).card := by
    rcases Eight.plans E.Adj o hr hs pb hb pa ha (by unfold M;omega) g with p|p
    · exact Eight.reserve E.Adj o hs pa ha (by unfold M;omega) p
    exact swapReady E.Adj (Eight.reserve (fun u v => E.Adj v u) (fun u v => o v u) hr pb hb (by unfold M;omega) p)
  obtain ⟨f,fi,fe⟩ := fillOne E.Adj o d onto rfl rfl ok
  exact ⟨f ∘ e,fi.comp e.injective,fun u v h => sub _ _ (fe _ _ (shape u v h))⟩


omit [DecidableEq V] in
theorem frontier (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (edge : r = 2*(univ.filter fun z => (d z).isRight).card+4 ∨
      s = 2*(univ.filter fun z => (d z).isLeft).card+4)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  obtain ⟨a,b⟩ := Seven.counts d onto
  exact wideBound D T d onto e shape hr hs (by omega) (by omega) chi
#print axioms wideBound
#print axioms frontier
end BurrP1.Twin.Eight
