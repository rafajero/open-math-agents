import CJBundle
/- Burr • P02.1.4 L13.5 • CK • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CKWindow
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
variable {V : Type} [Fintype V] [DecidableEq V] {c b k r : ℕ}

/-- Two private tips at distinct pivots within the first r positions
from the sink. The surcharge starts at the tenth position. -/
theorem windowNine (D : Digraph V)
    (chi : ((2*k-2+(r-9) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b r T) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt; omega
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+2+b+1 by omega] at chi
  obtain ⟨f,fi,fe⟩ := strongNine E.Adj asym a w hc ai onto
    (s:=r-9) (fun z => by have := pos z; omega) chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms windowNine

/-- The Burr threshold for every pair of pivots among the first nine positions. -/
theorem ninth (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 9 T) :
    ContainsSubdigraph D T := by
  exact windowNine D chi T shape
#print axioms ninth
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CKDual
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
/-- Only positions available on the shortened spine can affect the cost. -/
theorem usableWindow (D : Digraph V)
    (chi : ((2*k-2+(min c r-9) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b r T) :
    ContainsSubdigraph D T := by
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  exact windowNine D chi T (c:=c) (b:=b) (r:=min c r)
    ⟨e,a,w,ai,onto,fun z => lt_min (a z).isLt (pos z),arcs⟩
#print axioms usableWindow

/-- The same estimate works for the simultaneous reversal of all arcs. -/
theorem bothDirections (D : Digraph V)
    (chi : ((2*k-2+(min c r-9) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b r T ∨ Window c 2 b r (rev T)) :
    ContainsSubdigraph D T := by
  rcases shape with normal|backwards
  · exact usableWindow D chi T normal
  rw [←mirror D] at chi
  obtain ⟨f,fi,arcs⟩ := usableWindow (rev D) chi (rev T) backwards
  exact ⟨f,fi,fun x y e => arcs y x e⟩
#print axioms bothDirections

/-- At most nine sites on the shortened spine. -/
theorem shortSpine (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (hc : c≤9)
    (shape : Window c 2 b r T ∨ Window c 2 b r (rev T)) :
    ContainsSubdigraph D T := by
  apply bothDirections D _ T shape
  rwa [show min c r-9=0 by omega, Nat.add_zero]
#print axioms shortSpine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
