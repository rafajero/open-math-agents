import BOForks
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {t k : ℕ}

/-- The zeroth tip plays the role of the terminal vertex of the original path.
It too receives one or more leaves. The other pivots are distinct. -/
def LoadedEnd (t : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d b : ℕ, ∃ e : Fin k ≃ Tree c (t+1) d b, ∃ a : Fin (t+1) → Fin c,
    ∃ u : Fin d → Fin c, ∃ w : Fin b → Fin (t+1),
    (a 0).val = 0 ∧ Function.Injective (fun z : Fin t => a z.succ) ∧ Function.Surjective w ∧
    (∀ z,(a z).val < 3*(t+1)/2) ∧
    (∀ z,(u z).val < 2*(t+1+b)) ∧
    ∀ x y, T.Adj x y → Edge a u w (e y) (e x)

theorem atEnd (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : LoadedEnd t T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,b,e,a,u,w,az,ai,onto,pos,dir,arcs⟩ := shape
  have tb : t+1 ≤ b := by simpa using Fintype.card_le_of_surjective w onto
  have win := endWindow a u tb az ai
    (fun z => by have := pos z;unfold allowance;omega) dir
  have hc := (a 0).isLt
  exact Ranged.dual D chi T ⟨c,t+1,d,b,e,a,u,w,by omega,by omega,win,onto,fun x y => arcs y x⟩
#print axioms atEnd
end BurrP1.Twin.Spine.Multi
