import CommonCore
/- Erdős 628 P53. Rafael Jerônimo (@rafajero) with Codex.
   Propagate the two-colour agreement on contacts of consecutive layers.
   The obstruction adapts Quiet.pairHigh using @rautej1's R3 palette. -/
namespace E628.Aligned
open Finset E628.Block E628.Second
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {A B X K : Finset V} {x y : V}

def Sync (A B X : Finset V) : Prop :=
  ∀ f : V → Fin 2, TihanySeparator.Proper G (A ∪ B) f →
    ∀ b ∈ layer G X B, ∀ c ∈ layer G X B, f b = f c

/-- Agreement on the old contacts gives agreement on any two vertices
in the next layer included in the domain of a proper two-colouring. -/
theorem same (sync : Sync G A B X) (sub : A ∪ B ⊆ K)
    {f : V → Fin 2} (hf : TihanySeparator.Proper G K f)
    (xk : x ∈ K) (yk : y ∈ K) (xm : x ∈ layer G B X) (ym : y ∈ layer G B X) :
    f x = f y := by
  obtain ⟨xx,b,bb,bx⟩ := (Second.mem G).mp xm
  obtain ⟨yx,c,cb,cy⟩ := (Second.mem G).mp ym
  have bc := sync f (TihanySeparator.restrict G hf sub)
    b ((Second.mem G).mpr ⟨bb,x,xx,bx.symm⟩)
    c ((Second.mem G).mpr ⟨cb,y,yx,cy.symm⟩)
  have dx := hf b (sub (mem_union_right _ bb)) x xk bx
  have dy := hf c (sub (mem_union_right _ cb)) y yk cy
  omega

/-- Agreement itself propagates without a separate stability assumption:
this statement quantifies only over proper two-colourings that exist. -/
theorem advance (sync : Sync G A B X) (anti : ∀ a ∈ A, ∀ x ∈ X, ¬ G.Adj a x) :
    Sync G B (A ∪ layer G B X) (X \ layer G B X) := by
  let M := layer G B X
  have sub : A ∪ B ⊆ B ∪ (A ∪ M) := by
    intro z hz
    exact (mem_union.mp hz).elim (fun h => mem_union_right _ (mem_union_left _ h))
      (mem_union_left _)
  have only {z : V} (hz : z ∈ layer G (X \ M) (A ∪ M)) : z ∈ M := by
    obtain ⟨zm,w,wx,wz⟩ := (Second.mem G).mp hz
    exact (mem_union.mp zm).resolve_left (fun za => anti z za w (mem_sdiff.mp wx).1 wz.symm)
  intro f hf x hx y hy
  have xm := only hx
  have ym := only hy
  exact same G sync sub hf (mem_union_right _ (mem_union_right _ xm))
    (mem_union_right _ (mem_union_right _ ym)) xm ym

variable [Fintype V]
theorem wall (sync : Sync G A B X) (xm : x ∈ layer G B X) (ym : y ∈ layer G B X)
    (xy : G.Adj x y) : 3 ≤ rk G ((A ∪ B) ∪ {x,y}) := by
  by_contra! low
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ
    (S:=(A ∪ B) ∪ {x,y}) (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ low)
  have xk : x ∈ (A ∪ B) ∪ {x,y} := by simp
  have yk : y ∈ (A ∪ B) ∪ {x,y} := by simp
  exact hf x xk y yk xy (same G sync subset_union_left hf xk yk xm ym)

#print axioms Sync
#print axioms same
#print axioms advance
#print axioms wall
end E628.Aligned
