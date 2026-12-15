import BOForks
import BOEFirst
import BOEPlus
import BOFive
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c t b d k : ℕ}
section
variable [DecidableEq V] (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y,A x y → ¬ A y x)
include ori in
theorem six (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (u : Fin 0 → Fin (c+1)) (hc : 0<c)
    (ai : Function.Injective a) (pos : ∀ z,(a z).val < allowance 2+3)
    (onto : Function.Surjective w)
    (chi : ((2*(c+2+b+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f : Tree (c+1) 2 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  have ht : 0<2 := by decide
  by_cases hs : 3≤c
  swap
  · exact five A ori a w u hc ht ai (fun z => by have := (a z).isLt;unfold allowance;omega) onto chi
  let m := c+2+b-1
  have sz : m+2=c+2+b+1 := by unfold m;omega
  have tb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+c-1) ht
  by_cases pal : Density.colours A F (c+2*(2+b))
  · rw [show 2*(c+2+b+1)-2=2*m+2 by omega] at chi
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*m+1) (by omega) chi
    have high : ∀ x ∈ Z \ F,m < (inc A univ x).card := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
      have eq : 2*m+1 ≤ (inc A Z x).card+(out A Z x).card := deg x xZ
      have := (thin x xF).2
      have := liftOut A x Z
      have eq' : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
      omega
    rcases latePlus A ori Z F a hc ht ai pos sz thin high bad pal (by omega)
      with ready | ⟨U,sub,ne,deg,hi⟩
    · exact restoreLate A F a w u hc onto exp ready
    apply firstRegular A ori U ne deg hi sz a w u ai hs onto
    intro x hx
    exact (thin x (mem_sdiff.mp (sub hx)).2).2
  apply restoreLate A F a w u hc onto exp
  exact lateInside A ori F a hc (fun z => by have := pos z;unfold allowance at this;omega) pal
#print axioms six
end

/-- Counting backwards from the terminal vertex, position i has a.val = i-1. -/
def Loaded (t : ℕ) (T : Digraph (Fin k)) :=
  ∃ c b : ℕ, ∃ e : Fin k ≃ Tree (c+1) t 0 b, ∃ a : Fin t → Fin c, ∃ w : Fin b → Fin t,
    Function.Injective a ∧ Function.Surjective w ∧
    ((∀ z,(a z).val < 3*t/2+2) ∨
      (t=2 ∧ ∀ z,(a z).val<6)) ∧
    ∀ x y, T.Adj x y → Edge (fun z => (a z).succ) Fin.elim0 w (e y) (e x)

theorem loaded (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (ht : 0<t) (shape : Loaded t T) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨c,b,e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a ⟨0,ht⟩).isLt;omega
  have sz : k = c+1+(t+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← same,← eq,show k=c+t+b+1 by omega] at chi
  rcases pos with h | ⟨rfl,h⟩
  · obtain ⟨f,fi,fe⟩ := five E.Adj ori a w Fin.elim0 hc ht ai
      (fun z => by have := h z;unfold allowance;omega) onto chi
    exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
  obtain ⟨f,fi,fe⟩ := six E.Adj ori a w Fin.elim0 hc ai h onto chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
#print axioms loaded
end BurrP1.Twin.Spine.Multi
