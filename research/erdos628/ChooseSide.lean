import Eleven
/- Erdős 628 P41. Rafael Jerônimo (@rafajero) with Codex.
   Selecting the partition from two candidate sides. -/
namespace E628.ChooseSide
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B U : Finset V}

def Choice (W A B : Finset V) : Prop :=
  ∃ D ∈ ({A,B} : Finset (Finset V)), 6 ≤ rk G (W \ D) ∧ 3 ≤ rk G D

theorem choose (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B)
    (fail : ∀ f g : V → Fin 5, TihanySeparator.Proper G (W \ B) f →
      TihanySeparator.Proper G (W \ A) g → False) : Choice G W A B := by
  by_cases l : 6 ≤ rk G (W \ B)
  · exact ⟨B,by simp,l,lb⟩
  by_cases r : 6 ≤ rk G (W \ A)
  · exact ⟨A,by simp,r,la⟩
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 5) univ (S:=W \ B)
    (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ (lt_of_not_ge l))
  obtain ⟨g,hg,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 5) univ (S:=W \ A)
    (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ (lt_of_not_ge r))
  exact False.elim (fail f g hf hg)

theorem split (aw : A ⊆ W) (bw : B ⊆ W) (h : Choice G W A B) : Split G W 6 3 := by
  obtain ⟨D,m,d,e⟩ := h
  have s : D ⊆ W := by
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> assumption
  exact ⟨W \ D,sdiff_subset,d,e.trans (rmono G (by
    intro x hx
    exact mem_sdiff.mpr ⟨s hx,fun h => (mem_sdiff.mp h).2 hx⟩))⟩

def Preserves (U : Finset V) (p : V → V) : Prop :=
  (∀ x ∈ U, p x ∈ U) ∧ ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → G.Adj (p x) (p y)

omit [Fintype V] [DecidableEq V] in
theorem pull {p : V → V} {f : V → Fin 5}
    (hp : Preserves G U p) (hf : TihanySeparator.Proper G U f) :
    TihanySeparator.Proper G U (f ∘ p) :=
  fun x hx y hy e => hf _ (hp.1 _ hx) _ (hp.1 _ hy) (hp.2 x hx y hy e)

#print axioms choose
#print axioms split
#print axioms pull
end E628.ChooseSide
