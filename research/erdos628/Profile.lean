import StarFour
import TraceFour
/- Erdős 628 P37. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.StarFour
open Finset E628.Block E628.Partners E628.Eight
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S : Finset V} {v : V}

def Obstruction (W S : Finset V) (v : V) : Prop :=
    ∃ Y, S ⊆ Y ∧ Y ⊆ W \ {v} ∧ ∃ f : V → Fin 5, TihanySeparator.Proper G Y f ∧
      (S.image f).card = 4 ∧ (∀ g : V → Fin 5, TihanySeparator.Proper G Y g →
        4 ≤ (S.image g).card) ∧ ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q →
        3 ≤ rk G (insert v (Y.filter fun x => f x = p ∨ f x = q)) ∧
        5 ≤ (Palette.rest S f p q).card

theorem profile (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) (mn : Minimal W)
    (vw : v ∈ W) (eq : S = nb G W v) (small : S.card ≤ 14) :
    (∃ Q ⊆ (W \ {v}) \ S, G.IsClique (Q : Set V) ∧ Q.card = 4 ∧
      ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) ∨ Obstruction G W S v := by
  subst S
  have st := Degree.stableBelow G rank ns cap vw (by omega)
  rcases dilemma G rank ns cap mn vw st with no | no
  · unfold Safe at no
    push Not at no
    obtain ⟨Q,sub,cl,t,big⟩ := no
    have h := cap _ ((sub.trans sdiff_subset).trans sdiff_subset) cl
    exact Or.inl ⟨Q,sub,cl,by omega,t⟩
  · have cr : Critical G W 8 :=
      ⟨rank,fun x h => (smallerCritical G rank ns cap mn x h).trans_eq rank⟩
    have high : 7 ≤ rk G (W \ {v}) := by
      rw [sdiff_singleton_eq_erase]
      have := eraseRank G cr vw
      omega
    exact Or.inr (TraceFour.blocked G rank ns vw rfl small
      (fun _ => four G rank ns vw high) no)
#print axioms profile
end E628.StarFour
