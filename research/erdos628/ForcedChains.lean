import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Forced colours on a marked set and Kempe chains

Rafael Jerônimo de Lima e Silva with Codex. Auxiliary result for Erdős 628.
The palette and the graph may be infinite. A colour is required on a marked
set in every proper colouring exactly when each proper colouring has a
two-colour chain with marked ends for each ordered pair of colours.
The ends may depend on the pair. A length-zero chain is allowed for equal colours.
-/
namespace ForcedChains

variable {V K : Type*} (G : SimpleGraph V) (M : V → Prop)

def Step (f : V → K) (i j : K) (u v : V) : Prop :=
  G.Adj u v ∧ (f u = i ∨ f u = j) ∧ (f v = i ∨ f v = j)

theorem chain_iff (z : K) :
    (∀ f : V → K, (∀ u v, G.Adj u v → f u ≠ f v) → ∃ u, M u ∧ f u = z) ↔
    ∀ f : V → K, (∀ u v, G.Adj u v → f u ≠ f v) → ∀ i j : K,
      ∃ u v, M u ∧ M v ∧ f u = i ∧ f v = j ∧
        Relation.ReflTransGen (Step G f i j) u v := by
  classical
  constructor
  · intro hit f p i j
    let R := fun v => ∃ u, M u ∧ f u = i ∧ Relation.ReflTransGen (Step G f i j) u v
    let g := fun v => if R v then Equiv.swap i j (f v) else f v
    have cross (u v) (e : G.Adj u v) (a : R u) (b : ¬ R v) :
        Equiv.swap i j (f u) ≠ f v := by
      intro h
      obtain ⟨w,m,k,q⟩ := a
      apply b
      refine ⟨w,m,k,q.tail ?_⟩
      by_cases d : f u = i
      · rw [d,Equiv.swap_apply_left] at h
        exact ⟨e,.inl d,.inr h.symm⟩
      by_cases l : f u = j
      · rw [l,Equiv.swap_apply_right] at h
        exact ⟨e,.inr l,.inl h.symm⟩
      rw [Equiv.swap_apply_of_ne_of_ne d l] at h
      exact (p u v e h).elim
    have ok : ∀ u v, G.Adj u v → g u ≠ g v := by
      intro u v e
      unfold g
      split_ifs with a b b
      · exact (Equiv.swap i j).injective.ne (p u v e)
      · exact cross u v e a b
      · exact (cross v u e.symm b a).symm
      exact p u v e
    obtain ⟨v,m,h⟩ := hit (Equiv.swap i z ∘ g)
      (fun u v e => (Equiv.swap i z).injective.ne (ok u v e))
    have k : g v = i := (Equiv.swap i z).injective (h.trans (Equiv.swap_apply_left i z).symm)
    have a : R v := by
      by_contra b
      rw [show g v = f v from if_neg b] at k
      exact b ⟨v,m,k,.refl⟩
    rw [show g v = Equiv.swap i j (f v) from if_pos a] at k
    obtain ⟨u,n,l,q⟩ := a
    exact ⟨u,v,n,m,l,(Equiv.swap i j).injective (k.trans (Equiv.swap_apply_right i j).symm),q⟩
  · intro path f p
    obtain ⟨u,_,m,_,h,_⟩ := path f p z z
    exact ⟨u,m,h⟩

end ForcedChains
