import SideLock79
import Outside79
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P C E H I Z D U Y : Finset V} {k : ℕ} {f g : V → Fin k}

/- Each admissible row may have a different missing pair and painting.
   A single critical core contains the surviving tips of ALL such rows. -/
theorem joint (r : rk G P = k+2) (l : rk G C ≤ 2) :
    ∃ D ⊆ P \ C, Critical G D k ∧
      ∀ (E : Finset V) (s : V) (f : V → Fin k) (i : Fin k),
        TihanySeparator.Proper G (P \ E) f →
        (∀ v ∈ P \ E, f v = i → v ∈ C) →
        (∀ v ∈ E, v ≠ s → v ∈ C) → s ∈ D := by
  have high := floorRank G r l
  obtain ⟨D,a,b,_⟩ := E628.CoreIntersection.extract G (X:=P \ C) (I:=∅) (k:=k)
    (by rw [sdiff_empty]; exact high)
  exact ⟨D,a,b,fun _ _ _ i p h j => pin G (dropOne G p i h j) a b.1.ge⟩

/- A critical core may be chosen after restricting the seven-colour domain. -/
theorem crossedRoute (r : rk G P = k+2) (l : rk G C ≤ 2) (pos : 1 < k)
    {s t : V} (a : rk G ((P \ C).erase s) < k) (b : rk G ((P \ C).erase t) < k)
    (dp : D ⊆ P) (high : k+2 ≤ rk G D) :
    ∃ f g : V → Fin (k-1),
      TihanySeparator.Proper G ((P \ C).erase s) f ∧
      TihanySeparator.Proper G ((P \ C).erase t) g ∧
      ∃ U ⊆ D \ C, Critical G U k ∧ s ∈ U ∧ t ∈ U ∧
        ∀ π : Equiv.Perm (Fin (k-1)), Relation.ReflTransGen
          (E628.ExchangeRoute.Step G U s t f (π ∘ g)) s t := by
  obtain ⟨_,eq,m⟩ := balance G r l a b dp high
  obtain ⟨U,sub,cr,_⟩ := E628.CoreIntersection.extract G (X:=D \ C) (I:=∅) (k:=k)
    (by rw [sdiff_empty]; exact eq.ge)
  obtain ⟨f,p,_,_⟩ := TihanySeparator.paint G (S:=(P \ C).erase s)
    (show 0 < k-1 by omega) univ (by rw [card_univ,Fintype.card_fin]; exact Nat.le_sub_one_of_lt a)
  obtain ⟨g,q,_,_⟩ := TihanySeparator.paint G (S:=(P \ C).erase t)
    (show 0 < k-1 by omega) univ (by rw [card_univ,Fintype.card_fin]; exact Nat.le_sub_one_of_lt b)
  obtain ⟨us,ut⟩ := m U sub cr.1.ge
  have up : U ⊆ P \ C := fun y h =>
    mem_sdiff.mpr ⟨dp (mem_sdiff.mp (sub h)).1,(mem_sdiff.mp (sub h)).2⟩
  exact ⟨f,g,p,q,U,sub,cr,us,ut,E628.ExchangeRoute.route G up
    (by rw [cr.1]; omega) p q⟩

theorem costlyOutside (r : k+2 ≤ rk G D) (dp : D ⊆ P)
    (p : TihanySeparator.Proper G (P \ E) f)
    (q : TihanySeparator.Proper G (P \ H) g)
    (dis : Disjoint E H) (st : Stable G Z) (zh : Disjoint Z H)
    (matchEnd : ∀ v ∈ E, ∀ w ∈ H, G.Adj v w → g v ≠ f w)
    (agree : ∀ v ∈ P \ I, v ∉ E → v ∉ H → v ∉ Z → f v = g v)
    (safe : ∀ z ∈ Z, (∀ v ∈ E, G.Adj v z → g v ≠ f z) ∨
      (∀ w ∈ H, G.Adj z w → g z ≠ f w)) :
    2 ≤ rk G (D ∩ I) := by
  have h := shielded G sdiff_subset p q (fun _ _ a => disjoint_left.mp dis a)
    st zh matchEnd agree safe
  have sub : P ⊆ (P \ I) ∪ I := by
    intro v hv
    simp only [mem_union,mem_sdiff]
    tauto
  have := residualCost G h sub dp
  omega

#print axioms joint
#print axioms crossedRoute
#print axioms costlyOutside
end E628.Six79
