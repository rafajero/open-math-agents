import ExitCompare
/- Erdős 628 P58. Simultaneous forward and reverse colour constraints.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitReverse
open Finset E628.Block E628.Partners E628.EdgeHull E628.ExchangeRoute
open E628.FirstExit E628.ExitCompare
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K J R : Finset V} {k : ℕ} {f g : V → Fin k} {u v x y z : V}
variable {p : Equiv.Perm (Fin k)}

omit [Fintype V] [DecidableEq V] in
theorem turn (s : Step G R u v f (p ∘ g) x y) :
    Step G R v u g (p.symm ∘ f) y x := by
  obtain ⟨a,b,c,d,e,i,j,l⟩ := s
  refine ⟨b,a,d,c,e.symm,p.symm_apply_eq.mpr i.symm,?_,?_⟩
  · exact l.imp_right fun ne eq => ne (p.symm_apply_eq.mp eq.symm)
  · exact j.imp_right fun ne eq => ne (p.symm_apply_eq.mp eq.symm)

omit [Fintype V] [DecidableEq V] in
theorem reverse (s : Relation.ReflTransGen (Step G R u v f (p ∘ g)) x y) :
    Relation.ReflTransGen (Step G R v u g (p.symm ∘ f)) y x := by
  induction s with
  | refl => exact .refl
  | tail _ e ih => exact .head (turn G e) ih

omit [Fintype V] [DecidableEq V] in
theorem iffRoute : Reach G R u v f (p ∘ g) v ↔ Reach G R v u g (p.symm ∘ f) u :=
  ⟨fun h => reverse G h, fun h => reverse G h⟩

theorem twoWays (rank : rk G W = k + 3) (two : K.card = 2)
    (ur : u ∈ common G W K) (vr : v ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (fail : ¬ Reach G (common G W K) u v f (p ∘ g) v) :
    (∃ x y, Uses G (W \ K) (common G W K) u v f g p x y) ∧
    (∃ x y, Uses G (W \ K) (common G W K) v u g f p.symm x y) :=
  ⟨obtainEdge G rank two ur hf hg fail,
   obtainEdge G rank two vr hg hf (fun r => fail ((iffRoute G).mpr r))⟩

theorem swapLabels (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (a : Uses G J R u v f g p y z) (b : Uses G J R v u g f p.symm y z)
    (matchSet : ∀ i ∈ palette G R v u g f p.symm, p i ∈ palette G R u v f g p)
    (small : (palette G R u v f g p).card ≤ 2) :
    p (g y) = f z ∧ p (g z) = f y := by
  have h := support G ur vr hf hg a
  have i := support G vr ur hg hf b
  have eq := eq_of_subset_of_card_le h.2.2.1 (by rwa [card_pair h.1])
  have hy := matchSet _ (i.2.2.1 (mem_insert_self _ _))
  have hz := matchSet _ (i.2.2.1 (mem_insert_of_mem (mem_singleton_self _)))
  rw [← eq,mem_insert,mem_singleton] at hy hz
  exact ⟨hy.resolve_left (fun e => h.2.2.2.1 (p.symm_apply_eq.mpr e.symm)),
    hz.resolve_right (fun e => h.2.2.2.2 (p.symm_apply_eq.mpr e.symm))⟩
#print axioms turn
#print axioms reverse
#print axioms iffRoute
#print axioms twoWays
#print axioms swapLabels
end E628.ExitReverse
