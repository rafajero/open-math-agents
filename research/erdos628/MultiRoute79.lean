import ColourCost79
/- Multiple sources and sinks, extending E628.ExchangeRoute. -/
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P C E H I Y W : Finset V} {k : ℕ} {f g : V → Fin k}

def arc (Y E H : Finset V) (f g : V → Fin k) (v w : V) :=
  v ∈ Y ∧ w ∈ Y ∧ v ∉ H ∧ w ∉ E ∧ G.Adj v w ∧ g v = f w ∧
  (v ∈ E ∨ f v ≠ g v) ∧ (w ∈ H ∨ f w ≠ g w)

def escapes (Y E H : Finset V) (f g : V → Fin k) :=
  ∃ s ∈ Y, s ∈ E ∧ ∃ t ∈ Y, t ∈ H ∧ Relation.ReflTransGen (arc G Y E H f g) s t

omit [Fintype V] in
theorem multiGlue (sub : Y ⊆ P)
    (p : TihanySeparator.Proper G (P \ E) f)
    (q : TihanySeparator.Proper G (P \ H) g)
    (stop : ¬ escapes G Y E H f g) : rk G Y ≤ k := by
  classical
  let R := fun v => ∃ s ∈ Y, s ∈ E ∧ Relation.ReflTransGen (arc G Y E H f g) s v
  have left : ∀ v ∈ Y, R v → v ∈ P \ H := by
    rintro v hv ⟨s,m,n,l⟩
    exact mem_sdiff.mpr ⟨sub hv,fun a => stop ⟨s,m,n,v,hv,a,l⟩⟩
  have right : ∀ v ∈ Y, ¬ R v → v ∈ P \ E :=
    fun v hv n => mem_sdiff.mpr ⟨sub hv,fun a => n ⟨v,hv,a,.refl⟩⟩
  have cross : ∀ v ∈ Y, ∀ w ∈ Y, G.Adj v w → R v → ¬ R w → g v ≠ f w := by
    intro v hv w hw e r n eq
    have a := left v hv r
    have b := right w hw n
    obtain ⟨s,h,m,d⟩ := r
    apply n
    refine ⟨s,h,m,d.tail ⟨hv,hw,(mem_sdiff.mp a).2,(mem_sdiff.mp b).2,e,eq,?_,?_⟩⟩
    · exact or_iff_not_imp_left.mpr fun out same =>
        p _ (mem_sdiff.mpr ⟨sub hv,out⟩) _ b e (same.trans eq)
    · exact or_iff_not_imp_left.mpr fun out same =>
        q _ a _ (mem_sdiff.mpr ⟨sub hw,out⟩) e (eq.trans same)
  apply TihanySeparator.lower G (f:=fun v => if R v then g v else f v)
  intro v hv w hw e
  by_cases r : R v <;> by_cases s : R w
  · simpa only [if_pos r,if_pos s] using q _ (left _ hv r) _ (left _ hw s) e
  · simpa only [if_pos r,if_neg s] using cross _ hv _ hw e r s
  · simpa only [if_neg r,if_pos s] using (cross _ hw _ hv e.symm s r).symm
  · simpa only [if_neg r,if_neg s] using p _ (right _ hv r) _ (right _ hw s) e

theorem cutPrice (sub : Y ⊆ P)
    (p : TihanySeparator.Proper G (P \ E) f)
    (q : TihanySeparator.Proper G (P \ H) g)
    (stop : ¬ escapes G Y E H f g) (cov : W ⊆ Y ∪ I) :
    rk G W ≤ k + rk G I :=
  ((rmono G cov).trans (runion G _ _)).trans
    (Nat.add_le_add_right (multiGlue G sub p q stop) _)

theorem barrier (r : rk G P = k+2)
    (p : TihanySeparator.Proper G (P \ E) f)
    (q : TihanySeparator.Proper G (P \ H) g)
    (stop : ¬ escapes G (P \ (I ∪ (E ∩ H))) E H f g) : 2 ≤ rk G (I ∪ (E ∩ H)) := by
  have sub : P ⊆ (P \ (I ∪ (E ∩ H))) ∪ (I ∪ (E ∩ H)) := by
    intro v hv
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  have := cutPrice G sdiff_subset p q stop sub
  omega

#print axioms multiGlue
#print axioms cutPrice
#print axioms barrier
end E628.Six79
