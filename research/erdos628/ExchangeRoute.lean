import EdgeThree
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   A directed exchange between colourings with different omitted vertices.
   Uses the finite palette interface of @rautej1, R3 of @yuka30240. -/
namespace E628.ExchangeRoute
open Finset E628.Block
open TihanySeparator (lower paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {D J : Finset V} {u v : V} {k : ℕ} {f g : V → Fin k}

def Step (D : Finset V) (u v : V) (f g : V → Fin k) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ x ≠ v ∧ y ≠ u ∧ G.Adj x y ∧ g x = f y ∧
  (x = u ∨ f x ≠ g x) ∧ (y = v ∨ f y ≠ g y)

omit [Fintype V] in
/-- Splice on the set reachable from u. If v is not reached, the splice
uses at most k colours. Vertices of agreement cannot be internal steps. -/
theorem glue (dj : D ⊆ J) (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (stop : ¬ Relation.ReflTransGen (Step G D u v f g) u v) : rk G D ≤ k := by
  classical
  let R := Relation.ReflTransGen (Step G D u v f g) u
  let h := fun x => if R x then g x else f x
  have a : ∀ x ∈ D, R x → x ∈ J.erase v :=
    fun x xd r => mem_erase.mpr ⟨fun e => stop (show R v from e ▸ r),dj xd⟩
  have b : ∀ y ∈ D, ¬ R y → y ∈ J.erase u :=
    fun y yd r => mem_erase.mpr ⟨by rintro rfl; exact r .refl,dj yd⟩
  have side : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → R x → ¬ R y → h x ≠ h y := by
    intro x xd y yd xy rx ny
    simp only [h,if_pos rx,if_neg ny]
    intro e
    have xv := a x xd rx
    have yu := b y yd ny
    apply ny
    refine Relation.ReflTransGen.tail rx
      ⟨xd,yd,(mem_erase.mp xv).1,(mem_erase.mp yu).1,xy,e,?_,?_⟩
    · exact or_iff_not_imp_left.mpr fun xu same =>
        hf x (mem_erase.mpr ⟨xu,dj xd⟩) y yu xy (same.trans e)
    · exact or_iff_not_imp_left.mpr fun yv same =>
        hg x xv y (mem_erase.mpr ⟨yv,dj yd⟩) xy (e.trans same)
  apply lower G (f:=h)
  intro x xd y yd xy
  by_cases rx : R x <;> by_cases ry : R y
  · simpa only [h,if_pos rx,if_pos ry] using hg x (a x xd rx) y (a y yd ry) xy
  · exact side x xd y yd xy rx ry
  · exact (side y yd x xd xy.symm ry rx).symm
  · simpa only [h,if_neg rx,if_neg ry] using hf x (b x xd rx) y (b y yd ry) xy

omit [Fintype V] in
theorem route (dj : D ⊆ J) (high : k < rk G D)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g) (π : Equiv.Perm (Fin k)) :
    Relation.ReflTransGen (Step G D u v f (π ∘ g)) u v := by
  by_contra h
  exact high.not_ge (glue G dj hf (fun x hx y hy e => π.injective.ne (hg x hx y hy e)) h)

/-- A directed vertex cut cannot be removed at the cost of the original
two colours. This includes cuts not contained in either colour class. -/
theorem barrier {W K L : Finset V} (rank : rk G W = k + 3)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (stop : ¬ Relation.ReflTransGen (Step G ((W \ K) \ L) u v f g) u v) :
    3 ≤ rk G (K ∪ L) := by
  have low := glue G sdiff_subset hf hg stop
  have sub : W ⊆ ((W \ K) \ L) ∪ (K ∪ L) := by
    intro x hx
    simp only [mem_union,mem_sdiff]
    tauto
  have d := (rmono G sub).trans (runion G _ _)
  omega
#print axioms glue
#print axioms route
#print axioms barrier
end E628.ExchangeRoute
