import TwentyFive
/- Erdős 628 P58. Rafael Jerônimo (@rafajero) with Codex.
   Cross-boundary conflicts of two independent colourings. -/
namespace E628.ExitConflict
open Finset E628.Block E628.Partners E628.EdgeHull
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {R Y K W E : Finset V} {k : ℕ} {f h : V → Fin k}

noncomputable def exits (R Y : Finset V) (h f : V → Fin k) : Finset V := by
  classical
  exact Y.filter fun y => ∃ x ∈ R, G.Adj x y ∧ h x = f y

omit [Fintype V] [DecidableEq V] in
theorem mem {y : V} : y ∈ exits G R Y h f ↔
    y ∈ Y ∧ ∃ x ∈ R, G.Adj x y ∧ h x = f y := by
  classical
  exact mem_filter

omit [Fintype V] [DecidableEq V] in
theorem outside : exits G R Y h f ⊆ Y := fun _ e => ((mem G).mp e).1

omit [Fintype V] in
theorem splice (hh : TihanySeparator.Proper G R h)
    (hf : TihanySeparator.Proper G Y f) :
    rk G ((R ∪ Y) \ exits G R Y h f) ≤ k := by
  apply TihanySeparator.lower G (f:=fun x => if x ∈ R then h x else f x)
  intro x hx y hy e
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨c,d⟩ := mem_sdiff.mp hy
  by_cases xr : x ∈ R <;> by_cases yr : y ∈ R
  · simpa only [if_pos xr,if_pos yr] using hh x xr y yr e
  · simp only [if_pos xr,if_neg yr]
    exact fun eq => d ((mem G).mpr ⟨(mem_union.mp c).resolve_left yr,x,xr,e,eq⟩)
  · simp only [if_neg xr,if_pos yr]
    exact fun eq => b ((mem G).mpr ⟨(mem_union.mp a).resolve_left xr,y,yr,e.symm,eq.symm⟩)
  · simpa only [if_neg xr,if_neg yr] using hf x ((mem_union.mp a).resolve_left xr)
      y ((mem_union.mp c).resolve_left yr) e

theorem cost (rank : rk G W = k + 3) (cover : W \ K ⊆ R ∪ Y)
    (hh : TihanySeparator.Proper G R h) (hf : TihanySeparator.Proper G Y f) :
    3 ≤ rk G (K ∪ exits G R Y h f) := by
  have sub : W ⊆ (K ∪ exits G R Y h f) ∪ ((R ∪ Y) \ exits G R Y h f) := by
    intro x xw
    by_cases a : x ∈ K
    · exact mem_union_left _ (mem_union_left _ a)
    by_cases b : x ∈ exits G R Y h f
    · exact mem_union_left _ (mem_union_right _ b)
    exact mem_union_right _ (mem_sdiff.mpr ⟨cover (mem_sdiff.mpr ⟨xw,a⟩),b⟩)
  have c := (rmono G sub).trans (runion G _ _)
  have d := splice G hh hf
  omega

theorem forced (rank : rk G W = k + 3) (two : K.card = 2)
    (hh : TihanySeparator.Proper G (common G W K) h)
    (hf : TihanySeparator.Proper G (far G W K) f) :
    ¬ Stable G (exits G (common G W K) (far G W K) h f) := by
  intro st
  have sub : W \ K ⊆ common G W K ∪ far G W K :=
    fun x a => (em (x ∈ common G W K)).elim (mem_union_left _)
      (fun b => mem_union_right _ (mem_sdiff.mpr ⟨a,b⟩))
  have a := (rmono G (sdiff_subset_sdiff sub (Subset.refl (exits G _ _ h f)))).trans
    (splice G hh hf)
  have b := PinnedEdge.shield G (a:=k+1) (by omega) two (outside G) st
  omega

theorem edge (rank : rk G W = k + 3) (two : K.card = 2)
    (hh : TihanySeparator.Proper G (common G W K) h)
    (hf : TihanySeparator.Proper G (far G W K) f) :
    ∃ y ∈ exits G (common G W K) (far G W K) h f,
    ∃ z ∈ exits G (common G W K) (far G W K) h f, G.Adj y z := by
  have a := forced G rank two hh hf
  unfold Stable at a
  push Not at a
  exact a
#print axioms mem
#print axioms outside
#print axioms splice
#print axioms cost
#print axioms forced
#print axioms edge
end E628.ExitConflict
