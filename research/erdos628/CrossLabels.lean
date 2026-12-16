import CrossCores
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
open E628.SameRow
variable {Q U : Finset V} {s t : ℕ} {g h : V → ℕ}
variable [Fintype V]

/-- Generalize Ink.rainbow to every clique order and every admissible
colouring, including preselected families. -/
theorem allLabels (rank : rk G W = s + t) (tw : T ⊆ W)
    (cl : G.IsClique (T : Set V)) (size : T.card = t)
    (hf : Proper G (W \ T) h) (sz : ((W \ T).image h).card ≤ s) :
    ((W \ T).image h).card = s ∧ (common G W T).image h = (W \ T).image h := by
  have b := runion G T (W \ T)
  rw [union_sdiff_of_subset tw,clRank G cl,size] at b
  have lo : rk G (W \ T) ≤ ((W \ T).image h).card :=
    (color_minimum G _).2 ⟨h,hf,rfl⟩
  refine ⟨by omega,?_⟩
  have all : (W \ T).image h ⊆ (common G W T).image h := by
    intro i hi
    let I := (W \ T).filter (fun t => h t = i)
    have cls : Class G (W \ T) I (s+1) := colorClass G hf (by omega) hi
    obtain ⟨g,hg,k⟩ := (color_minimum G T).1
    change (T.image g).card = rk G T at k
    rw [clRank G cl,size] at k
    have dis : Disjoint T I := disjoint_left.mpr
      (fun _ ht h => (mem_sdiff.mp (cls.1 h)).2 ht)
    have add := absorb G (g:=g) hg cls.2.1 dis
    by_contra bad
    have no : sig G T I g = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨h,m⟩ := (sigMem G).mp hu
      apply bad
      refine mem_image.mpr ⟨u,?_,(mem_filter.mp h).2⟩
      rw [← (cliquePalette G (W:=W) cl rfl (g:=g) hg).1]
      exact (sigMem G).mpr ⟨cls.1 h,m⟩
    rw [no,sdiff_empty] at add
    have cov : W ⊆ (T ∪ I) ∪ ((W \ T) \ I) := by
      intro u hu
      simp only [mem_union,mem_sdiff]
      tauto
    have d := (rmono G cov).trans (runion G _ _)
    have := cls.2.2
    omega
  have both : (common G W T).image h = (W \ T).image h :=
    Subset.antisymm (image_subset_image (fun _ h => ((commonMem G).mp h).1)) all
  exact both

#print axioms allLabels
end E628.Cross
