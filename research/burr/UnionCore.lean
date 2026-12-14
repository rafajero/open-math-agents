import OMAStatements.S_opg_oriented_trees_in_n_chromatic_digraphs
/- Common critical-set argument for L11 and L12. The orientation step
   comes from R3.orientHost and the minimal subset argument from JointEdge.
   This module can be checked independently of the Sumner proof. -/
namespace BurrP1.Density
open Finset SimpleGraph
open scoped Classical

theorem pruneHost {V : Type} [Fintype V] (D : Digraph V) :
    ∃ E : Digraph V, (∀ x y, E.Adj x y → ¬E.Adj y x) ∧
      (∀ x y, E.Adj x y → D.Adj x y) ∧ fromRel E.Adj = fromRel D.Adj := by
  let a := Fintype.equivFin V
  let E : Digraph V := ⟨fun x y => D.Adj x y ∧ (D.Adj y x → a x < a y)⟩
  have sub (x y) (h : E.Adj x y) : D.Adj x y := h.1
  refine ⟨E,fun x y h g => (lt_asymm (h.2 g.1) (g.2 h.1)),sub,?_⟩
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [fromRel_adj,fromRel_adj]
  refine and_congr_right fun ne => ⟨Or.imp (sub _ _) (sub _ _),?_⟩
  rintro (h|h)
  · by_cases g : D.Adj y x
    · rcases lt_or_gt_of_ne (a.injective.ne ne) with l|l
      · exact .inl ⟨h,fun _ => l⟩
      · exact .inr ⟨g,fun _ => l⟩
    exact .inl ⟨h,fun b => (g b).elim⟩
  · by_cases g : D.Adj x y
    · rcases lt_or_gt_of_ne (a.injective.ne ne) with l|l
      · exact .inl ⟨g,fun _ => l⟩
      · exact .inr ⟨h,fun _ => l⟩
    exact .inr ⟨h,fun b => (g b).elim⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}
def out (Z : Finset V) (v : V) := Z.filter (A v)
def inc (Z : Finset V) (v : V) := Z.filter fun w => A w v

def colours (S : Finset V) (p : ℕ) :=
  ∃ f : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

include orient in
theorem core {p : ℕ} (hp : 0 < p)
    (chi : ((p+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ ¬ colours A S p ∧
      ∀ x ∈ S, p ≤ (inc A S x).card + (out A S x).card := by
  classical
  have no : ¬ colours A univ p := by
    rintro ⟨f,h⟩
    have c : (fromRel A).Colorable p := by
      refine ⟨Coloring.mk f ?_⟩
      intro i j e
      rcases ((fromRel_adj _ _ _).mp e).2 with e|e
      · exact h i (mem_univ _) j (mem_univ _) e
      · exact (h j (mem_univ _) i (mem_univ _) e).symm
    have hnat : p+1 ≤ p := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr c)
    omega
  let F := univ.filter (fun S : Finset V => ¬ colours A S p)
  obtain ⟨S,hS,least⟩ := F.exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have bad := (mem_filter.mp hS).2
  refine ⟨S,?_,bad,?_⟩
  · by_contra h
    exact bad ⟨fun _ => ⟨0,hp⟩,fun i hi => (h ⟨i,hi⟩).elim⟩
  intro x hx
  by_contra! low
  have smaller : colours A (S.erase x) p := by
    by_contra h
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (least _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨f,hf⟩ := smaller
  let used := (inc A S x ∪ out A S x).image f
  have lt : used.card < (univ : Finset (Fin p)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) low
  obtain ⟨a,_,fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  apply bad
  refine ⟨fun y => if y = x then a else f y,?_⟩
  intro i hi j hj e
  by_cases h : i = x
  · subst i
    by_cases h' : j = x
    · subst j
      exact (orient _ _ e e).elim
    simp only [if_neg h']
    exact fun eq => fresh (mem_image.mpr ⟨j,mem_union.mpr (.inr (mem_filter.mpr ⟨hj,e⟩)),eq.symm⟩)
  simp only [if_neg h]
  by_cases h' : j = x
  · subst j
    rw [if_pos rfl]
    exact fun eq => fresh (mem_image.mpr ⟨i,mem_union.mpr (.inl (mem_filter.mpr ⟨hi,e⟩)),eq⟩)
  rw [if_neg h']
  exact hf i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨h',hj⟩) e

include orient in
/-- The same critical set also exceeds the density threshold for arbitrary
    antidirected trees. This route does not use the list selection argument. -/
theorem denseCore (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ U : Finset V, m*U.card < ∑ x ∈ U, (out A U x).card := by
  obtain ⟨U,ne,_,deg⟩ := core A orient (p:=2*m+1) (by omega) chi
  refine ⟨U,?_⟩
  have bal : (∑ x ∈ U, (out A U x).card) = ∑ x ∈ U, (inc A U x).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have cmp : (∑ _x ∈ U, (m+m)) < ∑ x ∈ U, ((out A U x).card + (inc A U x).card) := by
    apply sum_lt_sum_of_nonempty ne
    intro x hx
    have := deg x hx
    omega
  rw [sum_add_distrib,sum_add_distrib,← bal] at cmp
  simp only [sum_const,smul_eq_mul] at cmp
  rw [Nat.mul_comm]
  omega

#print axioms pruneHost
#print axioms core
#print axioms denseCore
end BurrP1.Density
