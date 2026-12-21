import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
/-!
# Extending a colouring across successors of bounded indegree

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
For an asymmetric relation on Y and an r-colourable set R, suppose
each successor in Y of a vertex in Y outside R has indegree at most m in Y.
For positive m and r, leafBudget bounds the chromatic number of Y by 2m+r.
Applied to an oriented star with a prescribed leaf role, R can be the set
of possible images of this leaf, with m the number of other leaves.
This is a partial result related to the oriented tree conjecture of Burr.
-/
namespace SuccessorColouring
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S H W U X Y R : Finset V}
  {x y : V} {m n r : ℕ} {c : V → ℕ}
def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x
theorem Asym.ne (o : Asym A) {x y : V} (e : A x y) : x ≠ y := by
  rintro rfl
  exact o _ _ e e
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y
noncomputable def deg (A : V → V → Prop) (W : Finset V) (x : V) :=
  (W.filter (A x)).card
theorem balance (A : V → V → Prop) (W : Finset V) :
    ∑ x ∈ W, deg (flip A) W x = ∑ x ∈ W, deg A W x := by
  simp only [deg,flip,card_filter]
  exact sum_comm

def Patch (A : V → V → Prop) (H W : Finset V) (c : V → ℕ) (n : ℕ) :=
  ∃ f : V → ℕ, (∀ x ∈ H, f x = c x) ∧ (∀ x ∈ H ∪ W, f x < n) ∧
    ∀ x ∈ H ∪ W, ∀ y ∈ H ∪ W, A x y → f x ≠ f y

theorem Patch.restrict (ok : Patch A H W c n) (sub : U ⊆ W) : Patch A H U c n := by
  obtain ⟨f,fix,lt,ok⟩ := ok
  have incl : H ∪ U ⊆ H ∪ W := union_subset_union Subset.rfl sub
  exact ⟨f,fix,fun x hx => lt x (incl hx),fun x hx y hy => ok x (incl hx) y (incl hy)⟩

-- Count all incoming neighbours, but charge only distinct fixed colours
-- on the outgoing neighbours outside the minimal obstruction.
theorem patchKernel (o : Asym A) (sub : H ⊆ Y) (bad : ¬Patch A H (Y \ H) c n) :
    ∃ W ⊆ Y \ H, ¬Patch A H W c n ∧
      ∀ x ∈ W, n ≤ deg (flip A) Y x + deg A W x + ((H.filter (A x)).image c).card := by
  obtain ⟨W,hw,mini⟩ := exists_min_image ((Y \ H).powerset.filter fun D => ¬Patch A H D c n)
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨ws,fail⟩ := mem_filter.mp hw
  have incl := mem_powerset.mp ws
  refine ⟨W,incl,fail,?_⟩
  intro x hx
  have pre : Patch A H (W.erase x) c n := by
    by_contra no
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans incl),no⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset hx))
  obtain ⟨f,fix,lt,proper⟩ := pre
  let B := H ∪ W.erase x
  let I := (Y.filter (flip A x)).image f
  let D := (W.filter (A x)).image f
  let K := (H.filter (A x)).image c
  have cov : range n ⊆ I ∪ D ∪ K := by
    intro a ha
    by_contra absent
    have miss (y) (hy : y ∈ B) (e : A x y ∨ A y x) : f y ≠ a := by
      intro eq
      apply absent
      rcases e with e|e
      · rcases mem_union.mp hy with yh|yw
        · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨yh,e⟩,(fix y yh).symm.trans eq⟩)
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨y,mem_filter.mpr ⟨(mem_erase.mp yw).2,e⟩,eq⟩))
      have by' : B ⊆ Y := union_subset sub ((erase_subset _ _).trans (incl.trans sdiff_subset))
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨by' hy,e⟩,eq⟩))
    apply fail
    have eq : H ∪ W = insert x B := by simp only [B,← union_insert,insert_erase hx]
    refine ⟨fun y => if y = x then a else f y,?_,?_,?_⟩
    · intro y yh
      have ne : y ≠ x := fun e => (mem_sdiff.mp (incl hx)).2 (e ▸ yh)
      simp only [if_neg ne,fix y yh]
    · rw [eq]
      intro y hy
      dsimp only
      split
      · exact mem_range.mp ha
      next ne => exact lt _ ((mem_insert.mp hy).resolve_left ne)
    rw [eq]
    intro y hy z hz e
    dsimp only
    split_ifs with i j j
    · exact (o.ne e (i.trans j.symm)).elim
    · subst y
      exact (miss _ ((mem_insert.mp hz).resolve_left j) (.inl e)).symm
    · subst z
      exact miss _ ((mem_insert.mp hy).resolve_left i) (.inr e)
    exact proper _ ((mem_insert.mp hy).resolve_left i) _ ((mem_insert.mp hz).resolve_left j) e
  have bound := (card_le_card cov).trans (card_union_le _ _)
  rw [card_range] at bound
  exact bound.trans (Nat.add_le_add_right ((card_union_le I D).trans
    (Nat.add_le_add card_image_le card_image_le)) _)

theorem fixedKernel (o : Asym A) (sub : H ⊆ Y) (bad : ¬Paint A Y n)
    (prior : Patch A H R c n) :
    ∃ W ⊆ Y \ H, ¬W ⊆ R ∧ ¬Patch A H W c n ∧
      ∀ x ∈ W, n ≤ deg (flip A) Y x + deg A W x + ((H.filter (A x)).image c).card := by
  have no : ¬Patch A H (Y \ H) c n := by
    rintro ⟨f,_,lt,proper⟩
    have same : H ∪ (Y \ H) = Y := by ext x; simp only [mem_union,mem_sdiff]; specialize @sub x; tauto
    rw [same] at lt proper
    exact bad ⟨f,lt,proper⟩
  obtain ⟨W,ws,fail,d⟩ := patchKernel o sub no
  exact ⟨W,ws,fun z => fail (prior.restrict z),fail,d⟩

-- The exceptional vertices in R may forbid r colours. Every other
-- vertex must have strictly fewer than r forbidden outgoing colours.
theorem patchBudget (o : Asym A) (sub : H ⊆ Y)
    (prior : Patch A H R c (2*m+r))
    (low : ∀ x ∈ Y \ H, deg (flip A) Y x ≤ m)
    (cap : ∀ x ∈ Y \ H, ((H.filter (A x)).image c).card ≤ r)
    (save : ∀ x ∈ Y \ H, x ∉ R → ((H.filter (A x)).image c).card < r) :
    Paint A Y (2*m+r) := by
  by_contra bad
  obtain ⟨W,ws,no,_,d⟩ := fixedKernel o sub bad prior
  have weak (x) (hx : x ∈ W) : deg (flip A) W x ≤ deg (flip A) Y x :=
    card_le_card (filter_subset_filter _ (ws.trans sdiff_subset))
  apply (balance A W).not_lt
  apply sum_lt_sum
  · intro x hx
    have := weak x hx
    have := low x (ws hx)
    have := cap x (ws hx)
    have := d x hx
    omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp no
  refine ⟨x,hx,?_⟩
  have := weak x hx
  have := low x (ws hx)
  have := save x (ws hx) nx
  have := d x hx
  omega

-- A low indegree bound is needed only at the successors of Y minus R.
theorem leafBudget (o : Asym A) (R : Finset V) (pos : 0 < m) (rp : 0 < r)
    (low : ∀ x ∈ Y \ R, ∀ y ∈ Y, A x y → deg (flip A) Y y ≤ m)
    (col : Paint A R r) : Paint A Y (2*m+r) := by
  obtain ⟨g,lt,proper⟩ := col
  let H := Y.filter fun y => ∀ x ∈ Y \ R, ¬A x y
  let c := fun x => if x ∈ R then g x else r
  have bound (x) (_hx : x ∈ H ∪ R) : c x < r+1 := by
    by_cases xr : x ∈ R
    · rw [show c x = g x from if_pos xr]
      exact Nat.lt_succ_of_lt (lt x xr)
    rw [show c x = r from if_neg xr]
    exact Nat.lt_succ_self _
  have prior : Patch A H R c (2*m+r) := by
    refine ⟨c,fun _ _ => rfl,fun x hx => (bound x hx).trans_le (by omega),?_⟩
    intro x hx y hy e
    dsimp only [c]
    split_ifs with xr yr yr
    · exact proper x xr y yr e
    · exact (lt x xr).ne
    · exact (lt y yr).ne.symm
    have xh := (mem_union.mp hx).resolve_right xr
    have yh := (mem_union.mp hy).resolve_right yr
    exact ((mem_filter.mp yh).2 x (mem_sdiff.mpr ⟨(mem_filter.mp xh).1,xr⟩) e).elim
  have none (x) (hx : x ∈ Y \ H) (xr : x ∉ R) : H.filter (A x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨yh,e⟩ := mem_filter.mp hy
    exact (mem_filter.mp yh).2 x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,xr⟩) e
  apply patchBudget o (H := H) (filter_subset _ _) prior
  · intro y hy
    obtain ⟨yy,yh⟩ := mem_sdiff.mp hy
    by_contra no
    exact yh (mem_filter.mpr ⟨yy,fun x hx e => no (low x hx y yy e)⟩)
  · intro x hx
    by_cases xr : x ∈ R
    · have inc : (H.filter (A x)).image c ⊆ (range (r+1)).erase (g x) := by
        intro a ha
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
        obtain ⟨yh,xy⟩ := mem_filter.mp hy
        refine mem_erase.mpr ⟨?_,mem_range.mpr (bound y (mem_union_left _ yh))⟩
        dsimp only [c]
        split
        next yr => exact (proper x xr y yr xy).symm
        exact (lt x xr).ne.symm
      have := card_erase_add_one (mem_range.mpr (show g x < r+1 from Nat.lt_succ_of_lt (lt x xr)))
      rw [card_range] at this
      exact (card_le_card inc).trans (by omega)
    rw [none x hx xr,image_empty,card_empty]
    exact Nat.zero_le _
  intro x hx xr
  rw [none x hx xr,image_empty,card_empty]
  exact rp

end SuccessorColouring
