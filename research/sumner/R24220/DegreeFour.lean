import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Sumner R4.H2: under its smaller-order induction hypothesis and its two
absorption exclusions, a host of minimum semidegree at most two contains
the tree. Uses Stefano299's R4.H2.R1 split lemma and the R4 reversal lemma.
Research rounds R24213–R24215, Rafael Jerônimo de Lima e Silva and agents. -/

namespace SumnerLowDegree
open Finset
namespace Degrees

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
def Tour := (∀ x, ¬ R x x) ∧ ∀ x y, x ≠ y → (R x y ↔ ¬ R y x)
def out (S : Finset V) (a : V) := S.filter (R a)
def inc (S : Finset V) (a : V) := S.filter (fun w => R w a)
theorem split (T : Tour R) {S : Finset V} {a : V} (ha : a∈S) :
    (out R S a).card + (inc R S a).card + 1 = S.card := by
  have e : out R S a ∪ inc R S a = S.erase a := by
    ext x
    by_cases h : x=a
    · subst x; simp [out,inc,T.1]
    · by_cases g : R x a <;> simp [out,inc,h,g,(T.2 a x (Ne.symm h))]
  have dis : Disjoint (out R S a) (inc R S a) := by
    apply disjoint_left.mpr
    intro x hx hy
    have f := (mem_filter.mp hx).2
    have g := (mem_filter.mp hy).2
    by_cases h : a=x
    · subst x; exact T.1 a f
    · exact (T.2 a x h).mp f g
  rw [←card_union_of_disjoint dis,e,card_erase_add_one ha]

end Degrees
namespace Reversal
open Degrees

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

omit [DecidableEq V] [DecidableRel R] in
theorem reverseTour (T : Tour R) : Tour (fun x y => R y x) :=
  ⟨T.1, fun x y ne => T.2 y x ne.symm⟩


end Reversal
namespace Induction


/-- The smaller-order hypothesis appearing in the official Sumner reduction R4.H2,
with the definitions of oriented trees and embeddings unfolded. -/
def SmallerSumner (n : Nat) : Prop :=
  ∀ m, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → (∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * m - 2 → G.IsTournament →
        ∃ f : D →g G, Function.Injective f


end Induction

open SimpleGraph

namespace Order

/-- Label the vertices of an oriented tree so that every arc increases its label.
A source leaf can be inserted first, and a sink leaf can be inserted last. -/
theorem topological_order (n : Nat) {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] {T : SimpleGraph W}
    (tree : T.IsTree) (ori : D.IsOrientation T) (card : Fintype.card W = n) :
    ∃ e : W ≃ Fin n, ∀ x y, D.Adj x y → e x < e y := by
  classical
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases small : n ≤ 1
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨Fintype.equivFinOfCardEq card, fun x y arc =>
        ((ori.1 _ _ arc).ne (Subsingleton.elim x y)).elim⟩
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, _, _, leaf, _⟩ := tree.exists_ne_and_degree_eq_one
    obtain ⟨p, vp, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
    let S : Set W := {v}ᶜ
    let C : Digraph S := ⟨fun x y => D.Adj x.val y.val⟩
    let _ : DecidableRel C.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
    have cardS : Fintype.card S = n - 1 := by
      have c := Fintype.card_subtype_compl (fun x : W => x=v)
      have one : Fintype.card {x : W // x=v} = 1 := Fintype.card_unique
      change Fintype.card {x : W // ¬ x=v} = _
      rw [c, one, card]
    have treeS : (T.induce S).IsTree :=
      ⟨tree.connected.induce_compl_singleton_of_degree_eq_one leaf, tree.isAcyclic.induce S⟩
    have oriS : C.IsOrientation (T.induce S) :=
      ⟨fun x y => ori.1 x.val y.val, fun x y => ori.2 x.val y.val⟩
    obtain ⟨e, he⟩ := ih (n - 1) (by omega) C treeS oriS cardS
    let source := D.Adj v p
    let endLabel := if source then 0 else n - 1
    let shift := if source then 1 else 0
    let f (x : W) : Nat := if hx : x = v then endLabel else (e ⟨x, hx⟩).val + shift
    have hbound (x : W) : f x < n := by
      by_cases hx : x = v
      · by_cases hs : source <;> simp [f, hx, endLabel, hs] <;> omega
      · have hlt := (e ⟨x, hx⟩).isLt
        by_cases hs : source <;> simp [f, hx, shift, hs] <;> omega
    have diff (x : W) (hx : x ≠ v) : f x ≠ endLabel := by
      have hlt := (e ⟨x, hx⟩).isLt
      by_cases hs : source <;> simp [f, hx, endLabel, shift, hs]
      omega
    let g (x : W) : Fin n := ⟨f x, hbound x⟩
    have inj : Function.Injective g := by
      intro x y eq
      have hxy : f x = f y := congrArg Fin.val eq
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact hx.trans hy.symm
      · exact (diff y hy (by simpa [f, hx] using hxy.symm)).elim
      · exact (diff x hx (by simpa [f, hy] using hxy)).elim
      · have hval : (e ⟨x, hx⟩).val = (e ⟨y, hy⟩).val := by simpa [f, hx, hy] using hxy
        exact congrArg Subtype.val (e.injective (Fin.ext hval))
    have bij := (Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simpa using card⟩
    refine ⟨Equiv.ofBijective g bij, ?_⟩
    intro x y arc
    change f x < f y
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact ((ori.1 _ _ arc).ne (hx.trans hy.symm)).elim
    · subst x
      have yp := uniq y (ori.1 _ _ arc)
      have hs : source := by simpa [source, ← yp] using arc
      simp [f, hy, endLabel, shift, hs]
    · subst y
      have xp := uniq x (ori.1 _ _ arc).symm
      have hs : ¬ source := (ori.2 _ _ vp.symm).mp (xp ▸ arc)
      simp [f, hx, endLabel, shift, hs]
    · have lt := he ⟨x, hx⟩ ⟨y, hy⟩ arc
      simpa [f, hx, hy] using (show (e ⟨x, hx⟩).val < (e ⟨y, hy⟩).val from lt)


end Order


open Finset Degrees

namespace AbsorbingPairs

/-- The first absorption exclusion in R4.H2. The counted leaves are the
terminal vertices of arcs directed from their parent to the leaf. -/
def NoSinkAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (D : Digraph W) [DecidableRel D.Adj]
    (n : ℕ) : Prop :=
  ¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
    j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧
    ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}

/-- If a pair had no common out-neighbor, every vertex outside the pair
would beat one of its members, giving the excluded witness with `j = 1`. -/
theorem common_outneighbor_of_noSinkAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 3 ≤ n) (tour : G.IsTournament)
    (sink : ∃ w, #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z)
    (excluded : NoSinkAbsorption G D n)
    {a b : V} (hab : a ≠ b) :
    ∃ d, G.Adj a d ∧ G.Adj b d := by
  classical
  by_contra noCommon
  obtain ⟨leaf, hLeaf⟩ := sink
  apply excluded
  refine ⟨1, {a, b}, by decide, hn, by simpa using card_pair hab, ?_, ?_⟩
  · exact card_pos.mpr ⟨leaf, mem_filter.mpr ⟨mem_univ _, hLeaf⟩⟩
  · intro w hw
    have hwa : w ≠ a := fun eq => hw (by simp [eq])
    have hwb : w ≠ b := fun eq => hw (by simp [eq])
    apply card_pos.mpr
    by_cases haw : G.Adj a w
    · have hbw : ¬ G.Adj b w := fun arc => noCommon ⟨w, haw, arc⟩
      exact ⟨b, mem_filter.mpr ⟨by simp, (tour.2 w b hwb).mpr hbw⟩⟩
    · exact ⟨a, mem_filter.mpr ⟨by simp, (tour.2 w a hwa).mpr haw⟩⟩

/-- For an out-neighborhood consisting of the two distinct vertices `a,b`,
a common out-neighbor of the pair is distinct from all three vertices and
points back to `v`. -/
theorem diamond_of_outneighbors_pair
    {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (tour : G.IsTournament)
    {v a b : V} (pair : out G.Adj univ v = {a, b})
    (common : ∃ d, G.Adj a d ∧ G.Adj b d) :
    G.Adj v a ∧ G.Adj v b ∧ a ≠ v ∧ b ≠ v ∧
      ∃ d, d ≠ v ∧ d ≠ a ∧ d ≠ b ∧ G.Adj a d ∧ G.Adj b d ∧ G.Adj d v := by
  have hva : G.Adj v a := by
    have hm : a ∈ out G.Adj univ v := pair ▸ (by simp : a ∈ ({a, b} : Finset V))
    exact (mem_filter.mp hm).2
  have hvb : G.Adj v b := by
    have hm : b ∈ out G.Adj univ v := pair ▸ (by simp : b ∈ ({a, b} : Finset V))
    exact (mem_filter.mp hm).2
  have hav : a ≠ v := fun eq => tour.1 v (eq ▸ hva)
  have hbv : b ≠ v := fun eq => tour.1 v (eq ▸ hvb)
  obtain ⟨d, had, hbd⟩ := common
  have hda : d ≠ a := fun eq => tour.1 a (eq ▸ had)
  have hdb : d ≠ b := fun eq => tour.1 b (eq ▸ hbd)
  have hdv : d ≠ v := fun eq => (tour.2 v a hav.symm).mp hva (eq ▸ had)
  have hvd : ¬ G.Adj v d := by
    intro arc
    have hm : d ∈ out G.Adj univ v := mem_filter.mpr ⟨mem_univ _, arc⟩
    exact (mem_insert.mp (pair ▸ hm)).elim hda (fun hd => hdb (mem_singleton.mp hd))
  exact ⟨hva, hvb, hav, hbv, d, hdv, hda, hdb, had, hbd, (tour.2 d v hdv).mpr hvd⟩

/-- In the terminal-leaf branch of R4.H2, every vertex of out-degree two
lies in a directed diamond of this form. -/
theorem diamond_of_outdegree_two
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 3 ≤ n) (tour : G.IsTournament)
    (sink : ∃ w, #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z)
    (excluded : NoSinkAbsorption G D n)
    {v : V} (degree : #(out G.Adj univ v) = 2) :
    ∃ a b d, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ d ≠ v ∧ d ≠ a ∧ d ≠ b ∧
      out G.Adj univ v = {a, b} ∧
      G.Adj v a ∧ G.Adj v b ∧ G.Adj a d ∧ G.Adj b d ∧ G.Adj d v := by
  obtain ⟨a, b, hab, pair⟩ := card_eq_two.mp degree
  obtain ⟨hva, hvb, hav, hbv, d, hdv, hda, hdb, had, hbd, hdvArc⟩ :=
    diamond_of_outneighbors_pair tour pair
      (common_outneighbor_of_noSinkAbsorption hn tour sink excluded hab)
  exact ⟨a, b, d, hab, hav, hbv, hdv, hda, hdb, pair, hva, hvb, had, hbd, hdvArc⟩


end AbsorbingPairs


open Finset Degrees AbsorbingPairs

namespace Absorption

/-- An asymmetric relation with a common successor for each distinct pair
gives every vertex at least three successors, provided the host has at least
two vertices. -/
theorem outdegree_ge_three_of_common_outneighbor
    {V : Type} [Fintype V] [DecidableEq V]
    {R : V → V → Prop} [DecidableRel R]
    (host : 2 ≤ Fintype.card V) (asymm : ∀ ⦃x y⦄, R x y → ¬ R y x)
    (common : ∀ ⦃x y⦄, x ≠ y → ∃ z, R x z ∧ R y z) (v : V) :
    3 ≤ #(out R univ v) := by
  have noLoop (x : V) : ¬ R x x := fun h => asymm h h
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨a, hva, _⟩ := common hw.symm
  have hvaNe : v ≠ a := fun eq => noLoop a (eq ▸ hva)
  obtain ⟨b, hvb, hab⟩ := common hvaNe
  have hvbNe : v ≠ b := fun eq => noLoop b (eq ▸ hvb)
  obtain ⟨c, hvc, hbc⟩ := common hvbNe
  have hba : b ≠ a := fun eq => noLoop a (eq ▸ hab)
  have hcb : c ≠ b := fun eq => noLoop b (eq ▸ hbc)
  have hca : c ≠ a := fun eq => asymm hab (eq ▸ hbc)
  have three : #({c, b, a} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [hcb, hca]), card_pair hba]
  rw [← three]
  apply card_le_card
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩

/-- The first absorption exclusion of R4.H2 and a terminal leaf force
minimum out-degree at least three. -/
theorem outdegree_ge_three_of_noSinkAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 3 ≤ n) (host : 2 ≤ Fintype.card V) (tour : G.IsTournament)
    (sink : ∃ w, #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z)
    (excluded : NoSinkAbsorption G D n) (v : V) :
    3 ≤ #(out G.Adj univ v) := by
  apply outdegree_ge_three_of_common_outneighbor host _ _ v
  · intro x y h
    by_cases hxy : x = y
    · subst y
      exact (tour.1 x h).elim
    · exact (tour.2 x y hxy).mp h
  · intro x y hxy
    exact common_outneighbor_of_noSinkAbsorption hn tour sink excluded hxy

/-- The second absorption exclusion in R4.H2. The counted leaves are
the sources of arcs directed from the leaf to its neighbor. -/
def NoSourceAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (D : Digraph W) [DecidableRel D.Adj]
    (n : ℕ) : Prop :=
  ¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
    j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧
    ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}

/-- The dual minimum in-degree bound, obtained by reversing both the
host and the oriented pattern. -/
theorem indegree_ge_three_of_noSourceAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 3 ≤ n) (host : 2 ≤ Fintype.card V) (tour : G.IsTournament)
    (source : ∃ w, #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w)
    (excluded : NoSourceAbsorption G D n) (v : V) :
    3 ≤ #(inc G.Adj univ v) := by
  let G' : Digraph V := ⟨fun x y => G.Adj y x⟩
  let D' : Digraph W := ⟨fun x y => D.Adj y x⟩
  let _ : DecidableRel G'.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  let _ : DecidableRel D'.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
  have tour' : G'.IsTournament := Reversal.reverseTour G.Adj tour
  exact outdegree_ge_three_of_noSinkAbsorption (G := G') (D := D')
    hn host tour' source excluded v


end Absorption


open Finset SimpleGraph

namespace Partition

/-- An oriented tree with more than one vertex and no terminal leaf has a
sink whose removal separates the remaining vertices into two nonempty parts. -/
theorem sink_partition {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] {T : SimpleGraph W}
    (tree : T.IsTree) (ori : D.IsOrientation T) (card : 1 < Fintype.card W)
    (noLeaf : ¬ ∃ w, #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z) :
    ∃ s, (∀ x, ¬ D.Adj s x) ∧ ∃ A B : Finset W,
      A ∪ B = univ.erase s ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
        ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x := by
  classical
  let n := Fintype.card W
  obtain ⟨e, order⟩ := Order.topological_order n D tree ori rfl
  let last : Fin n := ⟨n - 1, by dsimp [n]; omega⟩
  let s := e.symm last
  have sink (x : W) : ¬ D.Adj s x := by
    intro arc
    have lt := order s x arc
    change e (e.symm last) < e x at lt
    rw [Equiv.apply_symm_apply] at lt
    change n - 1 < (e x).val at lt
    have bound := (e x).isLt
    omega
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨a, hsa⟩ := tree.connected.preconnected.exists_adj_of_nontrivial s
  have has : D.Adj a s := (ori.2 a s hsa.symm).mpr (sink a)
  obtain ⟨b, hbs, hba⟩ : ∃ b, D.Adj b s ∧ b ≠ a := by
    by_contra! unique
    apply noLeaf
    refine ⟨s, Finset.card_eq_one.mpr ⟨a, ?_⟩, sink⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => unique x h, fun h => h.symm ▸ has⟩
  have hsb : T.Adj s b := (ori.1 b s hbs).symm
  let H := T.deleteEdges {s(s, a)}
  have hBridge : ¬ H.Reachable s a :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic hsa)
  have hsb' : H.Adj s b := by
    refine deleteEdges_adj.mpr ⟨hsb, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.congr_right]
    exact hba
  have hbUnreachable : ¬ H.Reachable a b :=
    fun h => hBridge (hsb'.reachable.trans h.symm)
  let A := (univ.erase s).filter fun x => H.Reachable a x
  let B := (univ.erase s).filter fun x => ¬ H.Reachable a x
  refine ⟨s, sink, A, B, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    by_cases h : H.Reachable a x <;> simp [A, B, h]
  · exact disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · exact ⟨a, by simp [A, hsa.ne.symm]⟩
  · exact ⟨b, by simp [B, hsb.ne.symm, hbUnreachable]⟩
  · intro x hx y hy
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have noEdge : ¬ T.Adj x y := by
      intro edge
      have edge' : H.Adj x y := by
        refine deleteEdges_adj.mpr ⟨edge, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact (mem_erase.mp hx'.1).1 h
        · exact (mem_erase.mp hy'.1).1 h
      exact hy'.2 (hx'.2.trans edge'.reachable)
    exact ⟨fun h => noEdge (ori.1 x y h), fun h => noEdge (ori.1 y x h).symm⟩


end Partition


open Finset Degrees SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
  (embeds_of_split)

namespace Pivot

/-- Place a sink at a host vertex of out-degree at most two. The two
nonempty parts of the pattern with the sink removed occupy successive
chunks in the in-neighborhood, with the larger part first. -/
theorem embeds_of_sink_partition
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (s : W) (v : V) (sink : ∀ x, ¬ D.Adj s x)
    (small : #(out G.Adj univ v) ≤ 2)
    {A B : Finset W} (parts : A ∪ B = univ.erase s) (disj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (noCross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
    Embeds D G := by
  classical
  wlog ordered : B.card ≤ A.card generalizing A B
  · apply this (A := B) (B := A) (by rwa [union_comm]) disj.symm hB hA
    · intro x hx y hy
      exact (noCross y hy x hx).symm
    · omega
  have absent : s ∉ A ∪ B := by simp [parts]
  have sA : s ∉ A := fun h => absent (mem_union_left _ h)
  have sB : s ∉ B := fun h => absent (mem_union_right _ h)
  have cover (w : W) (hw : w ≠ s) : w ∈ A ∨ w ∈ B := by
    apply mem_union.mp
    rw [parts]
    exact mem_erase.mpr ⟨hw, mem_univ w⟩
  have cardParts : A.card + B.card = n - 1 := by
    rw [← card_union_of_disjoint disj, parts, card_erase_of_mem (mem_univ s), card_univ, hW]
  have hApos := card_pos.mpr hA
  have hBpos := card_pos.mpr hB
  have indegree : 2 * n - 5 ≤ #{u | G.Adj u v} := by
    have hsum := Degrees.split G.Adj hG (mem_univ v)
    rw [card_univ, hV] at hsum
    change #(out G.Adj univ v) + #{u | G.Adj u v} + 1 = 2 * n - 2 at hsum
    omega
  have totalFits : A.card + B.card ≤ #{u | G.Adj u v} := by omega
  have firstFits : 2 * A.card ≤ #{u | G.Adj u v} + 2 := by omega
  have secondFits : A.card + 2 * B.card ≤ #{u | G.Adj u v} + 2 := by omega
  let ρ (w : W) : ℤ := if w = s then 0 else if w ∈ A then -1 else -2
  have hzero (w : W) : ρ w = 0 ↔ w = s := by
    by_cases hw : w = s <;> by_cases ha : w ∈ A <;> simp [ρ, hw, ha]
  have hnonpos (w : W) : ¬ 0 < ρ w := by
    dsimp [ρ]
    split_ifs <;> omega
  have hlower (w : W) : (-2 : ℤ) ≤ ρ w := by
    dsimp [ρ]
    split_ifs <;> omega
  have hnegative (w : W) (hw : w ≠ s) : ρ w < 0 := by
    have := hnonpos w
    have hne : ρ w ≠ 0 := fun h => hw ((hzero w).mp h)
    omega
  have labelA (w : W) (hw : w ∈ A) : ρ w = -1 := by
    have hne : w ≠ s := fun e => sA (e ▸ hw)
    simp [ρ, hne, hw]
  have labelB (w : W) (hw : w ∈ B) : ρ w = -2 := by
    have hne : w ≠ s := fun e => sB (e ▸ hw)
    have ha : w ∉ A := fun h => disjoint_left.mp disj h hw
    simp [ρ, hne, ha]
  have levelA : ({w | ρ w = -1} : Finset W) = A := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => ?_, labelA w⟩
    have hne : w ≠ s := fun h => by rw [(hzero w).mpr h] at e; omega
    rcases cover w hne with h | h
    · exact h
    · rw [labelB w h] at e
      omega
  have levelB : ({w | ρ w = -2} : Finset W) = B := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => ?_, labelB w⟩
    have hne : w ≠ s := fun h => by rw [(hzero w).mpr h] at e; omega
    rcases cover w hne with h | h
    · rw [labelA w h] at e
      omega
    · exact h
  have negative : ({w | ρ w < 0} : Finset W) = A ∪ B := by
    ext w
    rw [parts, mem_erase, mem_filter]
    simp only [mem_univ, true_and, and_true]
    refine ⟨fun h hws => ?_, hnegative w⟩
    rw [(hzero w).mpr hws] at h
    omega
  have unionCard := card_union_of_disjoint disj
  apply embeds_of_split ih hW hD hG s v ρ hzero
  · intro x y arc
    refine ⟨fun e => (sink y (e ▸ arc)).elim, fun _ => hnegative x (fun e => sink y (e ▸ arc)), fun hx hy => ?_⟩
    rcases cover x hx with hxa | hxb <;> rcases cover y hy with hya | hyb
    · rw [labelA x hxa, labelA y hya]
    · exact ((noCross x hxa y hyb).1 arc).elim
    · exact ((noCross y hya x hxb).2 arc).elim
    · rw [labelB x hxb, labelB y hyb]
  · intro i
    constructor
    · intro hi
      have noLevel (w : W) : ρ w ≠ i := fun h => hnonpos w (h ▸ hi)
      simp [hnonpos, noLevel]
    · intro hi
      rcases eq_or_ne i (-1) with rfl | ne1
      · have none (w : W) : ¬ ((-1 : ℤ) < ρ w ∧ ρ w < 0) := by omega
        have throughLevel : ({w | (-1 : ℤ) ≤ ρ w ∧ ρ w < 0} : Finset W) = A := by
          rw [← levelA]
          ext w
          simp only [mem_filter, mem_univ, true_and]
          omega
        simp only [none, filter_false, card_empty, zero_add, levelA, throughLevel]
        exact ⟨firstFits, by omega⟩
      rcases eq_or_ne i (-2) with rfl | ne2
      · have earlier : ({w | (-2 : ℤ) < ρ w ∧ ρ w < 0} : Finset W) = A := by
          rw [← levelA]
          ext w
          simp only [mem_filter, mem_univ, true_and]
          omega
        have throughLevel : ({w | (-2 : ℤ) ≤ ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
          rw [← negative]
          ext w
          simp [hlower]
        rw [earlier, levelB, throughLevel, unionCard]
        exact ⟨secondFits, totalFits⟩
      have earlier : ({w | i < ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
        rw [← negative]
        ext w
        have lt : i < ρ w := by have := hlower w; omega
        simp [lt]
      have noLevel (w : W) : ρ w ≠ i := by have := hlower w; omega
      have throughLevel : ({w | i ≤ ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
        rw [← negative]
        ext w
        have le : i ≤ ρ w := by have := hlower w; omega
        simp [le]
      simp only [earlier, noLevel, filter_false, card_empty, mul_zero, add_zero, throughLevel, unionCard]
      exact ⟨by omega, totalFits⟩


end Pivot

namespace Residual
open SumnerUniversalTournamentConjecture
def Large : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        (¬ (∃ v, (Degrees.inc G.Adj univ v).card ≤ 2 ∨ (Degrees.out G.Adj univ v).card ≤ 2)) → Embeds D G

end Residual

open Finset Degrees SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

namespace Result

theorem embeds_of_outdegree_le_two
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (low : #(out G.Adj univ v) ≤ 2) : Embeds D G := by
  have noLeaf : ¬ ∃ w, #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z := by
    intro leaf
    have h := Absorption.outdegree_ge_three_of_noSinkAbsorption
      (by omega : 3 ≤ n) (by omega : 2 ≤ Fintype.card V) tour leaf exc v
    omega
  obtain ⟨T, ht, ho⟩ := tree
  obtain ⟨s,sink,A,B,parts,disj,ha,hb,cross⟩ :=
    Partition.sink_partition D ht ho (by omega) noLeaf
  exact Pivot.embeds_of_sink_partition hn ih pat ⟨T,ht,ho⟩ host tour
    s v sink low parts disj ha hb cross

theorem embeds_of_semidegree_le_two
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (sinks : AbsorbingPairs.NoSinkAbsorption G D n)
    (sources : Absorption.NoSourceAbsorption G D n)
    (low : ∃ v, #(inc G.Adj univ v) ≤ 2 ∨ #(out G.Adj univ v) ≤ 2) : Embeds D G := by
  obtain ⟨v,hin|hout⟩ := low
  · let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
    let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
    let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
    let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
    obtain ⟨T,ht,ho⟩ := tree
    apply embeds_rev
    exact embeds_of_outdegree_le_two (D := Dr) (G := Gr) hn ih pat
      ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm, fun u v h => ho.2 v u h.symm⟩⟩
      host (Reversal.reverseTour G.Adj tour) sources v hin
  · exact embeds_of_outdegree_le_two hn ih pat tree host tour sinks v hout

/-- Only the branch of minimum semidegree at least three remains in R4.H2. -/
theorem high_semidegree_suffices (large : Residual.Large) :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 := by
  intro n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score sinks sources
  by_cases low : ∃ v, #(inc G.Adj univ v) ≤ 2 ∨ #(out G.Adj univ v) ≤ 2
  · exact embeds_of_semidegree_le_two (by omega) ih pat tree host tour sinks sources low
  · exact large n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources low

end Result

end SumnerLowDegree

/-! R24216–R24218: The entire official R4.H2 is equivalent to its restriction to minimum semidegree at least four. -/


open Finset SimpleGraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
  (embeds_of_split)
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_rev)

namespace SumnerLowDegree.Internal

open Degrees

/-- Removing a specified internal sink of a nontrivial oriented tree
partitions the remaining vertices into two nonempty sets without cross arcs. -/
theorem sink_partition {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] {T : SimpleGraph W}
    (tree : T.IsTree) (ori : D.IsOrientation T) (card : 1 < Fintype.card W)
    (s : W) (sink : ∀ x, ¬ D.Adj s x) (internal : #{z | D.Adj z s} ≠ 1) :
    ∃ A B : Finset W, A ∪ B = univ.erase s ∧ Disjoint A B ∧ A.Nonempty ∧
      B.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x := by
  classical
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨a, hsa⟩ := tree.connected.preconnected.exists_adj_of_nontrivial s
  have has : D.Adj a s := (ori.2 a s hsa.symm).mpr (sink a)
  obtain ⟨b, hbs, hba⟩ : ∃ b, D.Adj b s ∧ b ≠ a := by
    by_contra! unique
    apply internal
    refine Finset.card_eq_one.mpr ⟨a, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => unique x h, fun h => h.symm ▸ has⟩
  have hsb : T.Adj s b := (ori.1 b s hbs).symm
  let H := T.deleteEdges {s(s, a)}
  have hBridge : ¬ H.Reachable s a :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic hsa)
  have hsb' : H.Adj s b := by
    refine deleteEdges_adj.mpr ⟨hsb, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.congr_right]
    exact hba
  have hbUnreachable : ¬ H.Reachable a b :=
    fun h => hBridge (hsb'.reachable.trans h.symm)
  let A := (univ.erase s).filter fun x => H.Reachable a x
  let B := (univ.erase s).filter fun x => ¬ H.Reachable a x
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    by_cases h : H.Reachable a x <;> simp [A, B, h]
  · exact disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · exact ⟨a, by simp [A, hsa.ne.symm]⟩
  · exact ⟨b, by simp [B, hsb.ne.symm, hbUnreachable]⟩
  · intro x hx y hy
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have noEdge : ¬ T.Adj x y := by
      intro edge
      have edge' : H.Adj x y := by
        refine deleteEdges_adj.mpr ⟨edge, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact (mem_erase.mp hx'.1).1 h
        · exact (mem_erase.mp hy'.1).1 h
      exact hy'.2 (hx'.2.trans edge'.reachable)
    exact ⟨fun h => noEdge (ori.1 x y h), fun h => noEdge (ori.1 y x h).symm⟩

/-- The two nonempty sets occupy the in-neighborhood in order of
decreasing size. For out-degree three, the split bounds still hold
when the pattern has at least five vertices. -/
private theorem embeds_of_sink_partition
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (s : W) (v : V) (sink : ∀ x, ¬ D.Adj s x)
    (small : #(out G.Adj univ v) ≤ 3)
    {A B : Finset W} (parts : A ∪ B = univ.erase s) (disj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (noCross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
    Embeds D G := by
  classical
  wlog ordered : B.card ≤ A.card generalizing A B
  · apply this (A := B) (B := A) (by rwa [union_comm]) disj.symm hB hA
    · intro x hx y hy
      exact (noCross y hy x hx).symm
    · omega
  have absent : s ∉ A ∪ B := by simp [parts]
  have sA : s ∉ A := fun h => absent (mem_union_left _ h)
  have sB : s ∉ B := fun h => absent (mem_union_right _ h)
  have cover (w : W) (hw : w ≠ s) : w ∈ A ∨ w ∈ B := by
    apply mem_union.mp
    rw [parts]
    exact mem_erase.mpr ⟨hw, mem_univ w⟩
  have cardParts : A.card + B.card = n - 1 := by
    rw [← card_union_of_disjoint disj, parts, card_erase_of_mem (mem_univ s), card_univ, hW]
  have hApos := card_pos.mpr hA
  have hBpos := card_pos.mpr hB
  have indegree : 2 * n - 6 ≤ #{u | G.Adj u v} := by
    have hsum := Degrees.split G.Adj hG (mem_univ v)
    rw [card_univ, hV] at hsum
    change #(out G.Adj univ v) + #{u | G.Adj u v} + 1 = 2 * n - 2 at hsum
    omega
  have totalFits : A.card + B.card ≤ #{u | G.Adj u v} := by omega
  have firstFits : 2 * A.card ≤ #{u | G.Adj u v} + 2 := by omega
  have secondFits : A.card + 2 * B.card ≤ #{u | G.Adj u v} + 2 := by omega
  let ρ (w : W) : ℤ := if w = s then 0 else if w ∈ A then -1 else -2
  have hzero (w : W) : ρ w = 0 ↔ w = s := by
    by_cases hw : w = s <;> by_cases ha : w ∈ A <;> simp [ρ, hw, ha]
  have hnonpos (w : W) : ¬ 0 < ρ w := by
    dsimp [ρ]
    split_ifs <;> omega
  have hlower (w : W) : (-2 : ℤ) ≤ ρ w := by
    dsimp [ρ]
    split_ifs <;> omega
  have hnegative (w : W) (hw : w ≠ s) : ρ w < 0 := by
    have := hnonpos w
    have hne : ρ w ≠ 0 := fun h => hw ((hzero w).mp h)
    omega
  have labelA (w : W) (hw : w ∈ A) : ρ w = -1 := by
    have hne : w ≠ s := fun e => sA (e ▸ hw)
    simp [ρ, hne, hw]
  have labelB (w : W) (hw : w ∈ B) : ρ w = -2 := by
    have hne : w ≠ s := fun e => sB (e ▸ hw)
    have ha : w ∉ A := fun h => disjoint_left.mp disj h hw
    simp [ρ, hne, ha]
  have levelA : ({w | ρ w = -1} : Finset W) = A := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => ?_, labelA w⟩
    have hne : w ≠ s := fun h => by rw [(hzero w).mpr h] at e; omega
    rcases cover w hne with h | h
    · exact h
    · rw [labelB w h] at e
      omega
  have levelB : ({w | ρ w = -2} : Finset W) = B := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => ?_, labelB w⟩
    have hne : w ≠ s := fun h => by rw [(hzero w).mpr h] at e; omega
    rcases cover w hne with h | h
    · rw [labelA w h] at e
      omega
    · exact h
  have negative : ({w | ρ w < 0} : Finset W) = A ∪ B := by
    ext w
    rw [parts, mem_erase, mem_filter]
    simp only [mem_univ, true_and, and_true]
    refine ⟨fun h hws => ?_, hnegative w⟩
    rw [(hzero w).mpr hws] at h
    omega
  have unionCard := card_union_of_disjoint disj
  apply embeds_of_split ih hW hD hG s v ρ hzero
  · intro x y arc
    refine ⟨fun e => (sink y (e ▸ arc)).elim, fun _ => hnegative x (fun e => sink y (e ▸ arc)), fun hx hy => ?_⟩
    rcases cover x hx with hxa | hxb <;> rcases cover y hy with hya | hyb
    · rw [labelA x hxa, labelA y hya]
    · exact ((noCross x hxa y hyb).1 arc).elim
    · exact ((noCross y hya x hxb).2 arc).elim
    · rw [labelB x hxb, labelB y hyb]
  · intro i
    constructor
    · intro hi
      have noLevel (w : W) : ρ w ≠ i := fun h => hnonpos w (h ▸ hi)
      simp [hnonpos, noLevel]
    · intro hi
      rcases eq_or_ne i (-1) with rfl | ne1
      · have none (w : W) : ¬ ((-1 : ℤ) < ρ w ∧ ρ w < 0) := by omega
        have throughLevel : ({w | (-1 : ℤ) ≤ ρ w ∧ ρ w < 0} : Finset W) = A := by
          rw [← levelA]
          ext w
          simp only [mem_filter, mem_univ, true_and]
          omega
        simp only [none, filter_false, card_empty, zero_add, levelA, throughLevel]
        exact ⟨firstFits, by omega⟩
      rcases eq_or_ne i (-2) with rfl | ne2
      · have earlier : ({w | (-2 : ℤ) < ρ w ∧ ρ w < 0} : Finset W) = A := by
          rw [← levelA]
          ext w
          simp only [mem_filter, mem_univ, true_and]
          omega
        have throughLevel : ({w | (-2 : ℤ) ≤ ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
          rw [← negative]
          ext w
          simp [hlower]
        rw [earlier, levelB, throughLevel, unionCard]
        exact ⟨secondFits, totalFits⟩
      have earlier : ({w | i < ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
        rw [← negative]
        ext w
        have lt : i < ρ w := by have := hlower w; omega
        simp [lt]
      have noLevel (w : W) : ρ w ≠ i := by have := hlower w; omega
      have throughLevel : ({w | i ≤ ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
        rw [← negative]
        ext w
        have le : i ≤ ρ w := by have := hlower w; omega
        simp [le]
      simp only [earlier, noLevel, filter_false, card_empty, mul_zero, add_zero, throughLevel, unionCard]
      exact ⟨by omega, totalFits⟩

/-- Under smaller-order Sumner, a tree with an internal sink embeds in
any host with a vertex of out-degree at most three. -/
theorem embeds_of_internal_sink
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (s : W) (sink : ∀ x, ¬ D.Adj s x) (internal : #{z | D.Adj z s} ≠ 1)
    (v : V) (low : #(out G.Adj univ v) ≤ 3) : Embeds D G := by
  obtain ⟨T, ht, ho⟩ := tree
  obtain ⟨A, B, parts, disj, ha, hb, cross⟩ :=
    sink_partition D ht ho (by omega) s sink internal
  exact embeds_of_sink_partition hn ih pat ⟨T, ht, ho⟩ host tour
    s v sink low parts disj ha hb cross

/-- The arc-reversal form uses a specified internal source and a host
vertex of in-degree at most three. -/
theorem embeds_of_internal_source
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (s : W) (source : ∀ x, ¬ D.Adj x s) (internal : #{z | D.Adj s z} ≠ 1)
    (v : V) (low : #(inc G.Adj univ v) ≤ 3) : Embeds D G := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  obtain ⟨T, ht, ho⟩ := tree
  apply embeds_rev
  exact embeds_of_internal_sink (D := Dr) (G := Gr) hn ih pat
    ⟨T, ht, ⟨fun u v h => (ho.1 v u h).symm, fun u v h => ho.2 v u h.symm⟩⟩
    host (Reversal.reverseTour G.Adj tour) s source internal v low


end SumnerLowDegree.Internal


open Finset

namespace SumnerLowDegree.DoubleAbsorption

open Degrees AbsorbingPairs Absorption

/-- With at least two terminal leaves, the sink absorption exclusion
forces minimum out-degree at least four. If a vertex had exactly three
out-neighbors, those neighbors together with the vertex would form
the excluded witness at `j = 2`. -/
theorem outdegree_ge_four_of_noSinkAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 4 ≤ n) (host : 2 ≤ Fintype.card V) (tour : G.IsTournament)
    (sinks : 2 ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z})
    (excluded : NoSinkAbsorption G D n) (v : V) : 4 ≤ #(out G.Adj univ v) := by
  have leafCount : 0 < #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} := by omega
  obtain ⟨s, hs⟩ := card_pos.mp leafCount
  have sink : ∃ w, #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z :=
    ⟨s, (mem_filter.mp hs).2⟩
  have degree := outdegree_ge_three_of_noSinkAbsorption (by omega) host tour sink excluded v
  by_contra! small
  have three : #(out G.Adj univ v) = 3 := by omega
  let Z := insert v (out G.Adj univ v)
  have vNotOut : v ∉ out G.Adj univ v := fun h => tour.1 v (mem_filter.mp h).2
  apply excluded
  refine ⟨2, Z, by decide, hn, ?_, sinks, ?_⟩
  · rw [card_insert_of_notMem vNotOut, three]
  · intro w hw
    have hwv : w ≠ v := fun e => hw (e.symm ▸ mem_insert_self v _)
    have notOut : ¬ G.Adj v w := fun a =>
      hw (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ w, a⟩))
    have wv := (tour.2 w v hwv).mpr notOut
    obtain ⟨d, wd, vd⟩ :=
      common_outneighbor_of_noSinkAbsorption (by omega) tour sink excluded hwv
    have hdv : d ≠ v := fun e => tour.1 v (e ▸ vd)
    rw [← card_pair hdv]
    apply card_le_card
    intro z hz
    rcases mem_insert.mp hz with hd | hv
    · rw [hd]
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ d, vd⟩), wd⟩
    · rw [mem_singleton.mp hv]
      exact mem_filter.mpr ⟨mem_insert_self v _, wv⟩

/-- The reversal of the terminal-leaf result. -/
theorem indegree_ge_four_of_noSourceAbsorption
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 4 ≤ n) (host : 2 ≤ Fintype.card V) (tour : G.IsTournament)
    (sources : 2 ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w})
    (excluded : NoSourceAbsorption G D n) (v : V) : 4 ≤ #(inc G.Adj univ v) := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  exact outdegree_ge_four_of_noSinkAbsorption (D := Dr) (G := Gr) hn host
    (Reversal.reverseTour G.Adj tour) sources excluded v


end SumnerLowDegree.DoubleAbsorption


open Finset SimpleGraph

namespace UniqueSink218

/-- If every sink is a terminal leaf and there are fewer than two terminal
leaves, the final two vertices of a topological order form the terminal arc.
The penultimate vertex has no other outgoing arcs. -/
theorem sink_trichotomy {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] {T : SimpleGraph W}
    (tree : T.IsTree) (ori : D.IsOrientation T) (card : 1 < Fintype.card W) :
    (∃ s, #{x | D.Adj x s} ≠ 1 ∧ ∀ x, ¬ D.Adj s x) ∨
    (2 ≤ #{s | #{x | D.Adj x s} = 1 ∧ ∀ x, ¬ D.Adj s x}) ∨
    ∃ p s, p ≠ s ∧ (∀ x, D.Adj p x → x = s) ∧
      (∀ x, D.Adj x s → x = p) ∧ (∀ x, ¬ D.Adj s x) := by
  classical
  by_cases internal : ∃ s, #{x | D.Adj x s} ≠ 1 ∧ ∀ x, ¬ D.Adj s x
  · exact Or.inl internal
  right
  by_cases twoLeaves : 2 ≤ #{s | #{x | D.Adj x s} = 1 ∧ ∀ x, ¬ D.Adj s x}
  · exact Or.inl twoLeaves
  right
  let n := Fintype.card W
  have hn : 1 < n := card
  obtain ⟨e, order⟩ := SumnerLowDegree.Order.topological_order n D tree ori rfl
  let last : Fin n := ⟨n - 1, by omega⟩
  let penultimate : Fin n := ⟨n - 2, by omega⟩
  let s := e.symm last
  let p := e.symm penultimate
  have sLabel : (e s).val = n - 1 := by simp [s, last]
  have pLabel : (e p).val = n - 2 := by simp [p, penultimate]
  have hps : p ≠ s := by
    intro eq
    rw [eq, sLabel] at pLabel
    omega
  have sink (x : W) : ¬ D.Adj s x := by
    intro arc
    have lt : (e s).val < (e x).val := order s x arc
    rw [sLabel] at lt
    have bound := (e x).isLt
    omega
  have inDegreeOne (w : W) (hw : ∀ x, ¬ D.Adj w x) : #{x | D.Adj x w} = 1 :=
    not_not.mp fun ne => internal ⟨w, ne, hw⟩
  have outFromP (x : W) (arc : D.Adj p x) : x = s := by
    have lt : (e p).val < (e x).val := order p x arc
    rw [pLabel] at lt
    have bound := (e x).isLt
    exact e.injective (Fin.ext (by omega))
  have arcPS : D.Adj p s := by
    by_contra noArc
    have pSink (x : W) : ¬ D.Adj p x := fun arc => noArc (outFromP x arc ▸ arc)
    apply twoLeaves
    rw [← card_pair hps]
    apply card_le_card
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, inDegreeOne p pSink, pSink⟩
    · exact mem_filter.mpr ⟨mem_univ _, inDegreeOne s sink, sink⟩
  obtain ⟨a, unique⟩ := card_eq_one.mp (inDegreeOne s sink)
  have eq : p = a := mem_singleton.mp (unique ▸ mem_filter.mpr ⟨mem_univ p, arcPS⟩)
  refine ⟨p, s, hps, outFromP, ?_, sink⟩
  intro x arc
  have hx : x ∈ ({y | D.Adj y s} : Finset W) := mem_filter.mpr ⟨mem_univ x, arc⟩
  exact (mem_singleton.mp (unique ▸ hx)).trans eq.symm


end UniqueSink218


open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
  (embeds_of_split)

namespace SumnerLowDegree.ParentPivot

open Degrees

/-- If the only possible outgoing arc at the parent goes to its
terminal leaf, use the parent as the pivot and put just the leaf
in the positive chunk. The remaining `n - 2` vertices fit in
the in-neighborhood of a pivot with out-degree three. -/
theorem embeds_of_parent_of_terminal_leaf
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (p s : W) (hne : p ≠ s)
    (parentOut : ∀ x, D.Adj p x → x = s)
    (leafIn : ∀ x, D.Adj x s → x = p) (leafOut : ∀ x, ¬ D.Adj s x)
    (v : V) (degree : #(out G.Adj univ v) = 3) : Embeds D G := by
  classical
  have outCard : #{u | G.Adj v u} = 3 := degree
  have inCard : #{u | G.Adj u v} = 2 * n - 6 := by
    have split := Degrees.split G.Adj tour (mem_univ v)
    rw [card_univ, host, degree] at split
    change 3 + #{u | G.Adj u v} + 1 = 2 * n - 2 at split
    omega
  let ρ (w : W) : ℤ := if w = p then 0 else if w = s then 1 else -1
  have range (w : W) : (-1 : ℤ) ≤ ρ w ∧ ρ w ≤ 1 := by
    unfold ρ
    split_ifs <;> omega
  have zero (w : W) : ρ w = 0 ↔ w = p := by
    by_cases hp : w = p <;> by_cases hs : w = s <;> simp [ρ, hp, hs, hne.symm]
  have pos (w : W) : 0 < ρ w ↔ w = s := by
    by_cases hp : w = p <;> by_cases hs : w = s
    · exact (hne (hp.symm.trans hs)).elim
    all_goals simp [ρ, hp, hs, hne, hne.symm]
  have neg (w : W) : ρ w < 0 ↔ w ≠ p ∧ w ≠ s := by
    by_cases hp : w = p <;> by_cases hs : w = s <;> simp [ρ, hp, hs, hne, hne.symm]
  have positiveCard : #{w | 0 < ρ w} = 1 := by
    simp only [pos, filter_eq', mem_univ, if_true, card_singleton]
  have negativeCard : #{w | ρ w < 0} = n - 2 := by
    have heq : ({w | ρ w < 0} : Finset W) = (univ.erase p).erase s := by
      ext w
      simp only [mem_filter, mem_univ, true_and, neg, mem_erase, and_true]
      exact and_comm
    rw [heq, card_erase_of_mem (by simp [hne.symm]), card_erase_of_mem (mem_univ p),
      card_univ, pat]
    omega
  apply embeds_of_split ih pat tree tour p v ρ zero
  · intro x y arc
    refine ⟨?_, ?_, ?_⟩
    · intro hx
      subst x
      exact (pos y).mpr (parentOut y arc)
    · intro hy
      subst y
      have hxp : x ≠ p := fun e => hne (parentOut p (e ▸ arc))
      have hxs : x ≠ s := fun e => leafOut p (e ▸ arc)
      exact (neg x).mpr ⟨hxp, hxs⟩
    · intro hxp hyp
      have hxs : x ≠ s := fun e => leafOut y (e ▸ arc)
      have hys : y ≠ s := fun e => hxp (leafIn x (e ▸ arc))
      simp [ρ, hxp, hyp, hxs, hys]
  · intro i
    constructor
    · intro hi
      have through : ({w | 0 < ρ w ∧ ρ w ≤ i} : Finset W) = (univ.filter fun w => 0 < ρ w) := by
        ext w
        simp only [mem_filter, mem_univ, true_and]
        obtain ⟨_, hu⟩ := range w
        omega
      rw [through, positiveCard, outCard]
      by_cases isOne : i = 1
      · subst i
        have none (w : W) : ¬ (0 < ρ w ∧ ρ w < 1) := by omega
        have level : ({w | ρ w = 1} : Finset W) = (univ.filter fun w => 0 < ρ w) := by
          ext w
          simp only [mem_filter, mem_univ, true_and]
          obtain ⟨_, hu⟩ := range w
          omega
        simp [none, level, positiveCard]
      · have noLevel (w : W) : ρ w ≠ i := by
          obtain ⟨_, hu⟩ := range w
          omega
        have earlier : ({w | 0 < ρ w ∧ ρ w < i} : Finset W) = (univ.filter fun w => 0 < ρ w) := by
          ext w
          simp only [mem_filter, mem_univ, true_and]
          obtain ⟨_, hu⟩ := range w
          omega
        simp [noLevel, earlier, positiveCard]
    · intro hi
      have through : ({w | i ≤ ρ w ∧ ρ w < 0} : Finset W) = (univ.filter fun w => ρ w < 0) := by
        ext w
        simp only [mem_filter, mem_univ, true_and]
        obtain ⟨hl, _⟩ := range w
        omega
      rw [through, negativeCard, inCard]
      by_cases isNegOne : i = -1
      · subst i
        have none (w : W) : ¬ ((-1 : ℤ) < ρ w ∧ ρ w < 0) := by omega
        have level : ({w | ρ w = -1} : Finset W) = (univ.filter fun w => ρ w < 0) := by
          ext w
          simp only [mem_filter, mem_univ, true_and]
          obtain ⟨hl, _⟩ := range w
          omega
        simp only [none, filter_false, card_empty, zero_add, level, negativeCard]
        omega
      · have noLevel (w : W) : ρ w ≠ i := by
          obtain ⟨hl, _⟩ := range w
          omega
        have earlier : ({w | i < ρ w ∧ ρ w < 0} : Finset W) = (univ.filter fun w => ρ w < 0) := by
          ext w
          simp only [mem_filter, mem_univ, true_and]
          obtain ⟨hl, _⟩ := range w
          omega
        simp only [noLevel, filter_false, card_empty, mul_zero, add_zero, earlier, negativeCard]
        omega


end SumnerLowDegree.ParentPivot


open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

namespace SumnerLowDegree.ExactThree
open Degrees

theorem embeds_of_outdegree_le_three
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (low : #(out G.Adj univ v) ≤ 3) : Embeds D G := by
  by_cases htwo : #(out G.Adj univ v) ≤ 2
  · exact Result.embeds_of_outdegree_le_two (by omega) ih pat tree host tour exc v htwo
  have hthree : #(out G.Adj univ v) = 3 := by omega
  obtain ⟨T,ht,ho⟩ := tree
  have tree : IsOrientedTree D := ⟨T,ht,ho⟩
  rcases UniqueSink218.sink_trichotomy D ht ho (by omega) with ⟨s, internal, sink⟩ | two | ⟨p,s,ne,pout,sin,sout⟩
  · exact Internal.embeds_of_internal_sink hn ih pat tree host tour s sink internal v low
  · have h := DoubleAbsorption.outdegree_ge_four_of_noSinkAbsorption
      (by omega : 4 ≤ n) (by omega : 2 ≤ Fintype.card V) tour two exc v
    omega
  · exact ParentPivot.embeds_of_parent_of_terminal_leaf (by omega) ih pat tree host tour
      p s ne pout sin sout v hthree

theorem embeds_of_semidegree_le_three
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (sinks : AbsorbingPairs.NoSinkAbsorption G D n)
    (sources : Absorption.NoSourceAbsorption G D n)
    (low : ∃ v, #(inc G.Adj univ v) ≤ 3 ∨ #(out G.Adj univ v) ≤ 3) : Embeds D G := by
  obtain ⟨v,hin|hout⟩ := low
  · let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
    let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
    let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
    let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
    obtain ⟨T,ht,ho⟩ := tree
    apply embeds_rev
    exact embeds_of_outdegree_le_three (D := Dr) (G := Gr) hn ih pat
      ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm, fun u v h => ho.2 v u h.symm⟩⟩
      host (Reversal.reverseTour G.Adj tour) sources v hin
  · exact embeds_of_outdegree_le_three hn ih pat tree host tour sinks v hout


/-- Official R4.H2 restricted to hosts of minimum semidegree at least four. -/
def AtLeastFour : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        (∀ v, 4 ≤ (Degrees.inc G.Adj univ v).card ∧ 4 ≤ (Degrees.out G.Adj univ v).card) → Embeds D G

theorem atLeastFour_suffices (large : AtLeastFour) :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 := by
  intro n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score sinks sources
  by_cases low : ∃ v, #(inc G.Adj univ v) ≤ 3 ∨ #(out G.Adj univ v) ≤ 3
  · exact embeds_of_semidegree_le_three (by omega) ih pat tree host tour sinks sources low
  · apply large n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources
    intro v
    have hin : ¬ #(inc G.Adj univ v) ≤ 3 := fun h => low ⟨v, Or.inl h⟩
    have hout : ¬ #(out G.Adj univ v) ≤ 3 := fun h => low ⟨v, Or.inr h⟩
    exact ⟨by omega, by omega⟩


/-- The high-semidegree restriction is equivalent to the entire official step. -/
theorem r4h2_iff_atLeastFour :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 ↔ AtLeastFour := by
  refine ⟨?_, atLeastFour_suffices⟩
  intro h n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score sinks sources _
  exact h n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources

end SumnerLowDegree.ExactThree



open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
  (embeds_of_split)
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_rev)

namespace SumnerLowDegree.Balanced

open Degrees

/-- Use the larger part first in the in-neighborhood of the sink's image.
The three out-degree bounds give the total space and the two successive
split inequalities. -/
theorem embeds_of_sink_partition_of_outdegree_bounds
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (ih : Induction.SmallerSumner n)
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (s : W) (v : V) (sink : ∀ x, ¬ D.Adj s x)
    {A B : Finset W} (parts : A ∪ B = univ.erase s) (disj : Disjoint A B)
    (total : #(out G.Adj univ v) + 2 ≤ n)
    (twice : #(out G.Adj univ v) ≤ 2 * min A.card B.card + 1)
    (mixed : #(out G.Adj univ v) ≤ max A.card B.card + 1)
    (noCross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
    Embeds D G := by
  classical
  wlog ordered : B.card ≤ A.card generalizing A B
  · apply this (A := B) (B := A) (by rwa [union_comm]) disj.symm
    · rwa [min_comm]
    · rwa [max_comm]
    · intro x hx y hy
      exact (noCross y hy x hx).symm
    · omega
  have absent : s ∉ A ∪ B := by simp [parts]
  have sA : s ∉ A := fun h => absent (mem_union_left _ h)
  have sB : s ∉ B := fun h => absent (mem_union_right _ h)
  have cover (w : W) (hw : w ≠ s) : w ∈ A ∨ w ∈ B := by
    apply mem_union.mp
    rw [parts]
    exact mem_erase.mpr ⟨hw, mem_univ w⟩
  have cardParts : A.card + B.card = n - 1 := by
    rw [← card_union_of_disjoint disj, parts, card_erase_of_mem (mem_univ s), card_univ, hW]
  rw [min_eq_right ordered] at twice
  rw [max_eq_left ordered] at mixed
  have degreeSum := Degrees.split G.Adj hG (mem_univ v)
  rw [card_univ, hV] at degreeSum
  change #(out G.Adj univ v) + #{u | G.Adj u v} + 1 = 2 * n - 2 at degreeSum
  have totalFits : A.card + B.card ≤ #{u | G.Adj u v} := by omega
  have firstFits : 2 * A.card ≤ #{u | G.Adj u v} + 2 := by omega
  have secondFits : A.card + 2 * B.card ≤ #{u | G.Adj u v} + 2 := by omega
  let ρ (w : W) : ℤ := if w = s then 0 else if w ∈ A then -1 else -2
  have hzero (w : W) : ρ w = 0 ↔ w = s := by
    by_cases hw : w = s <;> by_cases ha : w ∈ A <;> simp [ρ, hw, ha]
  have hnonpos (w : W) : ¬ 0 < ρ w := by
    dsimp [ρ]
    split_ifs <;> omega
  have hlower (w : W) : (-2 : ℤ) ≤ ρ w := by
    dsimp [ρ]
    split_ifs <;> omega
  have hnegative (w : W) (hw : w ≠ s) : ρ w < 0 := by
    have := hnonpos w
    have hne : ρ w ≠ 0 := fun h => hw ((hzero w).mp h)
    omega
  have labelA (w : W) (hw : w ∈ A) : ρ w = -1 := by
    have hne : w ≠ s := fun e => sA (e ▸ hw)
    simp [ρ, hne, hw]
  have labelB (w : W) (hw : w ∈ B) : ρ w = -2 := by
    have hne : w ≠ s := fun e => sB (e ▸ hw)
    have ha : w ∉ A := fun h => disjoint_left.mp disj h hw
    simp [ρ, hne, ha]
  have levelA : ({w | ρ w = -1} : Finset W) = A := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => ?_, labelA w⟩
    have hne : w ≠ s := fun h => by rw [(hzero w).mpr h] at e; omega
    rcases cover w hne with h | h
    · exact h
    · rw [labelB w h] at e
      omega
  have levelB : ({w | ρ w = -2} : Finset W) = B := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => ?_, labelB w⟩
    have hne : w ≠ s := fun h => by rw [(hzero w).mpr h] at e; omega
    rcases cover w hne with h | h
    · rw [labelA w h] at e
      omega
    · exact h
  have negative : ({w | ρ w < 0} : Finset W) = A ∪ B := by
    ext w
    rw [parts, mem_erase, mem_filter]
    simp only [mem_univ, true_and, and_true]
    refine ⟨fun h hws => ?_, hnegative w⟩
    rw [(hzero w).mpr hws] at h
    omega
  have unionCard := card_union_of_disjoint disj
  apply embeds_of_split ih hW hD hG s v ρ hzero
  · intro x y arc
    refine ⟨fun e => (sink y (e ▸ arc)).elim, fun _ => hnegative x (fun e => sink y (e ▸ arc)), fun hx hy => ?_⟩
    rcases cover x hx with hxa | hxb <;> rcases cover y hy with hya | hyb
    · rw [labelA x hxa, labelA y hya]
    · exact ((noCross x hxa y hyb).1 arc).elim
    · exact ((noCross y hya x hxb).2 arc).elim
    · rw [labelB x hxb, labelB y hyb]
  · intro i
    constructor
    · intro hi
      have noLevel (w : W) : ρ w ≠ i := fun h => hnonpos w (h ▸ hi)
      simp [hnonpos, noLevel]
    · intro hi
      rcases eq_or_ne i (-1) with rfl | ne1
      · have none (w : W) : ¬ ((-1 : ℤ) < ρ w ∧ ρ w < 0) := by omega
        have throughLevel : ({w | (-1 : ℤ) ≤ ρ w ∧ ρ w < 0} : Finset W) = A := by
          rw [← levelA]
          ext w
          simp only [mem_filter, mem_univ, true_and]
          omega
        simp only [none, filter_false, card_empty, zero_add, levelA, throughLevel]
        exact ⟨firstFits, by omega⟩
      rcases eq_or_ne i (-2) with rfl | ne2
      · have earlier : ({w | (-2 : ℤ) < ρ w ∧ ρ w < 0} : Finset W) = A := by
          rw [← levelA]
          ext w
          simp only [mem_filter, mem_univ, true_and]
          omega
        have throughLevel : ({w | (-2 : ℤ) ≤ ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
          rw [← negative]
          ext w
          simp [hlower]
        rw [earlier, levelB, throughLevel, unionCard]
        exact ⟨secondFits, totalFits⟩
      have earlier : ({w | i < ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
        rw [← negative]
        ext w
        have lt : i < ρ w := by have := hlower w; omega
        simp [lt]
      have noLevel (w : W) : ρ w ≠ i := by have := hlower w; omega
      have throughLevel : ({w | i ≤ ρ w ∧ ρ w < 0} : Finset W) = A ∪ B := by
        rw [← negative]
        ext w
        have le : i ≤ ρ w := by have := hlower w; omega
        simp [le]
      simp only [earlier, noLevel, filter_false, card_empty, mul_zero, add_zero, throughLevel, unionCard]
      exact ⟨by omega, totalFits⟩

/-- Under smaller-order Sumner, a sink whose removal partitions the
remaining vertices into two parts of size at least two can be placed at
a host vertex of out-degree at most four when the pattern has order at least seven. -/
theorem embeds_of_sink_partition
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (s : W) (v : V) (sink : ∀ x, ¬ D.Adj s x)
    (low : #(out G.Adj univ v) ≤ 4)
    {A B : Finset W} (parts : A ∪ B = univ.erase s) (disj : Disjoint A B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (noCross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
    Embeds D G := by
  have cardParts : A.card + B.card = n - 1 := by
    rw [← card_union_of_disjoint disj, parts, card_erase_of_mem (mem_univ s), card_univ, pat]
  have smallPart : 2 ≤ min A.card B.card := le_min hA hB
  have largePart : 3 ≤ max A.card B.card := by
    have a := le_max_left A.card B.card
    have b := le_max_right A.card B.card
    omega
  exact embeds_of_sink_partition_of_outdegree_bounds ih pat tree host tour s v sink
    parts disj (by omega) (by omega) (by omega) noCross

/-- The dual statement places a source at a host vertex of in-degree at most four. -/
theorem embeds_of_source_partition
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (s : W) (v : V) (source : ∀ x, ¬ D.Adj x s)
    (low : #(inc G.Adj univ v) ≤ 4)
    {A B : Finset W} (parts : A ∪ B = univ.erase s) (disj : Disjoint A B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (noCross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
    Embeds D G := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
  let _ : DecidableRel Gr.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  obtain ⟨T, ht, ho⟩ := tree
  apply embeds_rev
  exact embeds_of_sink_partition (D := Dr) (G := Gr) hn ih pat
    ⟨T, ht, ⟨fun x y h => (ho.1 y x h).symm, fun x y h => ho.2 y x h.symm⟩⟩
    host (Reversal.reverseTour G.Adj tour) s v source low parts disj hA hB
    (fun x hx y hy => (noCross x hx y hy).symm)


end SumnerLowDegree.Balanced


open Finset SimpleGraph SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.Structure

/-- Deleting an internal sink either leaves two parts of size at least two
without cross arcs, or the sink has exactly two in-neighbors including a leaf. -/
theorem sink_partition_or_pendant_fork {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (tree : IsOrientedTree D)
    (card : 7 ≤ Fintype.card W) (s : W) (sink : ∀ x, ¬ D.Adj s x)
    (internal : #{z | D.Adj z s} ≠ 1) :
    (∃ A B : Finset W, A ∪ B = univ.erase s ∧ Disjoint A B ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) ∨
    (∃ a b : W, a ≠ b ∧ a ≠ s ∧ b ≠ s ∧ D.Adj a s ∧ D.Adj b s ∧
      (∀ x, x ≠ s → ¬ D.Adj a x ∧ ¬ D.Adj x a) ∧
      ∀ x, D.Adj x s → x = a ∨ x = b) := by
  classical
  obtain ⟨T, hT, ori⟩ := tree
  have cardW : 1 < Fintype.card W := by omega
  obtain ⟨A, B, parts, disj, hA, hB, cross⟩ :=
    Internal.sink_partition D hT ori cardW s sink internal
  by_cases balanced : 2 ≤ A.card ∧ 2 ≤ B.card
  · exact Or.inl ⟨A, B, parts, disj, balanced.1, balanced.2, cross⟩
  have singleton_leaf {U V : Finset W} (cover : U ∪ V = univ.erase s)
      (hu : U.Nonempty) (small : ¬ 2 ≤ U.card)
      (noCross : ∀ x ∈ U, ∀ y ∈ V, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
      ∃ a, a ≠ s ∧ ∀ x, x ≠ s → ¬ D.Adj a x ∧ ¬ D.Adj x a := by
    obtain ⟨a, ha⟩ := hu
    have has : a ≠ s := (mem_erase.mp (cover ▸ mem_union_left V ha)).1
    refine ⟨a, has, fun x hxs => ?_⟩
    have hx : x ∈ U ∨ x ∈ V := mem_union.mp (cover.symm ▸ mem_erase.mpr ⟨hxs, mem_univ x⟩)
    rcases hx with hx | hx
    · have : x = a := card_le_one_iff.mp (by omega : U.card ≤ 1) hx ha
      subst x
      have noLoop : ¬ D.Adj a a := fun arc => (ori.1 a a arc).ne rfl
      exact ⟨noLoop, noLoop⟩
    · exact noCross a ha x hx
  obtain ⟨a, has, leaf⟩ : ∃ a, a ≠ s ∧ ∀ x, x ≠ s → ¬ D.Adj a x ∧ ¬ D.Adj x a := by
    by_cases small : 2 ≤ A.card
    · exact singleton_leaf (by simpa [union_comm] using parts) hB
        (fun big => balanced ⟨small, big⟩) (fun x hx y hy => (cross y hy x hx).symm)
    · exact singleton_leaf parts hA small cross
  have onlyNeighbor (x : W) (edge : T.Adj a x) : x = s := by
    by_contra hxs
    obtain ⟨noOut, noIn⟩ := leaf x hxs
    exact noIn ((ori.2 x a edge.symm).mpr noOut)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp cardW
  obtain ⟨p, hp⟩ := hT.connected.preconnected.exists_adj_of_nontrivial a
  have edgeAS : T.Adj a s := onlyNeighbor p hp ▸ hp
  have arcAS : D.Adj a s := (ori.2 a s edgeAS).mpr (sink a)
  have degreeA : T.degree a = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ⟨s, edgeAS, onlyNeighbor⟩
  let S : Set W := {a}ᶜ
  let C : Digraph S := ⟨fun x y => D.Adj x.val y.val⟩
  let _ : DecidableRel C.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
  let s' : S := ⟨s, has.symm⟩
  have cardS : Fintype.card S = Fintype.card W - 1 := by
    have one : Fintype.card {x : W // x = a} = 1 := Fintype.card_unique
    change Fintype.card {x : W // ¬ x = a} = _
    rw [Fintype.card_subtype_compl (fun x : W => x = a), one]
  by_cases one : #{z | C.Adj z s'} = 1
  · obtain ⟨b, hb⟩ := card_eq_one.mp one
    have incoming (x : S) : C.Adj x s' ↔ x = b := by
      simpa only [mem_filter, mem_univ, true_and, mem_singleton] using Finset.ext_iff.mp hb x
    have hba : b.val ≠ a := b.property
    have arcBS : D.Adj b.val s := (incoming b).mpr rfl
    refine Or.inr ⟨a, b.val, hba.symm, has, (ori.1 _ _ arcBS).ne, arcAS, arcBS, leaf, ?_⟩
    intro x arc
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (congrArg Subtype.val ((incoming ⟨x, hxa⟩).mp arc))
  have treeS : (T.induce S).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one degreeA, hT.isAcyclic.induce S⟩
  have oriS : C.IsOrientation (T.induce S) :=
    ⟨fun x y => ori.1 x.val y.val, fun x y => ori.2 x.val y.val⟩
  obtain ⟨U, V, parts', disj', hU, hV, cross'⟩ :=
    Internal.sink_partition C treeS oriS (by omega) s' (fun x => sink x.val) one
  have sum : U.card + V.card = Fintype.card W - 2 := by
    rw [← card_union_of_disjoint disj', parts', card_erase_of_mem (mem_univ s'), card_univ, cardS]
    omega
  apply Or.inl
  let val : S ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
  have add_leaf {U V : Finset S} (cover : U ∪ V = univ.erase s') (apart : Disjoint U V)
      (nonempty : U.Nonempty) (large : 2 ≤ V.card)
      (noCross : ∀ x ∈ U, ∀ y ∈ V, ¬ C.Adj x y ∧ ¬ C.Adj y x) :
      ∃ A B : Finset W, A ∪ B = univ.erase s ∧ Disjoint A B ∧
        2 ≤ A.card ∧ 2 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x := by
    have absent {X : Finset S} : a ∉ X.map val := by
      rintro h
      obtain ⟨x, _, hx⟩ := mem_map.mp h
      exact x.property hx
    have mem_lift {X : Finset S} {x : W} (hx : x ≠ a) :
        x ∈ X.map val ↔ (⟨x, hx⟩ : S) ∈ X := by
      constructor
      · intro h
        obtain ⟨y, hy, heq⟩ := mem_map.mp h
        exact (Subtype.ext heq : y = (⟨x, hx⟩ : S)) ▸ hy
      · exact fun h => mem_map.mpr ⟨_, h, rfl⟩
    refine ⟨insert a (U.map val), V.map val, ?_, ?_, ?_, by simpa using large, ?_⟩
    · ext x
      by_cases hx : x = a
      · subst x
        simp [has]
      · simp only [mem_union, mem_insert, hx, false_or, mem_lift hx]
        rw [← mem_union, cover, mem_erase, mem_erase]
        simp [s', Subtype.ext_iff]
    · rw [disjoint_insert_left, disjoint_map]
      exact ⟨absent, apart⟩
    · have pos := card_pos.mpr nonempty
      rw [card_insert_of_notMem absent, card_map]
      omega
    · intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      rcases mem_insert.mp hx with rfl | hx
      · apply leaf
        intro heq
        have hm : v ∈ univ.erase s' := cover ▸ mem_union_right U hv
        exact (mem_erase.mp hm).1 (Subtype.ext heq)
      · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
        exact noCross u hu v hv
  by_cases large : 2 ≤ V.card
  · exact add_leaf parts' disj' hU large cross'
  · exact add_leaf (by simpa [union_comm] using parts') disj'.symm hV (by omega)
      (fun x hx y hy => (cross' y hy x hx).symm)


end SumnerLowDegree.Structure


open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (adj_ne_of_isOrientation embeds_induced_forest_of_ih)

namespace SumnerLowDegree.Fork

open Degrees

/-- A sink with exactly two in-neighbors, one of them a leaf, can be restored
after embedding the induced forest. Keep one successor of the pivot available
in the smaller host so the sink can be placed on a second successor if needed. -/
theorem embeds_of_pendant_fork
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 6 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (a b s : W) (hab : a ≠ b) (has : D.Adj a s) (hbs : D.Adj b s)
    (noAIn : ∀ x, ¬ D.Adj x a) (onlyAOut : ∀ x, D.Adj a x → x = s)
    (noSOut : ∀ x, ¬ D.Adj s x) (onlySIn : ∀ x, D.Adj x s → x = a ∨ x = b)
    (v : V) (degree : #(out G.Adj univ v) = 4) : Embeds D G := by
  classical
  obtain ⟨T, treeT, ori⟩ := tree
  have hasNe := adj_ne_of_isOrientation ori has
  have hbsNe := adj_ne_of_isOrientation ori hbs
  let A := (univ.erase a).erase s
  have rest (w : W) : w ∈ A ↔ w ≠ a ∧ w ≠ s := by
    simp [A, and_comm]
  have hb : b ∈ A := (rest b).mpr ⟨hab.symm, hbsNe⟩
  have cardA : A.card = n - 2 := by
    rw [card_erase_of_mem (by simp [hasNe.symm]), card_erase_of_mem (mem_univ a),
      card_univ, pat]
    omega
  let N := inc G.Adj univ v
  have cardN : N.card = 2 * n - 7 := by
    have split := Degrees.split G.Adj tour (mem_univ v)
    rw [card_univ, host, degree] at split
    change 4 + N.card + 1 = 2 * n - 2 at split
    omega
  obtain ⟨y, z, hvy, hvz, hyz⟩ : ∃ y z, G.Adj v y ∧ G.Adj v z ∧ G.Adj y z := by
    obtain ⟨c, d, hc, hd, hne⟩ :=
      one_lt_card_iff.mp (by omega : 1 < #(out G.Adj univ v))
    have hvc := (mem_filter.mp hc).2
    have hvd := (mem_filter.mp hd).2
    by_cases hcd : G.Adj c d
    · exact ⟨c, d, hvc, hvd, hcd⟩
    · exact ⟨d, c, hvd, hvc, (tour.2 d c hne.symm).mpr hcd⟩
  have hyv : y ≠ v := fun eq => tour.1 v (eq ▸ hvy)
  have hzv : z ≠ v := fun eq => tour.1 v (eq ▸ hvz)
  have hzy : z ≠ y := fun eq => tour.1 y (eq ▸ hyz)
  have hyNotN : y ∉ N := fun h => (tour.2 v y hyv.symm).mp hvy (mem_filter.mp h).2
  have hzNotN : z ∉ N := fun h => (tour.2 v z hzv.symm).mp hvz (mem_filter.mp h).2
  let I := insert y N
  have sizeI : I.card = 2 * n - 6 := by
    change (insert y N).card = _
    rw [card_insert_of_notMem hyNotN, cardN]
    omega
  have vNotI : v ∉ I := by
    intro hv
    rcases mem_insert.mp hv with eq | hv
    · exact hyv eq.symm
    · exact tour.1 v (mem_filter.mp hv).2
  have zNotI : z ∉ I := by
    intro hz
    exact (mem_insert.mp hz).elim hzy hzNotN
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih ⟨T, treeT, ori⟩
    (A := A) (by omega) (by omega) tour (U := I) (by omega) (by omega)
  have complete (u t : V) (hut : u ≠ t)
      (hu : ∀ w : A, (f w).val ≠ u) (ht : ∀ w : A, (f w).val ≠ t)
      (uToT : G.Adj u t) (bToT : G.Adj (f ⟨b, hb⟩).val t) : Embeds D G := by
    let extend (w : W) : V := if h : w ∈ A then (f ⟨w, h⟩).val else if w = a then u else t
    have atA : extend a = u := by simp [extend, rest]
    have atS : extend s = t := by simp [extend, rest, hasNe.symm]
    have atRest (w : W) (hw : w ∈ A) : extend w = (f ⟨w, hw⟩).val := by
      simp [extend, hw]
    refine ⟨⟨extend, ?_⟩, ?_⟩
    · intro x w arc
      have hwa : w ≠ a := fun e => noAIn x (e ▸ arc)
      have hxs : x ≠ s := fun e => noSOut w (e ▸ arc)
      by_cases hxa : x = a
      · subst x
        have hws := onlyAOut w arc
        subst w
        rwa [atA, atS]
      · by_cases hws : w = s
        · subst w
          have hxb : x = b := (onlySIn x arc).resolve_left hxa
          subst x
          rwa [atRest b hb, atS]
        · have hx := (rest x).mpr ⟨hxa, hxs⟩
          have hw := (rest w).mpr ⟨hwa, hws⟩
          rw [atRest x hx, atRest w hw]
          exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨w, hw⟩) arc
    · have cases (w : W) : w = a ∨ w = s ∨ w ∈ A := by
        by_cases hwa : w = a
        · exact Or.inl hwa
        · by_cases hws : w = s
          · exact Or.inr (Or.inl hws)
          · exact Or.inr (Or.inr ((rest w).mpr ⟨hwa, hws⟩))
      intro x w eq
      change extend x = extend w at eq
      rcases cases x with rfl | rfl | hx <;> rcases cases w with rfl | rfl | hw
      · rfl
      · rw [atA, atS] at eq
        exact (hut eq).elim
      · rw [atA, atRest w hw] at eq
        exact (hu ⟨w, hw⟩ eq.symm).elim
      · rw [atS, atA] at eq
        exact (hut eq.symm).elim
      · rfl
      · rw [atS, atRest w hw] at eq
        exact (ht ⟨w, hw⟩ eq.symm).elim
      · rw [atRest x hx, atA] at eq
        exact (hu ⟨x, hx⟩ eq).elim
      · rw [atRest x hx, atS] at eq
        exact (ht ⟨x, hx⟩ eq).elim
      · rw [atRest x hx, atRest w hw] at eq
        exact congrArg Subtype.val (hf (Subtype.ext eq))
  have avoidV (w : A) : (f w).val ≠ v := fun e => vNotI (e ▸ (f w).property)
  by_cases atY : (f ⟨b, hb⟩).val = y
  · have avoidZ (w : A) : (f w).val ≠ z := fun e => zNotI (e ▸ (f w).property)
    exact complete v z hzv.symm avoidV avoidZ hvz (atY.symm ▸ hyz)
  · let used := A.attach.image (fun w : A => (f w).val)
    have usedCard : used.card ≤ A.card := by
      calc
        used.card ≤ A.attach.card := card_image_le
        _ = A.card := card_attach
    obtain ⟨u, hu, unused⟩ := exists_mem_notMem_of_card_lt_card
      (by omega : used.card < N.card)
    have avoidU (w : A) : (f w).val ≠ u := fun e => unused
      (mem_image.mpr ⟨w, mem_attach A w, e⟩)
    have utov := (mem_filter.mp hu).2
    have ub := (f ⟨b, hb⟩).property
    have btov := (mem_filter.mp ((mem_insert.mp ub).resolve_left atY)).2
    exact complete u v (fun e => tour.1 v (e ▸ utov)) avoidU avoidV utov btov


end SumnerLowDegree.Fork


open Finset SimpleGraph

namespace SumnerLowDegree.Heart220

/-- The four-vertex configuration excluded by the official R4.H2 hypothesis. -/
def HasFourHeart {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] : Prop :=
  ∃ (u : Fin 4 → W), Function.Injective u ∧
    (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧
      (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
    ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
      (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
      (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
      (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A →
        ¬ D.Adj x y ∧ ¬ D.Adj y x)

private theorem existsUnique_outneighbor_of_unique_sink (n : ℕ)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W)
    {T : SimpleGraph W} (tree : T.IsTree) (ori : D.IsOrientation T)
    (card : Fintype.card W = n) (s : W)
    (unique : ∀ x, (∀ y, ¬ D.Adj x y) → x = s) :
    ∀ x, x ≠ s → ∃! y, D.Adj x y := by
  classical
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro x hx
    have nontriv : Nontrivial W := ⟨⟨x, s, hx⟩⟩
    have cardLarge := Fintype.one_lt_card_iff_nontrivial.mpr nontriv
    obtain ⟨a, b, hab, ha, hb⟩ := tree.exists_ne_and_degree_eq_one
    obtain ⟨v, hvs, hLeaf⟩ : ∃ v : W, v ≠ s ∧ T.degree v = 1 := by
      by_cases has : a = s
      · exact ⟨b, fun hbs => hab (has.trans hbs.symm), hb⟩
      · exact ⟨a, has, ha⟩
    obtain ⟨p, hadj, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hLeaf
    have arc : D.Adj v p := by
      by_contra noArc
      apply hvs (unique v ?_)
      intro y hy
      exact noArc (hp y (ori.1 _ _ hy) ▸ hy)
    by_cases hxv : x = v
    · subst x
      exact ⟨p, arc, fun y hy => hp y (ori.1 _ _ hy)⟩
    have noIn (y : W) : ¬ D.Adj y v := by
      intro hy
      have hyp : y = p := hp y (ori.1 _ _ hy).symm
      exact (ori.2 v p hadj).mp arc (hyp ▸ hy)
    let S : Set W := {v}ᶜ
    let C : Digraph S := ⟨fun y z => D.Adj y.val z.val⟩
    have cardS : Fintype.card S = n - 1 := by
      have c := Fintype.card_subtype_compl (fun y : W => y = v)
      have one : Fintype.card {y : W // y = v} = 1 := Fintype.card_unique
      change Fintype.card {y : W // ¬ y = v} = _
      rw [c, one, card]
    have treeS : (T.induce S).IsTree :=
      ⟨tree.connected.induce_compl_singleton_of_degree_eq_one hLeaf, tree.isAcyclic.induce S⟩
    have oriS : C.IsOrientation (T.induce S) :=
      ⟨fun y z => ori.1 y.val z.val, fun y z => ori.2 y.val z.val⟩
    let sS : S := ⟨s, hvs.symm⟩
    have uniqueS (y : S) (hy : ∀ z, ¬ C.Adj y z) : y = sS := by
      apply Subtype.ext
      apply unique
      intro z hz
      by_cases hzv : z = v
      · exact noIn y (hzv ▸ hz)
      · exact hy ⟨z, hzv⟩ hz
    let xS : S := ⟨x, hxv⟩
    have hxS : xS ≠ sS := fun eq => hx (congrArg Subtype.val eq)
    obtain ⟨q, hq, hqu⟩ := ih (n - 1) (by omega) C treeS oriS cardS sS uniqueS xS hxS
    refine ⟨q.val, hq, fun y hy => ?_⟩
    have hyv : y ≠ v := fun eq => noIn x (eq ▸ hy)
    exact congrArg Subtype.val (hqu ⟨y, hyv⟩ hy)

/-- The top four vertices of a topological order form a connected
four-vertex configuration when the oriented tree has a unique sink. -/
theorem hasFourHeart_of_unique_sink {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (card : 4 ≤ Fintype.card W) (s : W)
    (unique : ∀ x, (∀ y, ¬ D.Adj x y) → x = s) :
    HasFourHeart D := by
  classical
  obtain ⟨T, ht, ho⟩ := tree
  let n := Fintype.card W
  have hn : 4 ≤ n := card
  obtain ⟨e, order⟩ := Order.topological_order n D ht ho rfl
  let u (i : Fin 4) : W := e.symm ⟨n - 1 - i.val, by omega⟩
  have label (i : Fin 4) : (e (u i)).val = n - 1 - i.val := by simp [u]
  have s0 : u 0 = s := by
    apply unique
    intro y hy
    have lt : (e (u 0)).val < (e y).val := order _ _ hy
    have bound := (e y).isLt
    rw [label] at lt
    simp only [Fin.val_zero, Nat.sub_zero] at lt
    omega
  have inj : Function.Injective u := by
    intro i j eq
    have hEq := congrArg (fun w => (e w).val) eq
    rw [label, label] at hEq
    exact Fin.ext (by omega)
  have outUnique := existsUnique_outneighbor_of_unique_sink n D ht ho rfl s unique
  refine ⟨u, inj, ?_, ∅, by simp, by simp, ?_, by simp⟩
  · intro i hi
    have his : u i ≠ s := fun eq => hi (congrArg Fin.val (inj (eq.trans s0.symm)))
    obtain ⟨y, hy, _⟩ := outUnique (u i) his
    have lt : (e (u i)).val < (e y).val := order _ _ hy
    rw [label] at lt
    have bound := (e y).isLt
    let j : Fin 4 := ⟨n - 1 - (e y).val, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hJy : u j = y := by
      apply e.injective
      apply Fin.ext
      rw [label]
      dsimp [j]
      omega
    exact ⟨j, hj, Or.inr (hJy.symm ▸ hy)⟩
  · intro y hy _
    obtain ⟨z, hz, uniqueZ⟩ := outUnique y (by simpa [s0] using hy 0)
    apply Finset.card_eq_one.mpr
    refine ⟨z, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨uniqueZ w, fun eq => eq.symm ▸ hz⟩

/-- The official four-vertex exclusion forces two distinct sinks. -/
theorem two_sinks_of_noFourHeart {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (card : 4 ≤ Fintype.card W) (noHeart : ¬ HasFourHeart D) :
    ∃ a b : W, a ≠ b ∧ (∀ x, ¬ D.Adj a x) ∧ (∀ x, ¬ D.Adj b x) := by
  classical
  obtain ⟨T, ht, ho⟩ := tree
  let n := Fintype.card W
  have hn : 4 ≤ n := card
  obtain ⟨e, order⟩ := Order.topological_order n D ht ho rfl
  let s := e.symm ⟨n - 1, by omega⟩
  have hs (y : W) : ¬ D.Adj s y := by
    intro hy
    have lt : (e s).val < (e y).val := order _ _ hy
    have bound := (e y).isLt
    simp [s] at lt
    omega
  by_contra noPair
  apply noHeart (hasFourHeart_of_unique_sink D ⟨T, ht, ho⟩ card s ?_)
  intro x hx
  by_contra hxs
  exact noPair ⟨x, s, hxs, hx, hs⟩

/-- Once internal sinks are excluded, the two sinks counted by the
four-vertex exclusion are both terminal leaves. -/
theorem two_sink_leaves_of_noFourHeart {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (card : 4 ≤ Fintype.card W) (noHeart : ¬ HasFourHeart D)
    (allLeaves : ∀ s, (∀ x, ¬ D.Adj s x) → #{x | D.Adj x s} = 1) :
    2 ≤ #{s | #{x | D.Adj x s} = 1 ∧ ∀ x, ¬ D.Adj s x} := by
  obtain ⟨a, b, hab, ha, hb⟩ := two_sinks_of_noFourHeart D tree card noHeart
  rw [← Finset.card_pair hab]
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, allLeaves _ ha, ha⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, allLeaves _ hb, hb⟩

/-- Arc reversal exchanges the two parts outside the four-vertex configuration. -/
theorem hasFourHeart_reversal {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] :
    HasFourHeart D →
      @HasFourHeart W _ _ ⟨fun x y => D.Adj y x⟩
        (fun x y => inferInstanceAs (Decidable (D.Adj y x))) := by
  classical
  rintro ⟨u, inj, linked, A, hOutside, hIn, hOut, hCross⟩
  let B : Finset W := univ.filter (fun y => (∀ i : Fin 4, y ≠ u i) ∧ y ∉ A)
  have inB (y : W) : y ∈ B ↔ (∀ i : Fin 4, y ≠ u i) ∧ y ∉ A := by simp [B]
  have inA (y : W) (hy : ∀ i : Fin 4, y ≠ u i) (hyB : y ∉ B) : y ∈ A := by
    by_contra hyA
    exact hyB ((inB y).mpr ⟨hy, hyA⟩)
  refine ⟨u, inj, ?_, B, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, h⟩ := linked i hi
    exact ⟨j, hj, h.symm⟩
  · exact fun i hi => ((inB (u i)).mp hi).1 i rfl
  · intro x hx
    obtain ⟨near, hxA⟩ := (inB x).mp hx
    exact hOut x near hxA
  · intro y hy hyB
    exact hIn y (inA y hy hyB)
  · intro x hx y hy hyB
    obtain ⟨near, hxA⟩ := (inB x).mp hx
    exact hCross y (inA y hy hyB) x near hxA

/-- The official four-vertex exclusion also forces two distinct sources. -/
theorem two_sources_of_noFourHeart {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (card : 4 ≤ Fintype.card W) (noHeart : ¬ HasFourHeart D) :
    ∃ a b : W, a ≠ b ∧ (∀ x, ¬ D.Adj x a) ∧ (∀ x, ¬ D.Adj x b) := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
  obtain ⟨T, ht, ho⟩ := tree
  have treeR : ∃ T : SimpleGraph W, T.IsTree ∧ Dr.IsOrientation T :=
    ⟨T, ht, ⟨fun u v h => (ho.1 v u h).symm, fun u v h => ho.2 v u h.symm⟩⟩
  exact two_sinks_of_noFourHeart Dr treeR card (fun h => noHeart (hasFourHeart_reversal Dr h))

/-- Once internal sources are excluded, the two sources counted by the
four-vertex exclusion are both initial leaves. -/
theorem two_source_leaves_of_noFourHeart {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (tree : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (card : 4 ≤ Fintype.card W) (noHeart : ¬ HasFourHeart D)
    (allLeaves : ∀ s, (∀ x, ¬ D.Adj x s) → #{x | D.Adj s x} = 1) :
    2 ≤ #{s | #{x | D.Adj s x} = 1 ∧ ∀ x, ¬ D.Adj x s} := by
  obtain ⟨a, b, hab, ha, hb⟩ := two_sources_of_noFourHeart D tree card noHeart
  rw [← Finset.card_pair hab]
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, allLeaves _ ha, ha⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, allLeaves _ hb, hb⟩


end SumnerLowDegree.Heart220


open Finset
namespace SumnerLowDegree.FourWitness
open Degrees AbsorbingPairs

/-- In the two-leaf residual, every out-neighbor x that beats at least
two other out-neighbors has an exterior witness whose only win in N⁺(v)
is against x. -/
theorem private_witness
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n : ℕ} (hn : 4 ≤ n) (tour : G.IsTournament)
    (leaves : 2 ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z})
    (exc : NoSinkAbsorption G D n) (v x : V)
    (degree : #(out G.Adj univ v) = 4) (vx : G.Adj v x)
    (wins : 2 ≤ #((out G.Adj univ v).filter (G.Adj x))) :
    ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ G.Adj w v ∧ G.Adj w x ∧
      ∀ z, G.Adj v z → G.Adj w z → z=x := by
  classical
  let U := out G.Adj univ v
  let Z := insert v (U.erase x)
  have xm : x ∈ U := mem_filter.mpr ⟨mem_univ _,vx⟩
  have vm : v ∉ U := fun h => tour.1 v (mem_filter.mp h).2
  have size : Z.card = 4 := by
    rw [card_insert_of_notMem (fun h => vm (mem_of_mem_erase h)), card_erase_of_mem xm, degree]
  have fail : ¬ ∀ w ∉ Z, 2 ≤ #(Z.filter (G.Adj w)) :=
    fun h => exc ⟨2,Z,by decide,hn,size,leaves,h⟩
  push Not at fail
  obtain ⟨w, hw, few⟩ := fail
  have wvne : w ≠ v := fun e => hw (e.symm ▸ mem_insert_self _ _)
  have wxne : w ≠ x := by
    intro e
    subst w
    have sub : U.filter (G.Adj x) ⊆ Z.filter (G.Adj x) := by
      intro z hz
      obtain ⟨hu,hxz⟩ := mem_filter.mp hz
      have ne : z ≠ x := fun e => tour.1 x (e ▸ hxz)
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,hu⟩),hxz⟩
    exact (not_le_of_gt few) (wins.trans (card_le_card sub))
  have notvw : ¬ G.Adj v w := fun h => hw (mem_insert_of_mem
    (mem_erase.mpr ⟨wxne, mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  have wv := (tour.2 w v wvne).mpr notvw
  have uniq (z : V) (vz : G.Adj v z) (wz : G.Adj w z) : z=x := by
    by_contra ne
    have zv : z ≠ v := fun e => tour.1 v (e ▸ vz)
    have zmem : z ∈ Z := mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,vz⟩⟩)
    have sub : {z,v} ⊆ Z.filter (G.Adj w) := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with e|e
      · exact e.symm ▸ mem_filter.mpr ⟨zmem,wz⟩
      · exact e.symm ▸ mem_filter.mpr ⟨mem_insert_self _ _,wv⟩
    have h := card_le_card sub
    rw [card_pair zv] at h
    omega
  obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0 < #{k | #{z | D.Adj z k} = 1 ∧ ∀ z, ¬ D.Adj k z})
  obtain ⟨z,vz,wz⟩ := common_outneighbor_of_noSinkAbsorption (by omega : 3 ≤ n)
    tour ⟨l,(mem_filter.mp hl).2⟩ exc wvne.symm
  exact ⟨w,wvne,notvw,wv,uniq z vz wz ▸ wz,uniq⟩

/-- A four-element neighborhood always has a vertex of internal outdegree at least two. -/
theorem exists_active {V : Type} [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (tour : G.IsTournament)
    (U : Finset V) (size : U.card = 4) :
    ∃ x ∈ U, 2 ≤ (out G.Adj U x).card := by
  by_contra! no
  have eq : (∑ x ∈ U, (out G.Adj U x).card) = ∑ x ∈ U, (inc G.Adj U x).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have lt := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < U.card))
    (fun x hx => show (out G.Adj U x).card < (inc G.Adj U x).card by
      have := Degrees.split G.Adj tour hx
      have := no x hx
      omega)
  exact (ne_of_lt lt) eq

end SumnerLowDegree.FourWitness


open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.FourInternal
open Degrees

/-- A specified internal sink suffices under the smaller-order induction hypothesis. -/
theorem embeds_of_internal_sink
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (s : W) (sink : ∀ x, ¬ D.Adj s x) (internal : #{z | D.Adj z s} ≠ 1)
    (v : V) (low : #(out G.Adj univ v) ≤ 4) : Embeds D G := by
  by_cases h3 : #(out G.Adj univ v) ≤ 3
  · exact Internal.embeds_of_internal_sink (by omega) ih pat tree host tour s sink internal v h3
  rcases Structure.sink_partition_or_pendant_fork D tree (by omega) s sink internal with h|h
  · obtain ⟨A,B,parts,disj,ha,hb,cross⟩ := h
    exact Balanced.embeds_of_sink_partition hn ih pat tree host tour s v sink low parts disj ha hb cross
  · obtain ⟨a,b,hab,_,_,has,hbs,leaf,only⟩ := h
    refine Fork.embeds_of_pendant_fork (by omega) ih pat tree host tour a b s hab has hbs ?_ ?_ sink only v (by omega)
    · intro x h
      by_cases e : x=s
      · exact sink a (e ▸ h)
      · exact (leaf x e).2 h
    · intro x h
      by_contra e
      exact (leaf x e).1 h


theorem embeds_of_internal_source
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (s : W) (source : ∀ x, ¬ D.Adj x s) (internal : #{z | D.Adj s z} ≠ 1)
    (v : V) (low : #(inc G.Adj univ v) ≤ 4) : Embeds D G := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  obtain ⟨T, ht, ho⟩ := tree
  apply embeds_rev
  exact embeds_of_internal_sink (D := Dr) (G := Gr) hn ih pat
    ⟨T, ht, ⟨fun u v h => (ho.1 v u h).symm, fun u v h => ho.2 v u h.symm⟩⟩
    host (Reversal.reverseTour G.Adj tour) s source internal v low


end SumnerLowDegree.FourInternal


open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FourResidual
open Degrees

/-- Extra data forced at every vertex with exactly four outgoing arcs in
a counterexample. The incoming version reverses both digraphs. -/
def Constraints {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  (∀ s, (∀ z, ¬ D.Adj s z) → #{z | D.Adj z s} = 1) ∧
  (2 ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z}) ∧
  (∀ x, G.Adj v x → 2 ≤ #((out G.Adj univ v).filter (G.Adj x)) →
    ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ G.Adj w v ∧ G.Adj w x ∧
          ∀ z, G.Adj v z → G.Adj w z → z = x)

theorem constraints_of_nonembedding {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {G : Digraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n)
    (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (deg : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G) : Constraints D G v := by
  have every (s : W) (sink : ∀ z, ¬ D.Adj s z) : #{z | D.Adj z s}=1 := by
    by_contra h
    exact bad (FourInternal.embeds_of_internal_sink hn ih pat tree host tour s sink h v deg.le)
  have two := Heart220.two_sink_leaves_of_noFourHeart D tree (by omega) heart every
  exact ⟨every,two,fun x hx h => FourWitness.private_witness (by omega) tour two exc v x deg hx h⟩

/-- R4.H2 with the proved lower bound and additional restrictions on both degree-four sides. -/
def Residual : Prop := ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        (∀ v, 4 ≤ (Degrees.inc G.Adj univ v).card ∧ 4 ≤ (Degrees.out G.Adj univ v).card) → (∀ v, #(out G.Adj univ v) = 4 → Constraints D G v) →
        (∀ v, #(inc G.Adj univ v) = 4 →
          (∀ s, (∀ z, ¬ D.Adj z s) → #{z | D.Adj s z} = 1) ∧
          2 ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w}) → Embeds D G

theorem r4h2_iff_four_residual :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 ↔ Residual := by
  constructor
  · intro h n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score sinks sources _ _ _
    exact h n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources
  · intro h
    apply ExactThree.atLeastFour_suffices
    intro n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score sinks sources high
    by_contra bad
    apply bad
    apply h n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources high
    · intro v deg
      exact constraints_of_nonembedding (by omega) ih pat tree host tour heart sinks v deg bad
    · intro v deg
      have every (s : W) (source : ∀ z, ¬ D.Adj z s) : #{z | D.Adj s z} = 1 := by
        by_contra h
        exact bad (FourInternal.embeds_of_internal_source (by omega) ih pat tree host tour s source h v deg.le)
      exact ⟨every, Heart220.two_source_leaves_of_noFourHeart D tree (by omega) heart every⟩

end SumnerLowDegree.FourResidual

#print axioms SumnerLowDegree.FourResidual.r4h2_iff_four_residual
