/-
Erdős 628. Boundary patterns and partial gluing.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.

Partial results for chromatic number 8. New statements in E628.P87.
See smallSeparator (two anticomplete nonbipartite sides, cut of size
at most ten), elevenCells, redOrBlue, activeCover, privateDistinguish,
rectangleCount, charged and coverContact. The latter uses a minimum
order hypothesis. See activeSplit and lowAgree for connected witnesses.
The general (6,3) problem remains open here.
Includes the preceding consolidated file for standalone replay.
-/
/-
Erdős 628. Neighbour covers, geodesic signatures and two-colour chains.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.

Partial results for chromatic number 8. No clique bound is used here.
New statements under E628.P86. See coverRank, recover, unavoidable,
realization, fullRank, twenty, simultaneous, lengthFloor, exactShortest,
allPositions, privateExact, minimalCover and loss. Shortest is relative
to the domain in its argument. To prescribe an endpoint pair first
move the other neighbours to the base using recover and enlarge.
Includes the prerequisite Traces85 file to allow standalone replay.
-/
/-
Erdős 628. Transversals, shared colours and two odd cycles through a private vertex.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.

Partial result only. All new declarations are under E628.P85.
See dual, traceExact, intersection, allFive, corePaths, rowObstruction,
localCut, singled, mirror, mirrorCut, transfer and narrow. The palette and its two spare
colours in mirror are chosen before varying the private vertex and the
critical subgraph. A path may depend on that subgraph.
The base file below is included to keep the result reproducible.
-/
/-
Erdős 628. Auxiliary paths, forced singletons and critical subgraphs.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 18 December 2026.

This is a research file. The full partition remains open. The new results
are in namespace E628.P84. In particular pathIff and packIff are exact,
sparsePins and pathMove are sufficient conditions and frameDemands gives
necessary conditions on a hypothetical counterexample, including the
restrictions imposed by both exterior colourings and the common core.
The subgraph in projectedRank retains only the pinned spokes at one vertex.
There is no simultaneous deletion of spokes at different vertices.

The first portion combines selected P83 results of this project with the
majority and local triple arguments of Derived03 by the same authors.
Earlier provenance and credits are retained below. The parent reduction
R2 by @aptimass is required under its upstream module name. Lean 4.33.1.
-/
import OMAReductions.R_Erdos628_erdos_628_R2
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Basic

/-
Erdős 628, P83. Conditional results for the Tihany problem.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
For the public research branch. The material retained here supports conditional partition tests.
Build with Lean 4.33.1 and the project's Mathlib. Requires the accepted
R2 file by @aptimass. The first modules below are earlier project results
(PR #299239 and previous results). Main new results are in E628.P83.
The extraction of MI07 was inspired by @yooeonwoo #54388.
-/

namespace OMA.R_Erdos628_erdos_628_R2_H2_R1

section
open Finset
open OMA.R_Erdos628_erdos_628_R2

variable {V : Type} [DecidableEq V] {r : Finset V → ℕ} {W A B : Finset V} {a b : ℕ}

theorem rankCore (small : ∀ S, r S ≤ S.card)
    (un : ∀ S T, r (S ∪ T) ≤ r S + r T)
    (hi : a ≤ r A) :
    ∃ C ⊆ A, r C = a ∧ ∀ x ∈ C, r (C.erase x) < a := by
  let F := A.powerset.filter fun C => a ≤ r C
  obtain ⟨C, hC, hm⟩ := exists_min_image F Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hi⟩⟩
  obtain ⟨s,h⟩ := mem_filter.mp hC
  have sc := mem_powerset.mp s
  have crit : ∀ x ∈ C, r (C.erase x) < a := by
    intro x hx
    by_contra! hn
    exact (not_le.mpr (card_lt_card (erase_ssubset hx))) (hm (C.erase x)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x C).trans sc),hn⟩))
  refine ⟨C, sc, le_antisymm ?_ h, crit⟩
  by_cases hc : C.Nonempty
  · obtain ⟨x,hx⟩ := hc
    have u := un {x} (C.erase x)
    rw [singleton_union, insert_erase hx] at u
    have l := small {x}
    rw [card_singleton] at l
    have := crit x hx
    omega
  · have := small C
    rw [not_nonempty_iff_eq_empty.mp hc,card_empty] at this
    rw [not_nonempty_iff_eq_empty.mp hc]
    omega

end
section
open Finset OMA.R_Erdos628_erdos_628_R2
variable {V : Type} {W : Finset V} {a b : ℕ}

theorem rankSmall (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S)) (S : Finset V) : r S ≤ S.card := by
  obtain ⟨_,_,e⟩ := (minimum S).1
  rw [← e]
  exact card_image_le

end
end OMA.R_Erdos628_erdos_628_R2_H2_R1
namespace E628.Block
open Finset OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def rk (S : Finset V) := (G.induce (S : Set V)).chromaticNumber.toNat
def Stable (S : Finset V) := ∀ p ∈ S, ∀ q ∈ S, ¬ G.Adj p q
def Proper (X : Finset V) (f : V → ℕ) :=
  ∀ p ∈ X, ∀ q ∈ X, G.Adj p q → f p ≠ f q
def Critical (B : Finset V) (b : ℕ) :=
  rk G B = b ∧ ∀ u ∈ B, rk G (B.erase u) < b
def Split (W : Finset V) (a b : ℕ) :=
  ∃ S ⊆ W, a ≤ rk G S ∧ b ≤ rk G (W \ S)
noncomputable def nb (B : Finset V) (x : V) : Finset V := by
  classical
  exact B.filter (G.Adj x)
variable {W B I P D X : Finset V} {a b : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem nbMem {x y : V} : y ∈ nb G B x ↔ y ∈ B ∧ G.Adj x y := by
  classical
  unfold nb
  exact mem_filter

theorem rmono (h : D ⊆ B) : rk G D ≤ rk G B :=
  (join_facts G (rk G) (color_minimum G)).1 h

theorem runion (A B : Finset V) : rk G (A ∪ B) ≤ rk G A + rk G B :=
  (join_facts G (rk G) (color_minimum G)).2.1 A B

omit [DecidableEq V] in
theorem stableLow (h : Stable G P) : rk G P ≤ 1 := by
  let f := fun _ : V => (0 : ℕ)
  have hi : P.image f ⊆ {0} := by
    rintro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_singleton_self _
  have hv : rk G P ≤ (P.image f).card :=
    (color_minimum G P).2 ⟨f, fun x hx y hy e => False.elim (h x hx y hy e),rfl⟩
  exact hv.trans (by simpa using card_le_card hi)

/-- I may be any independent class whose removal saves one colour on the low side. -/
def Class (X I : Finset V) (a : ℕ) :=
  I ⊆ X ∧ Stable G I ∧ rk G (X \ I) + 2 ≤ a

/-- Recognize a removable class in a proper colouring taking fewer than a colours. -/
theorem colorClass {f : V → ℕ} (hf : Proper G X f) (size : (X.image f).card < a)
    {u : ℕ} (hu : u ∈ X.image f) : Class G X (X.filter (fun x => f x = u)) a := by
  let I := X.filter fun x => f x = u
  refine ⟨filter_subset _ _,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨xw,xe⟩ := mem_filter.mp hx
    obtain ⟨yw,ye⟩ := mem_filter.mp hy
    exact hf x xw y yw e (xe.trans ye.symm)
  have r : rk G (X \ I) ≤ ((X \ I).image f).card :=
    (color_minimum G (X \ I)).2 ⟨f,fun x hx y hy =>
      hf x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,rfl⟩
  have sub : (X \ I).image f ⊆ (X.image f).erase u := by
    intro _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨xw,xn⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun e => xn (mem_filter.mpr ⟨xw,e⟩),mem_image_of_mem f xw⟩
  have lb := r.trans (card_le_card sub)
  have strict := card_lt_card (erase_ssubset hu)
  change rk G (X \ I) + 2 ≤ a
  omega

end E628.Block
namespace E628.Partners
open Finset E628.Block OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K B A X I J S T : Finset V} {a b : ℕ} {t x : V}

omit [Fintype V] in
theorem lowOutside (ns : ¬ Split G W a b) (bw : B ⊆ W) (rb : b ≤ rk G B) :
    rk G (W \ B) < a := by
  by_contra! h
  exact ns ⟨W \ B,sdiff_subset,h,by rw [Finset.sdiff_sdiff_eq_self bw]; exact rb⟩

/-- The signature of a colouring consists of the points in I that see
every available colour on K. -/
noncomputable def sig (K I : Finset V) (g : V → ℕ) : Finset V := by
  classical
  exact I.filter fun x => ∀ c ∈ K.image g, ∃ y ∈ K, G.Adj x y ∧ g y = c

omit [Fintype V] [DecidableEq V] in
theorem sigMem {g : V → ℕ} : x ∈ sig G K I g ↔
    x ∈ I ∧ ∀ c ∈ K.image g, ∃ y ∈ K, G.Adj x y ∧ g y = c := by
  classical
  unfold sig
  exact mem_filter

/-- All points of an independent block outside the signature can be
absorbed at the same time, without using any new colours. -/
theorem absorb {g : V → ℕ} (hg : Proper G K g) (st : Stable G I)
    (dis : Disjoint K I) :
    rk G (K ∪ (I \ sig G K I g)) ≤ (K.image g).card := by
  classical
  let D := I \ sig G K I g
  have can : ∀ x ∈ D, ∃ c ∈ K.image g, ∀ y ∈ K, G.Adj x y → g y ≠ c := by
    intro u hu
    obtain ⟨ui,no⟩ := mem_sdiff.mp hu
    have h : ¬ (∀ j ∈ K.image g, ∃ y ∈ K, G.Adj u y ∧ g y = j) :=
      fun q => no ((sigMem G).mpr ⟨ui,q⟩)
    push Not at h
    exact h
  choose! c cc ok using can
  let f := fun u => if u ∈ K then g u else c u
  have eq : ∀ u ∈ K, f u = g u := fun _ h => if_pos h
  have neq : ∀ u ∈ D, f u = c u :=
    fun _ h => if_neg (fun z => disjoint_left.mp dis z (mem_sdiff.mp h).1)
  have proper : Proper G (K ∪ D) f := by
    intro u hu v hv uv
    rcases mem_union.mp hu with uk|ud <;> rcases mem_union.mp hv with vk|vd
    · rw [eq u uk,eq v vk]
      exact hg _ uk _ vk uv
    · rw [eq u uk,neq v vd]
      exact ok v vd u uk uv.symm
    · rw [neq u ud,eq v vk]
      exact (ok u ud v vk uv).symm
    · exact False.elim (st _ (mem_sdiff.mp ud).1 _ (mem_sdiff.mp vd).1 uv)
  have sub : (K ∪ D).image f ⊆ K.image g := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hu with uk|ud
    · rw [eq u uk]
      exact mem_image_of_mem _ uk
    · rw [neq u ud]
      exact cc _ ud
  exact le_trans ((color_minimum G (K ∪ D)).2 ⟨f,proper,rfl⟩) (card_le_card sub)

/-- Replacing t by any point x that completes K forces *all* the colours
on the other side to occur among neighbours of x that see the entire
palette on K. The colourings of the two sides can be chosen independently. -/
theorem forcedColors (bal : a + b = rk G W + 1)
    {f g : V → ℕ} (hf : Proper G (W \ insert x K) f)
    (hfsize : ((W \ insert x K).image f).card < a)
    (hg : Proper G K g) (hgsize : (K.image g).card < b)
    {c : ℕ} (hc : c ∈ (W \ insert x K).image f) :
    ∃ z ∈ sig G K (W \ K) g, G.Adj x z ∧ f z = c := by
  classical
  let Y := W \ insert x K
  let I := Y.filter fun z => f z = c
  have cl : Class G Y I a := colorClass G hf hfsize hc
  let J := I.filter (G.Adj x)
  have ju : J ⊆ I := filter_subset _ _
  have sk : Disjoint K J := disjoint_left.mpr (fun _ zk zj =>
    (mem_sdiff.mp (cl.1 (ju zj))).2 (mem_insert_of_mem zk))
  have st : Stable G J := fun u hu v hv => cl.2.1 _ (ju hu) _ (ju hv)
  by_contra! fail
  have empty : sig G K J g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨zj,hit⟩ := (sigMem G).mp hz
    have zw := (mem_sdiff.mp (cl.1 (ju zj))).1
    have zk : z ∉ K := fun m => disjoint_left.mp sk m zj
    have e := (mem_filter.mp zj).2
    exact fail z ((sigMem G).mpr ⟨mem_sdiff.mpr ⟨zw,zk⟩,hit⟩) e (mem_filter.mp (ju zj)).2
  have absorbJ := absorb G hg st sk
  rw [empty,sdiff_empty] at absorbJ
  have un : Stable G (insert x (I \ J)) := by
    intro u hu v hv edge
    rcases mem_insert.mp hu with ux|ud <;> rcases mem_insert.mp hv with vx|vd
    · exact edge.ne (ux.trans vx.symm)
    · subst u
      exact (mem_sdiff.mp vd).2 (mem_filter.mpr ⟨(mem_sdiff.mp vd).1,edge⟩)
    · subst v
      exact (mem_sdiff.mp ud).2 (mem_filter.mpr ⟨(mem_sdiff.mp ud).1,edge.symm⟩)
    · exact cl.2.1 _ (mem_sdiff.mp ud).1 _ (mem_sdiff.mp vd).1 edge
  have cover : W ⊆ ((Y \ I) ∪ insert x (I \ J)) ∪ (K ∪ J) := by
    intro z hz
    by_cases ex : z = x
    · subst z
      exact mem_union_left _ (mem_union_right _ (mem_insert_self _ _))
    by_cases zk : z ∈ K
    · exact mem_union_right _ (mem_union_left _ zk)
    by_cases zj : z ∈ J
    · exact mem_union_right _ (mem_union_right _ zj)
    by_cases zi : z ∈ I
    · exact mem_union_left _ (mem_union_right _
        (mem_insert_of_mem (mem_sdiff.mpr ⟨zi,zj⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hz,fun h => (mem_insert.mp h).elim ex zk⟩,zi⟩))
  have u := (rmono G cover).trans (runion G _ _)
  have v := runion G (Y \ I) (insert x (I \ J))
  have w := stableLow G un
  have l := cl.2.2
  omega

/-- The common set of all single-vertex completions. -/
noncomputable def completeAt (W K : Finset V) (b : ℕ) : Finset V := by
  classical
  exact (W \ K).filter fun y => b ≤ rk G (insert y K)

omit [Fintype V] in
theorem completeMem : x ∈ completeAt G W K b ↔ x ∈ W \ K ∧ b ≤ rk G (insert x K) := by
  classical
  unfold completeAt
  exact mem_filter
theorem visibleNeighbors (bal : a + b = rk G W + 1)
    (kw : K ⊆ W) (hx : x ∈ completeAt G W K b)
    {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (lo : rk G (W \ insert x K) < a) :
    let R := sig G K (W \ K) g
    a - 1 ≤ (nb G R x).card ∧
    ∀ y ∈ W \ insert x K, ∃ z ∈ nb G R x, ¬ G.Adj y z := by
  classical
  intro R
  let D := W \ insert x K
  obtain ⟨f,hf,eq⟩ := (color_minimum G D).1
  change (D.image f).card = rk G D at eq
  have hit : ∀ c ∈ D.image f, ∃ z ∈ nb G R x, f z = c := by
    intro c hc
    obtain ⟨z,rz,e,fc⟩ := forcedColors G (x := x) bal hf (eq.trans_lt lo) hg size hc
    exact ⟨z,(nbMem G).mpr ⟨rz,e⟩,fc⟩
  obtain ⟨xw,high⟩ := (completeMem G).mp hx
  have sub : insert x K ⊆ W := insert_subset (mem_sdiff.mp xw).1 kw
  have up := runion G {x} K
  rw [singleton_union] at up
  have one := rankSmall G (rk G) (color_minimum G) {x}
  rw [card_singleton] at one
  have rkK : rk G K ≤ (K.image g).card := (color_minimum G K).2 ⟨g,hg,rfl⟩
  have h := runion G D (insert x K)
  rw [show D ∪ insert x K = W from sdiff_union_of_subset sub] at h
  constructor
  · have ia : D.image f ⊆ (nb G R x).image f := fun _ hc => mem_image.mpr (hit _ hc)
    have l := (card_le_card ia).trans card_image_le
    omega
  · intro y hy
    obtain ⟨z,nz,col⟩ := hit _ (mem_image_of_mem f (show y ∈ D from hy))
    obtain ⟨zR,xz⟩ := (nbMem G).mp nz
    obtain ⟨zw,zk⟩ := mem_sdiff.mp ((sigMem G).mp zR).1
    have zd : z ∈ D := mem_sdiff.mpr ⟨zw,fun h => (mem_insert.mp h).elim xz.ne.symm zk⟩
    exact ⟨z,nz,fun e => hf y hy z zd e col.symm⟩

noncomputable def common (W K : Finset V) : Finset V := by
  classical
  exact (W \ K).filter fun z => ∀ u ∈ K, G.Adj z u

theorem commonMem : x ∈ common G W K ↔ x ∈ W \ K ∧ ∀ u ∈ K, G.Adj x u := by
  classical
  unfold common
  exact mem_filter

omit [DecidableEq V] in
theorem clRank (cl : G.IsClique (K : Set V)) : rk G K = K.card := by
  obtain ⟨f,hf,eq⟩ := (color_minimum G K).1
  have inj : Set.InjOn f (K : Set V) := by
    intro u hu v hv e
    by_contra ne
    exact hf _ hu _ hv (cl hu hv ne) e
  exact eq.symm.trans (card_image_of_injOn inj)

theorem enlargeClique (cl : G.IsClique (K : Set V)) (sy : S ⊆ common G W K)
    (cs : G.IsClique (S : Set V)) : G.IsClique ((K ∪ S : Finset V) : Set V) := by
  intro u hu v hv ne
  rcases mem_union.mp hu with uk|us <;> rcases mem_union.mp hv with vk|vs
  · exact cl uk vk ne
  · exact (((commonMem G).mp (sy vs)).2 u uk).symm
  · exact ((commonMem G).mp (sy us)).2 v vk
  · exact cs us vs ne

/-- For a clique the signature of an optimal colouring is exactly the
common neighbourhood, and any of its points is a completion. -/
theorem cliquePalette (cl : G.IsClique (K : Set V)) (sz : K.card + 1 = b)
    {g : V → ℕ} (hg : Proper G K g) :
    sig G K (W \ K) g = common G W K ∧ common G W K ⊆ completeAt G W K b := by
  constructor
  · ext v
    rw [sigMem, commonMem]
    refine ⟨fun ⟨m,h⟩ => ⟨m,?_⟩,fun ⟨m,h⟩ => ⟨m,?_⟩⟩
    · intro u uk
      obtain ⟨y,yk,e,equ⟩ := h _ (mem_image_of_mem _ uk)
      by_cases sy : y = u
      · exact sy ▸ e
      exact False.elim (hg _ yk _ uk (cl yk uk sy) equ)
    · intro c hc
      obtain ⟨u,uk,rfl⟩ := mem_image.mp hc
      exact ⟨u,uk,h u uk,rfl⟩
  · intro v hv
    have vw := ((commonMem G).mp hv).1
    have sv : G.IsClique (({v} : Finset V) : Set V) := by
      intro u hu w hw ne
      exact False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hw).symm))
    have h := clRank G (enlargeClique G cl (singleton_subset_iff.mpr hv) sv)
    rw [union_comm,singleton_union,card_insert_of_notMem (mem_sdiff.mp vw).2,sz] at h
    exact (completeMem G).mpr ⟨vw,h.ge⟩

end E628.Partners
namespace E628.Escape
open Finset E628.Block E628.Partners OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K B R Q T : Finset V} {a b : ℕ} {x y : V}

theorem cliqueAdd (ck : G.IsClique (K : Set V)) (hx : x ∈ common G W K) :
    G.IsClique (↑(insert x K) : Set V) := by
  rw [coe_insert]
  exact ck.insert (fun y hy _ => ((commonMem G).mp hx).2 y hy)

theorem faceDegree (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bw : B ⊆ W) (cb : G.IsClique (B : Set V)) (size : B.card = b)
    (low : rk G (W \ B) < a) : a - 1 ≤ (common G W B).card := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < B.card by omega)
  let K := B.erase t
  have ksub : K ⊆ B := erase_subset _ _
  have ck : G.IsClique (K : Set V) := fun _ hu _ hv e => cb (ksub hu) (ksub hv) e
  have kt : insert t K = B := insert_erase ht
  have sz' : K.card + 1 = b := by
    have eq := card_insert_of_notMem (notMem_erase t B)
    change (insert t K).card = K.card + 1 at eq
    rw [kt,size] at eq
    exact eq.symm
  have tr : t ∈ common G W K := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨bw ht,notMem_erase _ _⟩,fun y hy => cb ht (ksub hy) (mem_erase.mp hy).1.symm⟩
  obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
  change (K.image g).card = rk G K at eq
  rw [clRank G ck] at eq
  have p : Proper G K g := hg
  obtain ⟨er,sub⟩ := cliquePalette G (W := W) ck sz' p
  have l : rk G (W \ insert t K) < a := by rw [kt]; exact low
  have dn := (visibleNeighbors G bal (ksub.trans bw) (sub tr) p (by omega) l).1
  rw [er] at dn
  apply dn.trans
  apply card_le_card
  intro v hv
  obtain ⟨vr,tv⟩ := (nbMem G).mp hv
  obtain ⟨vw,vk⟩ := mem_sdiff.mp ((commonMem G).mp vr).1
  have vb : v ∉ B := fun h => (mem_insert.mp (kt.symm ▸ h : v ∈ insert t K)).elim tv.ne.symm vk
  have d : v ∈ common G W B := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨vw,vb⟩,fun y hy => ?_⟩
    rw [← kt] at hy
    rcases mem_insert.mp hy with rfl|yk
    · exact tv.symm
    exact ((commonMem G).mp vr).2 y yk
  exact d

end E628.Escape
/-!
Erdős 628. Strategic review after P82, Rafael Jerônimo (@rafajero) with Codex.
Conditional auxiliary lemma. Reuses color_minimum and join_facts by @aptimass.
Labels of X in g and of Y in f lie in B and give a proper colouring
of the union of the terminals. No assumption of unique colourings.
-/

namespace E628.Matched
open Finset OMA.R_Erdos628_erdos_628_R2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W X Y : Finset V} {f g : V → ℕ} {P B K : Finset ℕ}

noncomputable def chi (G : SimpleGraph V) (A : Finset V) :=
  (G.induce (A : Set V)).chromaticNumber.toNat

def Paint (G : SimpleGraph V) (A : Finset V) (f : V → ℕ) (P : Finset ℕ) : Prop :=
  (∀ x ∈ A, f x ∈ P) ∧ (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y)

def box (W X Y : Finset V) (f g : V → ℕ) (K : Finset ℕ) : Finset V :=
  W.filter fun v => (v ∉ X → f v ∉ K) ∧ (v ∉ Y → g v ∉ K)

omit [DecidableEq V] in
private theorem cost {A : Finset V} (h : Paint G A f P) : chi G A ≤ P.card := by
  have b : chi G A ≤ (A.image f).card := (color_minimum G A).2 ⟨f,h.2,rfl⟩
  apply b.trans
  apply card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact h.1 x hx

private theorem cover {A C D : Finset V} (sub : A ⊆ C ∪ D) :
    chi G A ≤ chi G C + chi G D :=
  let h := join_facts G (chi G) (color_minimum G)
  (h.1 sub).trans (h.2.1 C D)

omit [DecidableEq V] in
private theorem discard {A : Finset V} (h : Paint G A f P) (K : Finset ℕ) :
    chi G (A.filter fun v => f v ∈ K) ≤ K.card := by
  apply cost (f := f)
  exact ⟨fun _ u => (mem_filter.mp u).2, fun x u y v =>
    h.2 x (mem_filter.mp u).1 y (mem_filter.mp v).1⟩

omit [DecidableEq V] in
private theorem kept {A C : Finset V} (h : Paint G A f P)
    (a : C ⊆ A) (k : ∀ v ∈ C, f v ∉ K) : chi G C ≤ (P \ K).card := by
  apply cost (f := f)
  exact ⟨fun x u => mem_sdiff.mpr ⟨h.1 x (a u), k x u⟩,
    fun x u y v => h.2 x (a u) y (a v)⟩

/-- Remove K from both palettes. Every removed label costs twice its value
on the whole box and once on the part outside the terminals. -/
theorem boxRanks (h : chi G W = P.card + B.card)
    (dis : Disjoint X Y) (bp : B ⊆ P)
    (hf : Paint G (W \ X) f P) (hg : Paint G (W \ Y) g P)
    (tx : ∀ x ∈ X, g x ∈ B) (ty : ∀ y ∈ Y, f y ∈ B)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → g x ≠ f y)
    (hk : K ⊆ B) :
    let M := box W X Y f g K
    chi G M = (P \ K).card + (B \ K).card ∧
    chi G (M \ (X ∪ Y)) = (P \ K).card ∧
    chi G (M \ X) = (P \ K).card ∧ chi G (M \ Y) = (P \ K).card := by
  let M := box W X Y f g K
  let A := (W \ X).filter fun v => f v ∈ K
  let D := (W \ Y).filter fun v => g v ∈ K
  have hw : W ⊆ M ∪ (A ∪ D) := by
    intro v hv
    by_cases m : v ∈ A ∪ D
    · exact mem_union_right _ m
    refine mem_union_left _ (mem_filter.mpr ⟨hv, ?_, ?_⟩)
    · exact fun nx fk => m (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,nx⟩, fk⟩))
    · exact fun ny gk => m (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,ny⟩, gk⟩))
  have lower := (cover (G := G) hw).trans (Nat.add_le_add_left
    ((cover (G := G) (Subset.refl (A ∪ D))).trans
      (Nat.add_le_add (discard hf K) (discard hg K))) _)
  have k₁ := card_sdiff_add_card_eq_card (hk.trans bp)
  have k₂ := card_sdiff_add_card_eq_card hk
  have right : chi G (M \ X) ≤ (P \ K).card := by
    apply kept hf
    · intro v hv
      obtain ⟨m,nx⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,nx⟩
    · intro v hv
      obtain ⟨m,nx⟩ := mem_sdiff.mp hv
      exact (mem_filter.mp m).2.1 nx
  have left : chi G (M \ Y) ≤ (P \ K).card := by
    apply kept hg
    · intro v hv
      obtain ⟨m,ny⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,ny⟩
    · intro v hv
      obtain ⟨m,ny⟩ := mem_sdiff.mp hv
      exact (mem_filter.mp m).2.2 ny
  let T := M ∩ (X ∪ Y)
  have ends : chi G T ≤ (B \ K).card := by
    apply cost (f := fun v => if v ∈ X then g v else f v)
    have info (x) (u : x ∈ T) :
        (x ∈ W \ Y ∧ x ∈ X ∧ g x ∉ K) ∨ (x ∈ W \ X ∧ x ∈ Y ∧ f x ∉ K) := by
      obtain ⟨m,xy⟩ := mem_inter.mp u
      obtain ⟨w,a,d⟩ := mem_filter.mp m
      rcases mem_union.mp xy with hx | hy
      · have n : x ∉ Y := disjoint_left.mp dis hx
        exact Or.inl ⟨mem_sdiff.mpr ⟨w,n⟩, hx, d n⟩
      · have n : x ∉ X := disjoint_left.mp dis.symm hy
        exact Or.inr ⟨mem_sdiff.mpr ⟨w,n⟩, hy, a n⟩
    constructor
    · intro x u
      dsimp only
      rcases info x u with ⟨_,hx,z⟩ | ⟨n,hy,z⟩
      · rw [if_pos hx]
        exact mem_sdiff.mpr ⟨tx x hx,z⟩
      · rw [if_neg (mem_sdiff.mp n).2]
        exact mem_sdiff.mpr ⟨ty x hy,z⟩
    · intro x u y v adj
      dsimp only
      rcases info x u with ⟨m,hx,_⟩ | ⟨m,hx,_⟩ <;>
        rcases info y v with ⟨n,hy,_⟩ | ⟨n,hy,_⟩
      · rw [if_pos hx,if_pos hy]
        exact hg.2 _ m _ n adj
      · rw [if_pos hx,if_neg (mem_sdiff.mp n).2]
        exact cross _ hx _ hy adj
      · rw [if_neg (mem_sdiff.mp m).2,if_pos hy]
        exact (cross _ hy _ hx adj.symm).symm
      · rw [if_neg (mem_sdiff.mp m).2,if_neg (mem_sdiff.mp n).2]
        exact hf.2 _ m _ n adj
  have both : M ⊆ (M \ (X ∪ Y)) ∪ T := by
    intro v hv
    by_cases e : v ∈ X ∪ Y
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,e⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,e⟩)
  have bound := (cover (G := G) both).trans (Nat.add_le_add_left ends _)
  have mono : ∀ {C D : Finset V}, C ⊆ D → chi G C ≤ chi G D := (join_facts G (chi G) (color_minimum G)).1
  have xle : chi G (M \ (X ∪ Y)) ≤ chi G (M \ X) :=
    mono (sdiff_subset_sdiff (Subset.refl M) subset_union_left)
  have yle : chi G (M \ (X ∪ Y)) ≤ chi G (M \ Y) :=
    mono (sdiff_subset_sdiff (Subset.refl M) subset_union_right)
  change chi G M = _ ∧ chi G (M \ (X ∪ Y)) = _ ∧ chi G (M \ X) = _ ∧ chi G (M \ Y) = _
  omega

end E628.Matched

/- Mining, 17 Dec 2026. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Sources: @yooeonwoo #54388 extendThree, E628-149 and E628-420.
   R is the exterior of a bipartite region, one side consisting of a,c. -/
namespace Mine628
variable {V C : Type} (G : SimpleGraph V) (R : V → Prop)
def Good (f : V → C) := ∀ x y, R x → R y → G.Adj x y → f x ≠ f y
def Miss (a : V) (f : V → C) (i : C) :=
  ∀ x, R x → G.Adj a x → f x ≠ i

/-- A separator of the two colors separates the corresponding neighbor classes.
    Equivalently no two such neighbors are linked in the bichromatic subgraph. -/
def Break (a : V) (f : V → C) (i j : C) :=
  ∃ U : V → Prop,
   (∀ x y, R x → R y → G.Adj x y → (f x = i ∨ f x = j) →
      (f y = i ∨ f y = j) → (U x ↔ U y)) ∧
   (∀ x, R x → G.Adj a x → f x = i → U x) ∧
   (∀ x, R x → G.Adj a x → f x = j → ¬ U x)

theorem flip [DecidableEq C] {f : V → C} {i j : C} {a : V}
    (hf : Good G R f) (h : Break G R a f i j) :
    ∃ g, Good G R g ∧ Miss G R a g i ∧
      (∀ x, g x = f x ∨ (f x = i ∨ f x = j) ∧ (g x = i ∨ g x = j)) := by
  classical
  obtain ⟨U,cl,left,right⟩ := h
  let g (x : V) := if U x then Equiv.swap i j (f x) else f x
  have law (x : V) : g x = f x ∨ (f x = i ∨ f x = j) ∧ (g x = i ∨ g x = j) := by
    by_cases hi : f x = i
    · by_cases h : U x <;> simp [g,hi,h]
    by_cases hj : f x = j
    · by_cases h : U x <;> simp [g,hj,h]
    left; simp [g,Equiv.swap_apply_of_ne_of_ne hi hj]
  refine ⟨g,?_,?_,law⟩
  · intro x y rx ry e eq
    have d := hf x y rx ry e
    have b : (f x = i ∨ f x = j) ∧ (f y = i ∨ f y = j) := by
      have := law x
      have := law y
      grind
    have u := cl x y rx ry e b.1 b.2
    by_cases l : U x
    · exact d ((Equiv.swap i j).injective (by simpa [g,l,u.mp l] using eq))
    · exact d (by simpa [g,l,mt u.mpr l] using eq)
  · intro x r e eq
    by_cases l : U x
    · have z : f x = j := (Equiv.swap i j).injective (by simpa [g,l] using eq)
      exact right x r e z l
    · exact l (left x r e (by simpa [g,l] using eq))

end Mine628

/-! P83. Conditional results on the Erdős–Lovász partition problem.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace E628.P83
open Finset Block Partners Escape Matched OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W Q X Y : Finset V} {a b : ℕ}

def MaximalSize (G : SimpleGraph V) (W Q : Finset V) :=
  ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card

/-- First move a face out of the maximum clique, one vertex at a time. -/
theorem outsideFace (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (ns : ¬ Split G W a b) (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (lo : b ≤ Q.card) (hi : Q.card < a) :
    ∃ Y ⊆ W, G.IsClique (Y : Set V) ∧ Y.card = b ∧ Disjoint Y Q := by
  classical
  let F := W.powerset.filter fun (D : Finset V) => G.IsClique (D : Set V) ∧ D.card = b
  obtain ⟨D,dq,sz⟩ := exists_subset_card_eq lo
  have df : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (dq.trans qw),
    fun _ u _ v d => cq (dq u) (dq v) d,sz⟩
  obtain ⟨Y,yf,mn⟩ := exists_min_image F (fun S => (S ∩ Q).card) ⟨D,df⟩
  obtain ⟨ys,cy,ey⟩ := mem_filter.mp yf
  have yw := mem_powerset.mp ys
  refine ⟨Y,yw,cy,ey,disjoint_left.mpr ?_⟩
  intro t ty tq
  have r : b ≤ rk G Y := by rw [clRank G cy,ey]
  have deg := faceDegree G bal hb yw cy ey (lowOutside G ns yw r)
  have ex : ∃ x ∈ common G W Y, x ∉ Q := by
    by_contra! no
    have sub : common G W Y ⊆ Q.erase t := by
      intro x hx
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp ((commonMem G).mp hx).1).2
        (e.symm ▸ ty), no x hx⟩
    have lt := (card_le_card sub).trans_lt (card_erase_lt_of_mem tq)
    omega
  obtain ⟨x,hx,nq⟩ := ex
  obtain ⟨xw,ny⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  let C := insert x (Y.erase t)
  have sub : C ⊆ insert x Y := insert_subset_insert x (erase_subset _ _)
  have cl := cliqueAdd G cy hx
  have sc : C.card = b := by
    unfold C
    rw [card_insert_of_notMem (fun h => ny (mem_of_mem_erase h)),
      card_erase_add_one ty,ey]
  have cf : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr
    (sub.trans (insert_subset xw yw)),fun _ u _ v d => cl (sub u) (sub v) d,sc⟩
  have lt : C ∩ Q ⊆ (Y ∩ Q).erase t := by
    intro z hz
    simp only [C,mem_inter,mem_insert,mem_erase] at *
    grind
  exact (not_lt.mpr (mn C cf)) ((card_le_card lt).trans_lt
    (card_erase_lt_of_mem (mem_inter.mpr ⟨ty,tq⟩)))

omit [Fintype V] in
theorem nonedgeHall (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (mx : MaximalSize G W Q) (yw : Y ⊆ W) (cy : G.IsClique (Y : Set V))
    (dis : Disjoint Y Q) :
    ∃ e : ↥Y → V, Function.Injective e ∧ ∀ u, e u ∈ Q ∧ ¬ G.Adj (e u) u.val := by
  classical
  let N (u : ↥Y) := Q.filter fun x => ¬ G.Adj x u.val
  suffices t : ∃ e : ↥Y → V, Function.Injective e ∧ ∀ u, e u ∈ N u by
    simpa [N] using t
  apply (all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro s
  let A := s.image Subtype.val
  let B := Q \ s.biUnion N
  have ay : A ⊆ Y := by
    intro u h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.property
  have bq : B ⊆ Q := sdiff_subset
  have xy (x) (hx : x ∈ B) (y) (hy : y ∈ A) : G.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    by_contra bad
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨bq hx,bad⟩⟩)
  have cl : G.IsClique (↑(A ∪ B) : Set V) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with k | k
    · exact cy (ay h) (ay k) ne
    · exact (xy y k x h).symm
    · exact xy x h y k
    · exact cq (bq h) (bq k) ne
  have z := mx _ (union_subset (ay.trans yw) (bq.trans qw)) cl
  rw [card_union_of_disjoint (dis.mono ay bq),
    show A.card = s.card from card_image_of_injective s Subtype.val_injective] at z
  have bound : Q.card ≤ B.card + (s.biUnion N).card :=
    (card_le_card (show Q ⊆ B ∪ s.biUnion N by
      intro v hv
      simp only [B,mem_union,mem_sdiff]
      tauto)).trans (card_union_le _ _)
  omega

structure Frame (G : SimpleGraph V) (W X Y : Finset V) (f g : V → ℕ)
    (P B : Finset ℕ) : Prop where
  xw : X ⊆ W
  yw : Y ⊆ W
  cx : G.IsClique (X : Set V)
  cy : G.IsClique (Y : Set V)
  dis : Disjoint X Y
  rank : rk G W = P.card + B.card
  bp : B ⊆ P
  hf : Paint G (W \ X) f P
  hg : Paint G (W \ Y) g P
  tx : X.image g = B
  ty : Y.image f = B
  cross : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → g x ≠ f y

theorem exterior (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    (yw : Y ⊆ W) (cy : G.IsClique (Y : Set V)) (sz : Y.card = b) :
    rk G (W \ Y) + 1 = a := by
  have r := (clRank G cy).trans sz
  have u := lowOutside G ns yw r.ge
  have v := runion G Y (W \ Y)
  rw [union_sdiff_of_subset yw] at v
  omega

/-- One matching, one relabelling, independent of the later choice of boxes. -/
theorem frameExists (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (ns : ¬ Split G W a b) (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (mx : MaximalSize G W Q) (lo : b ≤ Q.card) (hi : Q.card < a) :
    ∃ X Y f g P B, Frame G W X Y f g P B ∧ X ⊆ Q ∧ Disjoint Y Q ∧
      P.card + 1 = a ∧ B.card = b := by
  classical
  obtain ⟨Y,yw,cy,sy,dy⟩ := outsideFace bal hb ns qw cq lo hi
  obtain ⟨e,inj,h⟩ := nonedgeHall qw cq mx yw cy dy
  let X := univ.image e
  have xq : X ⊆ Q := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (h y).1
  have xw := xq.trans qw
  have cx : G.IsClique (X : Set V) := fun _ u _ v d => cq (xq u) (xq v) d
  have sx : X.card = b := by simp [X,card_image_of_injective _ inj,sy]
  have dis := dy.symm.mono_left xq
  have yx : Y ⊆ W \ X := fun _ v => mem_sdiff.mpr ⟨yw v,disjoint_left.mp dis.symm v⟩
  have xy : X ⊆ W \ Y := fun _ v => mem_sdiff.mpr ⟨xw v,disjoint_left.mp dis v⟩
  obtain ⟨f,hf,pf⟩ := (color_minimum G (W \ X)).1
  obtain ⟨g,hg,pg⟩ := (color_minimum G (W \ Y)).1
  let P := (W \ X).image f
  let D := (W \ Y).image g
  let B := Y.image f
  have cp : P.card + 1 = a := by rw [show P.card = rk G (W \ X) from pf]; exact exterior bal ns xw cx sx
  have cd : D.card + 1 = a := by rw [show D.card = rk G (W \ Y) from pg]; exact exterior bal ns yw cy sy
  have fi : Set.InjOn f (Y : Set V) := by
    intro x u y v eq
    by_contra d
    exact hf _ (yx u) _ (yx v) (cy u v d) eq
  have cb : B.card = b := (card_image_iff.mpr fi).trans sy
  have bp : B ⊆ P := image_mono f yx
  let E : ↥D ≃ ↥P := equivOfCardEq (by omega)
  have ex (u : ↥Y) : e u ∈ X := mem_image_of_mem _ (mem_univ u)
  let F (u : ↥Y) : ↥P := ⟨f u.val, bp (mem_image_of_mem _ u.property)⟩
  let J (u : ↥Y) : ↥P := E ⟨g (e u),mem_image_of_mem _ (xy (ex u))⟩
  have ji : Function.Injective J := by
    intro u v eq
    have ge : g (e u) = g (e v) := congrArg Subtype.val (E.injective eq)
    by_contra ne
    exact hg _ (xy (ex u)) _ (xy (ex v)) (cx (ex u) (ex v) (inj.ne ne)) ge
  have ii : Function.Injective F := fun u v eq =>
    Subtype.ext (fi u.property v.property (congrArg Subtype.val eq))
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair J F ji ii
  let k (x : V) := if h' : g x ∈ D then (σ (E ⟨g x,h'⟩)).val else 0
  have kk (x) (hx : x ∈ W \ Y) :
      k x = (σ (E ⟨g x,mem_image_of_mem _ hx⟩)).val := dif_pos _
  have matchk (u : ↥Y) : k (e u) = f u.val :=
    (kk _ (xy (ex u))).trans (congrArg Subtype.val (hs u))
  refine ⟨X,Y,f,k,P,B,?_,xq,dy,cp,cb⟩
  refine ⟨xw,yw,cx,cy,dis,by omega,bp,⟨fun _ u => mem_image_of_mem _ u,hf⟩,
    ⟨?_,?_⟩,?_,rfl,?_⟩
  · intro x hx
    rw [kk _ hx]
    exact Subtype.property _
  · intro x hx y hy adj eq
    rw [kk _ hx,kk _ hy] at eq
    exact hg _ hx _ hy adj (congrArg Subtype.val (E.injective (σ.injective (Subtype.ext eq))))
  · ext i
    constructor
    · intro hi'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u.val,u.property,(matchk u).symm⟩
    · intro hi'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi'
      exact mem_image.mpr ⟨_,ex ⟨y,hy⟩,matchk ⟨y,hy⟩⟩
  · intro x hx y hy adj eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    have uy := fi u.property hy ((matchk u).symm.trans eq)
    exact (h u).2 (uy.symm ▸ adj)

end E628.P83

/-! P83. Simultaneous ranks, with the same critical set in all the boxes. -/
namespace E628.P83
open Finset Block Partners Matched OMA.R_Erdos628_erdos_628_R2
  OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W X Y H L : Finset V} {f g : V → ℕ} {P B K J : Finset ℕ} {a b i : ℕ}

def D (W X Y : Finset V) (f g : V → ℕ) (K J : Finset ℕ) :=
  box W X Y f g (K \ J) \ (X ∪ Y)
def Z (W X Y : Finset V) (f g : V → ℕ) (K J : Finset ℕ) :=
  box W X Y f g (K \ J) \ (box W X Y f g K ∩ (X ∪ Y))
def strip (W X : Finset V) (f : V → ℕ) (J : Finset ℕ) :=
  (W \ X).filter fun x => f x ∈ J

omit [Fintype V] in
theorem zmem {v : V} :
    v ∈ Z W X Y f g K J ↔ v ∈ W ∧ (v ∉ X → f v ∉ K \ J) ∧
    (v ∉ Y → g v ∉ K \ J) ∧ (v ∉ X ∧ v ∉ Y ∨
    v ∉ X ∧ f v ∈ K ∨ v ∉ Y ∧ g v ∈ K) := by
  simp only [Z,box,mem_sdiff,mem_inter,mem_union,mem_filter]
  tauto

omit [Fintype V] in
theorem dmem {v : V} :
    v ∈ D W X Y f g K J ↔ v ∈ W ∧ v ∉ X ∧ v ∉ Y ∧
      f v ∉ K \ J ∧ g v ∉ K \ J := by
  simp only [D,box,mem_sdiff,mem_union,mem_filter]
  tauto

omit [Fintype V] in
theorem layer :
    Z W X Y f g K J \ D W X Y f g K ∅ ⊆ strip W X f J ∪ strip W Y g J := by
  intro v hv
  simp only [mem_sdiff,zmem,dmem,strip,mem_union,mem_filter] at *
  grind

omit [DecidableEq V] in
theorem cost {A : Finset V} (hf : Paint G A f P) : rk G A ≤ P.card := by
  apply le_trans (show rk G A ≤ (A.image f).card from (color_minimum G A).2 ⟨f,hf.2,rfl⟩)
  apply card_le_card
  intro c hc
  obtain ⟨x,u,rfl⟩ := mem_image.mp hc
  exact hf.1 x u

theorem stripCost (hf : Paint G (W \ X) f P) (J : Finset ℕ) :
    rk G (strip W X f J) ≤ J.card :=
  cost (f := f) ⟨fun _ u => (mem_filter.mp u).2,
    fun x u y v => hf.2 x (mem_filter.mp u).1 y (mem_filter.mp v).1⟩

theorem cover {A C E : Finset V} (sub : A ⊆ C ∪ E) :
    rk G A ≤ rk G C + rk G E := (rmono G sub).trans (runion G _ _)

theorem criticalExists {A : Finset V} (hi : a ≤ rk G A) : ∃ H ⊆ A, Critical G H a := by
  obtain ⟨H,s,r,c⟩ := rankCore (rankSmall G _ (color_minimum G)) (runion G) hi
  exact ⟨H,s,r,c⟩

namespace Frame
variable (t : Frame G W X Y f g P B)
include t
theorem boxCosts (kb : K ⊆ B) :
    let M := box W X Y f g K
    rk G M = (P \ K).card + (B \ K).card ∧
    rk G (M \ (X ∪ Y)) = (P \ K).card ∧
    rk G (M \ X) = (P \ K).card ∧ rk G (M \ Y) = (P \ K).card :=
  boxRanks t.rank t.dis t.bp t.hf t.hg
    (fun _ h => t.tx ▸ mem_image_of_mem _ h)
    (fun _ h => t.ty ▸ mem_image_of_mem _ h) t.cross kb

theorem oldCost (_kb : K ⊆ B) :
    rk G (box W X Y f g K ∩ (X ∪ Y)) ≤ (B \ K).card := by
  let c := fun x => if x ∈ X then g x else f x
  apply cost (f := c)
  have m (x) (hx : x ∈ box W X Y f g K ∩ (X ∪ Y)) :
      x ∈ X ∧ x ∈ W \ Y ∧ g x ∈ B \ K ∨ x ∈ Y ∧ x ∈ W \ X ∧ f x ∈ B \ K := by
    obtain ⟨u,v⟩ := mem_inter.mp hx
    obtain ⟨w,r,s⟩ := mem_filter.mp u
    rcases mem_union.mp v with h|h
    · have z := disjoint_left.mp t.dis h
      exact .inl ⟨h,mem_sdiff.mpr ⟨w,z⟩,mem_sdiff.mpr ⟨t.tx ▸ mem_image_of_mem _ h,s z⟩⟩
    · have z := disjoint_left.mp t.dis.symm h
      exact .inr ⟨h,mem_sdiff.mpr ⟨w,z⟩,mem_sdiff.mpr ⟨t.ty ▸ mem_image_of_mem _ h,r z⟩⟩
  constructor
  · intro x u
    rcases m x u with ⟨h,_,z⟩ | ⟨_,n,z⟩
    · simpa [c,h] using z
    · simpa [c,(mem_sdiff.mp n).2] using z
  · intro x u y v adj
    unfold c
    rcases m x u with ⟨h,l,_⟩ | ⟨h,l,_⟩ <;>
      rcases m y v with ⟨k,n,_⟩ | ⟨k,n,_⟩
    · rw [if_pos h,if_pos k]; exact t.hg.2 _ l _ n adj
    · rw [if_pos h,if_neg (mem_sdiff.mp n).2]; exact t.cross _ h _ k adj
    · rw [if_neg (mem_sdiff.mp l).2,if_pos k]; exact (t.cross _ k _ h adj.symm).symm
    · rw [if_neg (mem_sdiff.mp l).2,if_neg (mem_sdiff.mp n).2]; exact t.hf.2 _ l _ n adj

theorem ranks (kb : K ⊆ B) (jk : J ⊆ K) :
    rk G (D W X Y f g K J) = (P \ K).card + J.card ∧
    rk G (Z W X Y f g K J) = (P \ K).card + 2 * J.card := by
  have sb := (sdiff_subset (s := K) (t := J)).trans kb
  obtain ⟨r,d,_⟩ := t.boxCosts sb
  have s := card_sdiff_add_card_eq_card jk
  have u := card_sdiff_add_card_eq_card kb
  have v := card_sdiff_add_card_eq_card (kb.trans t.bp)
  have x := card_sdiff_add_card_eq_card sb
  have y := card_sdiff_add_card_eq_card (sb.trans t.bp)
  have l : rk G (box W X Y f g (K \ J)) ≤ rk G (Z W X Y f g K J) + (B \ K).card :=
    (cover (show box W X Y f g (K \ J) ⊆ Z W X Y f g K J ∪
      (box W X Y f g K ∩ (X ∪ Y)) by
      intro z hz; simp only [Z,mem_union,mem_sdiff]; tauto)).trans
      (Nat.add_le_add_left (t.oldCost kb) _)
  have e := (t.boxCosts kb).2.1
  have q : rk G (Z W X Y f g K J) ≤ rk G (box W X Y f g K \ (X ∪ Y)) + (J.card+J.card) := by
    have w : Z W X Y f g K J ⊆ D W X Y f g K ∅ ∪ (strip W X f J ∪ strip W Y g J) := by
      intro z hz
      by_cases n : z ∈ D W X Y f g K ∅
      · exact mem_union_left _ n
      exact mem_union_right _ (layer (mem_sdiff.mpr ⟨hz,n⟩))
    have bnd := (cover (G := G) w).trans (Nat.add_le_add_left
      ((runion G _ _).trans (Nat.add_le_add (stripCost t.hf J) (stripCost t.hg J))) _)
    simpa [D] using bnd
  unfold D
  omega
end Frame
namespace Frame
variable (t : Frame G W X Y f g P B)
include t

theorem core (kb : K ⊆ B) (sz : (P \ K).card + 1 = b)
    (bal : a+b = rk G W + 1) :
    rk G (D W X Y f g K ∅) + 1 = b ∧
    rk G (W \ D W X Y f g K ∅) = a ∧
    ∃ H ⊆ W \ D W X Y f g K ∅, Critical G H a := by
  let T := D W X Y f g K ∅
  have r : rk G T = (P \ K).card := by simpa [T] using (t.ranks kb (empty_subset _)).1
  have tw : T ⊆ W := fun _ h => (dmem.mp h).1
  have r₁ := runion G T (W \ T)
  rw [union_sdiff_of_subset tw] at r₁
  have s : W \ T ⊆ (box W X Y f g K ∩ (X ∪ Y)) ∪ (strip W X f K ∪ strip W Y g K) := by
    intro x hx
    simp only [T,mem_sdiff,dmem,mem_union,mem_inter,box,strip,mem_filter] at *
    grind
  have u := (cover (G := G) s).trans (Nat.add_le_add (t.oldCost kb)
    ((runion G _ _).trans (Nat.add_le_add (stripCost t.hf K) (stripCost t.hg K))))
  have z := card_sdiff_add_card_eq_card kb
  have w := card_sdiff_add_card_eq_card (kb.trans t.bp)
  have q := t.rank
  have eq : rk G (W \ T) = a := by omega
  exact ⟨r ▸ sz,eq,criticalExists eq.ge⟩

/-- Uniform statement, even for noncritical maximum-rank subsets L. -/
theorem commonCore (_kb : K ⊆ B) (_jk : J ⊆ K) (sz : (P \ K).card + 1 = b)
    (ns : ¬ Split G W a b) (hw : H ⊆ W \ D W X Y f g K ∅) (ch : a ≤ rk G H)
    (lz : L ⊆ Z W X Y f g K J) (rl : rk G L = (P \ K).card + 2 * J.card) :
    rk G (W \ H) + 1 = b ∧ rk G (L ∩ H) = 2 * J.card ∧ rk G (L \ H) + 1 = b := by
  have hi : rk G (W \ H) < b := Nat.lt_of_not_ge fun m => ns ⟨H,hw.trans sdiff_subset,ch,m⟩
  have sub : L ∩ H ⊆ strip W X f J ∪ strip W Y g J := by
    intro v hv
    obtain ⟨l,h⟩ := mem_inter.mp hv
    exact layer (mem_sdiff.mpr ⟨lz l,(mem_sdiff.mp (hw h)).2⟩)
  have u := (cover (G := G) sub).trans (Nat.add_le_add (stripCost t.hf J) (stripCost t.hg J))
  have v := cover (G := G) (show L ⊆ (L ∩ H) ∪ (L \ H) by
    intro x hx; simp only [mem_inter,mem_union,mem_sdiff]; tauto)
  have y := rmono G (show L \ H ⊆ W \ H by
    intro x hx
    exact mem_sdiff.mpr ⟨(zmem.mp (lz (mem_sdiff.mp hx).1)).1,(mem_sdiff.mp hx).2⟩)
  omega

omit [Fintype V] in
theorem swap : Frame G W Y X g f P B :=
  ⟨t.yw,t.xw,t.cy,t.cx,t.dis.symm,t.rank,t.bp,t.hg,t.hf,t.ty,t.tx,
    fun x u y v e => (t.cross y v x u e.symm).symm⟩

theorem term {x : V} (kb : K ⊆ B) (ik : i ∈ K) (xx : x ∈ X) (xi : g x = i)
    (lz : L ⊆ Z W X Y f g K {i}) (rl : rk G L = (P \ K).card + 2) : x ∈ L := by
  have sub : L ⊆ box W X Y f g (K \ {i}) \ X ∪ {x} := by
    intro v hv
    have m := lz hv
    by_cases vx : v ∈ X
    · have vy := disjoint_left.mp t.dis vx
      have vi := zmem.mp m
      have vi' : g v = i := by
        simp only [mem_sdiff,mem_singleton] at vi
        grind
      by_cases e : v = x
      · exact mem_union_right _ (mem_singleton.mpr e)
      exact (t.hg.2 _ (mem_sdiff.mpr ⟨t.xw vx,vy⟩) _
        (mem_sdiff.mpr ⟨t.xw xx,disjoint_left.mp t.dis xx⟩)
        (t.cx vx xx e) (vi'.trans xi.symm)).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,vx⟩)
  by_contra n
  have lsub : L ⊆ box W X Y f g (K \ {i}) \ X := by
    intro y hy
    exact (mem_union.mp (sub hy)).resolve_right (fun h => n (mem_singleton.mp h ▸ hy))
  have low := rmono G lsub
  have h := (t.boxCosts ((sdiff_subset (s := K) (t := {i})).trans kb)).2.2.1
  have r := (t.ranks kb (singleton_subset_iff.mpr ik)).1
  have r' := (t.boxCosts ((sdiff_subset (s := K) (t := {i})).trans kb)).2.1
  unfold D at r
  rw [card_singleton] at r
  omega
end Frame

omit [Fintype V] in
theorem zswap : Z W Y X g f K J = Z W X Y f g K J := by
  ext z; simp only [zmem]; tauto

theorem three (t : Frame G W X Y f g P B) (kb : K ⊆ B)
    (pa : P.card+1 = a) (bb : B.card = b) (ks : K.card + b = a)
    (ns : ¬ Split G W a b) :
    ∃ H ⊆ W \ D W X Y f g K ∅, Critical G H a ∧
    ∀ i ∈ K, ∃ L ⊆ Z W X Y f g K {i}, Critical G L (b+1) ∧
      (∀ x ∈ X, g x = i → x ∈ L) ∧ (∀ y ∈ Y, f y = i → y ∈ L) ∧
      rk G (L ∩ H) = 2 ∧ rk G (L \ H) + 1 = b := by
  have r := t.rank
  have s := card_sdiff_add_card_eq_card (kb.trans t.bp)
  have sz : (P \ K).card + 1 = b := by omega
  obtain ⟨_,_,H,hw,ch⟩ := t.core kb sz (a := a) (by omega)
  refine ⟨H,hw,ch,fun i hi => ?_⟩
  have jk := singleton_subset_iff.mpr hi
  have z := (t.ranks kb jk).2
  rw [card_singleton] at z
  obtain ⟨L,lz,c⟩ := criticalExists (show b+1 ≤ rk G (Z W X Y f g K {i}) by omega)
  have cl := c.1
  have eq : rk G L = (P \ K).card + 2 := by omega
  obtain ⟨_,l,r'⟩ := t.commonCore kb jk sz ns hw ch.1.ge lz (by rw [card_singleton]; omega)
  exact ⟨L,lz,c,fun _ u v => t.term kb hi u v lz eq,
    fun _ u v => t.swap.term kb hi u v (by rw [zswap]; exact lz) eq,by simpa using l,r'⟩

end E628.P83


/-! P83. A minimum trace need only be inclusion minimal.
The small part may contain an entire block removed from the large part. -/
namespace E628.P83
open Finset Block Partners Matched Mine628 OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U C O A K H S : Finset V} {a b : ℕ} {w : V} {f g : V → ℕ} {P : Finset ℕ}

def Minimal (G : SimpleGraph V) (U C O : Finset V) (b : ℕ) :=
  O ⊆ U ∧ b ≤ rk G O ∧ ∀ Q ⊆ U, b ≤ rk G Q → Q ∩ C ⊆ O ∩ C → O ∩ C ⊆ Q ∩ C

def work (W U C O : Finset V) := (W \ U) ∪ (C \ O)
def rest (U C O : Finset V) (w : V) := (U \ (C \ O)).erase w

omit [Fintype V] in
theorem ceiling (m : Minimal G U C O b) (wo : w ∈ O ∩ C) :
    rk G (rest U C O w) < b := by
  by_contra! h
  have s : rest U C O w ⊆ U := (erase_subset _ _).trans sdiff_subset
  have t : rest U C O w ∩ C ⊆ O ∩ C := by
    intro u hu; simp only [rest,mem_inter,mem_sdiff,mem_erase] at *; tauto
  exact notMem_erase _ _ (mem_inter.mp (m.2.2 _ s h t wo)).1

omit [Fintype V] in
theorem pieces (uw : U ⊆ W) (cu : C ⊆ U) (m : Minimal G U C O b) (wo : w ∈ O ∩ C) :
    W \ insert w (rest U C O w) = work W U C O ∧
    work W U C O ⊆ W \ O ∧ w ∉ work W U C O := by
  have h := m.1
  obtain ⟨o,c⟩ := mem_inter.mp wo
  constructor
  · ext v
    simp only [mem_sdiff,mem_insert,rest,mem_erase,work,mem_union]; grind
  constructor
  · intro v hv
    simp only [work,mem_sdiff,mem_union] at *; grind
  · simp [work,o,h o]

/-- Arbitrary batches. In particular no free assumption about the cost of an edge. -/
theorem prepare (bal : a+b = rk G W + 1) (hw : H ⊆ W)
    (rs : rk G (H \ S) + 1 = a) (small : rk G ((W \ H) ∪ S) ≤ b) :
    rk G ((W \ H) ∪ S) = b ∧ W \ ((W \ H) ∪ S) = H \ S := by
  have q := cover (G := G) (show W ⊆ (H \ S) ∪ ((W \ H) ∪ S) by
    intro v hv; simp only [mem_union,mem_sdiff]; tauto)
  exact ⟨by omega,by ext z; simp only [mem_sdiff,mem_union]; grind⟩

theorem stableBatch (bal : a+b = rk G W + 1) (ns : ¬ Split G W a b)
    (hw : H ⊆ W) (cr : Critical G H a) (sh : S ⊆ H) (ne : S.Nonempty)
    (st : Stable G S) :
    rk G (H \ S) + 1 = a ∧ rk G ((W \ H) ∪ S) = b ∧ W \ ((W \ H) ∪ S) = H \ S := by
  have l := runion G (H \ S) S
  rw [sdiff_union_of_subset sh,cr.1] at l
  have sw := stableLow G st
  obtain ⟨z,hz⟩ := ne
  have lt := cr.2 z (sh hz)
  have v := rmono G (show H \ S ⊆ H.erase z by
    intro x hx; simp only [mem_erase,mem_sdiff] at *; grind)
  have hi : rk G (W \ H) < b := Nat.lt_of_not_ge fun m => ns ⟨H,hw,cr.1.ge,m⟩
  have k := runion G (W \ H) S
  exact ⟨by omega,prepare bal hw (S := S) (by omega) (by omega)⟩

end E628.P83

/-! P83. From nonseparability to actual paths, and a shortest odd path
to minimum traces on both sides. Uses the bypass argument of FreezePath. -/
namespace E628.P83
open Finset Block Partners Matched Mine628 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U A C R : Finset V} {v u x y : V} {f : V → ℕ} {i j : ℕ} {P : Finset ℕ}

omit [Fintype V] [DecidableEq V] in
theorem parityTwo (pg : Proper G A f) (s : (A.image f).card ≤ 2)
    (p : G.Walk u v) (sub : ∀ w ∈ p.support, w ∈ A) :
    (f u = f v ↔ p.length % 2 = 0) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have ha := sub a (by simp)
    have hb := sub b (by rw [support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
    have hc := sub c (by rw [support_cons]; exact List.mem_cons_of_mem _ p.end_mem_support)
    have t := ih (fun w j => sub w (List.mem_cons_of_mem _ j))
    have ne := pg _ ha _ hb e
    have diff : f a = f c ↔ f b ≠ f c := by
      constructor
      · exact fun h k => ne (h.trans k.symm)
      intro no
      by_contra n
      have z : ({f a,f b,f c} : Finset ℕ) ⊆ A.image f :=
        insert_subset (mem_image_of_mem _ ha) (insert_subset (mem_image_of_mem _ hb)
          (singleton_subset_iff.mpr (mem_image_of_mem _ hc)))
      have w := (card_le_card z).trans s
      simp [ne,n,no] at w
    rw [diff,ne_eq,t,length_cons]
    omega

omit [Fintype V] in
theorem linkedPath (pg : Proper G A f) (ne : i ≠ j)
    (lock : ¬ Break G (· ∈ A) v f i j) :
    ∃ x y, G.Adj v x ∧ G.Adj v y ∧ f x = i ∧ f y = j ∧
      ∃ p : G.Walk x y, p.IsPath ∧ Odd p.length ∧
        ∀ z ∈ p.support, z ∈ A ∧ (f z = i ∨ f z = j) := by
  let D := A.filter fun z => f z = i ∨ f z = j
  let L (w : V) := ∃ x, G.Adj v x ∧ f x = i ∧ ∃ p : G.Walk x w, ∀ z ∈ p.support, z ∈ D
  have step (a b : V) (e : G.Adj a b) (h : b ∈ D) (l : L a) : L b := by
    obtain ⟨x,z,r,p,s⟩ := l
    refine ⟨x,z,r,p.concat e,?_⟩
    intro w hw
    rw [support_concat,List.mem_append,List.mem_singleton] at hw
    rcases hw with hw|rfl
    · exact s _ hw
    exact h
  by_contra no
  apply lock
  refine ⟨L,fun a b ha hb e r s =>
    ⟨step a b e (mem_filter.mpr ⟨hb,s⟩),step b a e.symm (mem_filter.mpr ⟨ha,r⟩)⟩,?_,?_⟩
  · intro a ha e q
    exact ⟨a,e,q,.nil,by simpa using (show a ∈ D from mem_filter.mpr ⟨ha,.inl q⟩)⟩
  · rintro b _ eb r ⟨a,ea,q,p,s⟩
    have z : D.image f ⊆ {i,j} := by
      intro d hd
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
      simpa using (mem_filter.mp hc).2
    have lim : (D.image f).card ≤ 2 := (card_le_card z).trans (by simp [ne])
    have pr : Proper G D f := fun _ h _ k => pg _ (mem_filter.mp h).1 _ (mem_filter.mp k).1
    have t : ∀ y ∈ p.bypass.support, y ∈ D :=
      fun _ h => s _ (p.support_bypass_subset_support h)
    have n : p.bypass.length % 2 ≠ 0 :=
      fun h => ne (q.symm.trans (((parityTwo pr lim p.bypass t).mpr h).trans r))
    exact no ⟨a,b,ea,eb,q,r,p.bypass,p.bypass_isPath,⟨p.bypass.length/2,by omega⟩,
      fun y h => mem_filter.mp (t y h)⟩

theorem noCut (hf : Paint G A f P) (ip : i ∈ P) (jp : j ∈ P)
    (r : P.card < rk G (insert v A)) : ¬ Break G (· ∈ A) v f i j := by
  intro cut
  obtain ⟨g,h,m,l⟩ := flip G (· ∈ A) (f := f) (fun x y a b => hf.2 _ a _ b) cut
  have val (x) (hx : x ∈ A) : g x ∈ P := by
    rcases l x with q|⟨_,q|q⟩
    · rw [q]; exact hf.1 _ hx
    · rw [q]; exact ip
    · rw [q]; exact jp
  apply r.not_ge
  apply cost (f := fun x => if x = v then i else g x)
  constructor
  · intro x hx; dsimp only; split
    · exact ip
    · exact val x ((mem_insert.mp hx).resolve_left (by assumption))
  · intro x hx y hy e
    dsimp only
    split_ifs with a b c
    · exact (e.ne (a.trans b.symm)).elim
    · subst x; exact (m y ((mem_insert.mp hy).resolve_left b) e).symm
    · subst y; exact m x ((mem_insert.mp hx).resolve_left a) e.symm
    · exact h x y ((mem_insert.mp hx).resolve_left a) ((mem_insert.mp hy).resolve_left c) e

def Route (G : SimpleGraph V) (R : Finset V) (v : V) {x y : V} (p : G.Walk x y) :=
  G.Adj v x ∧ G.Adj v y ∧ p.IsPath ∧ Odd p.length ∧ ∀ z ∈ p.support, z ∈ R

def Side (G : SimpleGraph V) (R C : Finset V) :=
  C ⊆ R ∧ Stable G C ∧ Stable G (R \ C)

omit [Fintype V] in
theorem switchSide (h : Side G R C) (a : x ∈ R) (b : y ∈ R) (e : G.Adj x y) :
    x ∈ C ↔ y ∉ C := by
  refine ⟨fun c d => h.2.1 _ c _ d e,fun d => ?_⟩
  by_contra c
  exact h.2.2 _ (mem_sdiff.mpr ⟨a,c⟩) _ (mem_sdiff.mpr ⟨b,d⟩) e

theorem routeOfHigh (s : Side G R C) (sub : U ⊆ insert v R) (high : 3 ≤ rk G U) :
    ∃ x y, ∃ p : G.Walk x y, Route G R v p ∧ ∀ z ∈ p.support, z ∈ U := by
  let A := U.erase v
  have ar : A ⊆ R := fun _ h => (mem_insert.mp (sub (mem_of_mem_erase h))).resolve_left
    (mem_erase.mp h).1
  let f := fun z => if z ∈ C then 0 else 1
  have good : Paint G A f {0,1} := by
    constructor
    · intro z _; simp [f]; tauto
    · intro x hx y hy e
      have t := switchSide s (ar hx) (ar hy) e
      unfold f; split_ifs <;> simp_all only [ne_eq, not_true_eq_false,
        not_false_eq_true, Nat.zero_ne_one,Nat.one_ne_zero]; tauto
  have hi : ({0,1} : Finset ℕ).card < rk G (insert v A) := by
    have u : U ⊆ insert v A := by intro z hz; simp [A,hz]; tauto
    exact lt_of_lt_of_le (by simp; omega : ({0,1} : Finset ℕ).card < rk G U) (rmono G u)
  have k := noCut good (i := 0) (j := 1) (by simp) (by simp) hi
  obtain ⟨x,y,a,b,_,_,p,r,o,u⟩ := linkedPath good.2 (by decide : (0:ℕ) ≠ 1) k
  exact ⟨x,y,p,⟨a,b,r,o,fun _ j => ar (u _ j).1⟩,fun _ j => mem_of_mem_erase (u _ j).1⟩

theorem routeHigh {p : G.Walk x y} (q : Route G R v p) :
    3 ≤ rk G (insert v p.support.toFinset) := by
  let M := insert v p.support.toFinset
  by_contra! low
  obtain ⟨g,hg,sz⟩ := (color_minimum G M).1
  have bound : (M.image g).card ≤ 2 := by
    rw [sz]; exact Nat.le_of_lt_succ low
  have sub : ∀ z ∈ p.support, z ∈ M :=
    fun _ h => mem_insert_of_mem (List.mem_toFinset.mpr h)
  have b := parityTwo (G := G) (A := M) hg bound (Walk.cons q.1 (p.concat q.2.1.symm)) (by
    intro z hz
    simp only [support_cons,support_concat,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|j|rfl
    · exact mem_insert_self _ _
    · exact sub z j
    · exact mem_insert_self _ _)
  have t := b.mp rfl
  rw [length_cons,length_concat] at t
  obtain ⟨k,e⟩ := q.2.2.2.1
  omega

omit [Fintype V] in
theorem countSide (s : Side G R C) (p : G.Walk x y) (nd : p.support.Nodup)
    (sub : ∀ z ∈ p.support, z ∈ R) :
    2 * (p.support.toFinset ∩ C).card + (if x ∈ C then 0 else 1) +
      (if y ∈ C then 0 else 1) = p.length + 2 := by
  induction p with
  | @nil x =>
    by_cases h : x ∈ C
    · have s : ({x} : Finset V) ∩ C = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr h)
      simp [h,s]
    · have s : ({x} : Finset V) ∩ C = ∅ := by ext v; simp; grind
      simp [h,s]
  | @cons x y z e p ih =>
    rw [support_cons,List.nodup_cons] at nd
    have t := ih nd.2 (fun w k => sub w (List.mem_cons_of_mem _ k))
    have l := switchSide s (sub x (by simp))
      (sub y (by rw [support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)) e
    rw [support_cons,List.toFinset_cons,length_cons]
    by_cases h : x ∈ C
    · have n : x ∉ p.support.toFinset ∩ C :=
        fun u => nd.1 (List.mem_toFinset.mp (mem_inter.mp u).1)
      rw [insert_inter_of_mem h,card_insert_of_notMem n,if_pos h]
      rw [if_neg (l.mp h)] at t
      omega
    · rw [insert_inter_of_notMem h,if_neg h]
      rw [if_pos (not_not.mp (mt l.mpr h))] at t
      omega

omit [Fintype V] in
theorem half (s : Side G R C) {p : G.Walk x y} (q : Route G R v p) :
    2 * (p.support.toFinset ∩ C).card = p.length + 1 := by
  have l := countSide s p q.2.2.1.support_nodup q.2.2.2.2
  obtain ⟨k,t⟩ := q.2.2.2.1
  split_ifs at l <;> omega

def Shortest (G : SimpleGraph V) (R : Finset V) (v : V) {x y : V} (p : G.Walk x y) :=
  Route G R v p ∧ ∀ a b, ∀ q : G.Walk a b, Route G R v q → p.length ≤ q.length

theorem shortestExists (s : Side G R C) (high : 3 ≤ rk G (insert v R)) :
    ∃ x y, ∃ p : G.Walk x y, Shortest G R v p := by
  classical
  let prop := fun n => ∃ x y, ∃ p : G.Walk x y, Route G R v p ∧ p.length = n
  obtain ⟨x,y,p,h,_⟩ := routeOfHigh s (Subset.refl _) high
  have ex : ∃ n, prop n := ⟨_,x,y,p,h,rfl⟩
  obtain ⟨a,b,q,r,u⟩ := Nat.find_spec ex
  exact ⟨a,b,q,r,fun i j t e => u ▸ Nat.find_min' ex ⟨i,j,t,e,rfl⟩⟩

theorem minSides (s : Side G R C) (vr : v ∉ R) {p : G.Walk x y}
    (q : Shortest G R v p) :
    Minimal G (insert v R) C (insert v p.support.toFinset) 3 ∧
    ∀ A ⊆ insert v R, 3 ≤ rk G A →
      (insert v p.support.toFinset ∩ C).card ≤ (A ∩ C).card := by
  have r : v ∉ C := fun h => vr (s.1 h)
  have l (A) (a : A ⊆ insert v R) (hi : 3 ≤ rk G A) :
      (insert v p.support.toFinset ∩ C).card ≤ (A ∩ C).card := by
    obtain ⟨u,w,t,h,j⟩ := routeOfHigh s a hi
    have sub : t.support.toFinset ⊆ A := fun _ k => j _ (List.mem_toFinset.mp k)
    have m := card_le_card (inter_subset_inter sub (Subset.refl C))
    have u₁ := half s q.1
    have u₂ := half s h
    have u₃ := q.2 _ _ _ h
    rw [insert_inter_of_notMem r]
    omega
  have e : p.support.toFinset ⊆ R := fun _ j => q.1.2.2.2.2 _ (List.mem_toFinset.mp j)
  exact ⟨⟨insert_subset_insert v e,routeHigh q.1,fun A a hi sub =>
    (eq_of_subset_of_card_le sub (l A a hi)).ge⟩,l⟩

end E628.P83


/-! P83. A common remainder and a packing in the actual neighbourhood.
Each member may need several vertices to restore b colours. -/
namespace E628.P83
open Finset Block Partners Matched OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U C O N L : Finset V} {w : V} {a b : ℕ} {P : Finset ℕ} {f : V → ℕ}

def Packing (G : SimpleGraph V) (N L : Finset V) (b n : ℕ) :=
  ∃ I : Finset ℕ, I.card = n ∧ ∃ F : ℕ → Finset V,
    (∀ i ∈ I, F i ⊆ N ∧ Stable G (F i) ∧ b ≤ rk G (L ∪ F i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j))

/-- The colour classes are simultaneously feasible blocks for the SAME L.
This does not require a consistent global choice of a bipartition of L. -/
theorem pack (bal : a+b = rk G W + 1) (uw : U ⊆ W) (cu : C ⊆ U)
    (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hf : Paint G (work W U C O) f P) (size : P.card+1 = a) :
    Packing G (nb G (W \ U) w) (rest U C O w) b (a-1) := by
  let N := nb G (W \ U) w
  let F (i : ℕ) := N.filter fun z => f z = i
  let A := work W U C O
  let L := rest U C O w
  have d := pieces uw cu m wo
  have ns : N ⊆ A := fun _ h => mem_union_left _ ((nbMem G).mp h).1
  refine ⟨P,by omega,F,?_,?_⟩
  · intro i hi
    have sub : F i ⊆ N := filter_subset _ _
    have ind : Stable G (F i) := by
      intro x h y k e
      exact hf.2 _ (ns (sub h)) _ (ns (sub k)) e
        ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
    refine ⟨sub,ind,?_⟩
    have missing (z) (h : z ∈ A \ F i) (e : G.Adj w z) : f z ≠ i := by
      intro j
      obtain ⟨p,q⟩ := mem_sdiff.mp h
      have u := (mem_union.mp p).resolve_right (fun h' =>
        st _ (mem_inter.mp wo).2 _ (mem_sdiff.mp h').1 e)
      exact q (mem_filter.mpr ⟨(nbMem G).mpr ⟨u,e⟩,j⟩)
    have val : rk G (insert w (A \ F i)) ≤ P.card := by
      apply cost (f := fun x => if x = w then i else f x)
      constructor
      · intro x h; dsimp only; split
        · exact hi
        · exact hf.1 _ (mem_sdiff.mp ((mem_insert.mp h).resolve_left (by assumption))).1
      · intro x h y k e
        dsimp only
        split_ifs with r s t
        · exact (e.ne (r.trans s.symm)).elim
        · subst x; exact (missing _ ((mem_insert.mp k).resolve_left s) e).symm
        · subst y; exact missing _ ((mem_insert.mp h).resolve_left r) e.symm
        · exact hf.2 _ (mem_sdiff.mp ((mem_insert.mp h).resolve_left r)).1 _
            (mem_sdiff.mp ((mem_insert.mp k).resolve_left t)).1 e
    have sub' : W ⊆ insert w (A \ F i) ∪ (L ∪ F i) := by
      intro z hz
      have r : W \ insert w L = A := d.1
      rw [← r]
      simp only [mem_union,mem_sdiff,mem_insert]; tauto
    have t := cover (G := G) sub'
    unfold L at t
    omega
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ h k =>
      ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)

theorem packMove (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (fail : ¬ Packing G (nb G (W \ U) w) (rest U C O w) b (a-1)) :
    a ≤ rk G (work W U C O) ∧ b ≤ rk G (W \ work W U C O) := by
  constructor
  · by_contra! low
    obtain ⟨g,hg,sz⟩ := (color_minimum G (work W U C O)).1
    have e : ((work W U C O).image g).card = rk G (work W U C O) := sz
    have bound := cover (G := G) (show W ⊆ work W U C O ∪ U by
      intro v hv; simp only [work,mem_union,mem_sdiff]; tauto)
    exact fail (pack bal uw cu st m wo (f := g) (P := (work W U C O).image g)
      ⟨fun _ u => mem_image_of_mem _ u,hg⟩ (by omega))
  · apply m.2.1.trans
    apply rmono
    intro x hx
    exact mem_sdiff.mpr ⟨uw (m.1 hx),fun h => (mem_sdiff.mp ((pieces uw cu m wo).2.1 h)).2 hx⟩

end E628.P83

/-! P83. Adapt the independent recolouring idea from E628-420.
The classes giving the packing are defined in one and the same colouring. -/
namespace E628.P83
open Finset Block Partners Matched
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U C O N L A : Finset V} {w : V} {a b i : ℕ} {P : Finset ℕ} {f : V → ℕ}

def FixedAt (G : SimpleGraph V) (A : Finset V) (f : V → ℕ) (P : Finset ℕ) (z : V) :=
  ∀ j ∈ P, j ≠ f z → ∃ y ∈ A, G.Adj z y ∧ f y = j

noncomputable def tight (G : SimpleGraph V) (A : Finset V) (f : V → ℕ)
    (P : Finset ℕ) (N : Finset V) := by
  classical
  exact N.filter (FixedAt G A f P)

omit [Fintype V] [DecidableEq V] in
theorem tightMem : w ∈ tight G A f P N ↔ w ∈ N ∧ FixedAt G A f P w := by
  classical
  exact mem_filter

omit [Fintype V] [DecidableEq V] in
theorem refit (hf : Paint G A f P) (hi : i ∈ P) :
    ∃ g, Paint G A g P ∧ ∀ z ∈ A, g z = i → f z = i ∧ FixedAt G A f P z := by
  classical
  let D := fun z => f z = i ∧ ¬ FixedAt G A f P z
  have avail (z : V) : ∃ j ∈ P, D z → j ≠ i ∧ ∀ y ∈ A, G.Adj z y → f y ≠ j := by
    by_cases d : D z
    · have u := d.2
      unfold FixedAt at u
      push Not at u
      obtain ⟨j,p,h,r⟩ := u
      exact ⟨j,p,fun _ => ⟨d.1 ▸ h,r⟩⟩
    exact ⟨i,hi,fun r => (d r).elim⟩
  choose j pj ok using avail
  let g := fun z => if D z then j z else f z
  refine ⟨g,⟨fun z h => ?_,fun x hx y hy e => ?_⟩,fun z _ eq => ?_⟩
  · unfold g; split
    · exact pj z
    · exact hf.1 _ h
  · unfold g; split_ifs with x' y' y''
    · exact (hf.2 _ hx _ hy e (x'.1.trans y'.1.symm)).elim
    · exact ((ok x x').2 y hy e).symm
    · exact (ok y y'').2 x hx e.symm
    · exact hf.2 _ hx _ hy e
  · unfold g at eq
    split at eq
    · exact ((ok z (by assumption)).1 eq).elim
    · exact ⟨eq,by by_contra n; exact (show ¬ D z by assumption) ⟨eq,n⟩⟩

end E628.P83

/-
For (a,b)=(6,3), reserve T of rank 2 using Frame.ranks. The same H works
in all regions (three). Frame.pairLock is MI07 on the two-index set.
Frame.commonLink localizes the two spare colours, and Frame.bridge says
which vertices can intercept the path in H. For v in a critical H use
stableBatch with {v}. With R = W minus H and U = R plus v, minSides
applies to any shortest odd neighbour path. simultaneous fixes a single
exterior colouring, exactDegree gives individual replacements and packMove
gives the desired move if five disjoint stable blocks cannot be placed in
the neighbourhood, each restoring an odd cycle over the same remainder.
The packing argument alone gives a sufficient condition.
-/

/- DR-03. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Finite majority gluing and the bipartite remainder in E628-432.
The majority argument is the elementary 2-Helly argument for majority-closed sets. -/
open Finset
namespace Derived03

/-- Only the constraints need to be finite. The witness type can be infinite. -/
theorem majorityGlue {ι X : Type*} (S : Finset ι) (ok : X → Prop)
    (P : ι → X → Prop) (m : X → X → X → X)
    (closed : ∀ a b c, ok a → ok b → ok c → ok (m a b c))
    (preserve : ∀ i ∈ S, ∀ a b c, ok a → ok b → ok c →
      (P i a ∧ P i b ∨ P i a ∧ P i c ∨ P i b ∧ P i c) → P i (m a b c))
    (localTest : ∀ T ⊆ S, T.card ≤ 2 → ∃ x, ok x ∧ ∀ i ∈ T, P i x) :
    ∃ x, ok x ∧ ∀ i ∈ S, P i x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 2
    · exact localTest S Subset.rfl h
    have hh : ¬ S.card ≤ 1 := by omega
    rw [card_le_one] at hh
    push Not at hh
    obtain ⟨i,hi,j,hj,ne⟩ := hh
    have solve (k) (hk : k ∈ S) : ∃ x, ok x ∧ ∀ t ∈ S.erase k, P t x :=
      ih (S.erase k) (erase_ssubset hk) (fun t ht => preserve t (mem_of_mem_erase ht))
        (fun T sub => localTest T (sub.trans (erase_subset _ _)))
    obtain ⟨a,ha,pa⟩ := solve i hi
    obtain ⟨b,hb,pb⟩ := solve j hj
    obtain ⟨c,hc,pc⟩ := localTest {i,j} (by intro t ht; simp only [mem_insert,mem_singleton] at ht; grind) (by simp [ne])
    refine ⟨m a b c,closed _ _ _ ha hb hc,fun t ht => preserve t ht _ _ _ ha hb hc ?_⟩
    by_cases ti : t = i
    · subst t
      exact .inr (.inr ⟨pb i (mem_erase.mpr ⟨ne,hi⟩),pc i (by simp)⟩)
    have at' := pa t (mem_erase.mpr ⟨ti,ht⟩)
    by_cases tj : t = j
    · subst t
      exact .inr (.inl ⟨at',pc j (by simp)⟩)
    exact .inl ⟨at',pb t (mem_erase.mpr ⟨tj,ht⟩)⟩

open E628 E628.Block E628.Matched E628.P83 OMA.R_Erdos628_erdos_628_R2
variable {V : Type} {G : SimpleGraph V} {L N F : Finset V} {t : V} {p : V → Bool}

def Proper2 (G : SimpleGraph V) (L : Finset V) (f : V → Bool) :=
  ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → f x ≠ f y

/-- Each request sees a vertex of prescribed colour under the SAME normalisation.
It suffices for the chosen neighbours to lie in one component, not for L to be connected. -/
def Anchored (G : SimpleGraph V) (L N : Finset V) (t : V) (p : V → Bool) :=
  t ∈ L ∧ ∀ x ∈ N, ∃ y ∈ L, G.Adj x y ∧
    ∀ f, Proper2 G L f → f t = false → f y = p x

private def maj (a b c : Bool) := if a = b then a else c

private theorem maj_ne {a b c d e f : Bool} (ad : a ≠ d) (be : b ≠ e) (cf : c ≠ f) :
    maj a b c ≠ maj d e f := by
  revert a b c d e f
  decide

private theorem pins {a b c d : Bool} (h : a = d ∧ b = d ∨ a = d ∧ c = d ∨ b = d ∧ c = d) :
    maj a b c = d := by
  unfold maj
  split <;> grind

theorem normalTwo [Fintype V] (ht : t ∈ L) (r : rk G L ≤ 2) :
    ∃ f, Proper2 G L f ∧ f t = false := by
  obtain ⟨g,hg,hcard⟩ := (color_minimum G L).1
  have bd : (L.image g).card ≤ 2 := hcard.trans_le r
  refine ⟨fun v => decide (g v ≠ g t),?_,by simp⟩
  intro x hx y hy e eq
  have ne := hg x hx y hy e
  by_cases xt : g x = g t
  · simp [xt] at eq
    exact ne (xt.trans eq.symm)
  have yt : g y ≠ g t := by simpa [xt] using eq
  have sub : ({g x,g y,g t} : Finset ℕ) ⊆ L.image g := by
    simpa only [insert_subset_iff,singleton_subset_iff] using
      And.intro (mem_image_of_mem g hx) (And.intro (mem_image_of_mem g hy) (mem_image_of_mem g ht))
  have z := (card_le_card sub).trans bd
  simp [ne,xt,yt] at z

theorem twoCost [Fintype V] (f : V → Bool) (hf : Proper2 G L f) : rk G L ≤ 2 := by
  have h : Paint G L (fun v => (f v).toNat) {0,1} := by
    constructor
    · intro x _
      cases f x <;> simp
    · intro x hx y hy e
      have h := hf x hx y hy e
      cases a : f x <;> cases b : f y <;> simp_all
  simpa using E628.P83.cost h

/-- Pair tests decide extension over an anchored independent set, including the diagonal. -/
theorem pairExtension [Fintype V] [DecidableEq V] (anc : Anchored G L N t p)
    (sub : F ⊆ N) (stable : Stable G F) :
    rk G (L ∪ F) ≤ 2 ↔ ∀ T ⊆ F, T.card ≤ 2 → rk G (L ∪ T) ≤ 2 := by
  constructor
  · exact fun big _ h _ => (rmono G (union_subset_union Subset.rfl h)).trans big
  intro h
  let ok (f : V → Bool) := Proper2 G L f ∧ f t = false
  let P (x : V) (f : V → Bool) := ∀ y ∈ L, G.Adj x y → f y = p x
  let m (f g k : V → Bool) (v : V) := maj (f v) (g v) (k v)
  have small (T : Finset V) (TF : T ⊆ F) (c : T.card ≤ 2) :
      ∃ f, ok f ∧ ∀ x ∈ T, P x f := by
    obtain ⟨f,hf,ft⟩ := normalTwo (mem_union_left T anc.1) (h T TF c)
    have valid : Proper2 G L f := fun _ a _ b => hf _ (mem_union_left T a) _ (mem_union_left T b)
    refine ⟨f,⟨valid,ft⟩,?_⟩
    intro x hx y hy e
    obtain ⟨z,hz,d,pin⟩ := anc.2 x (sub (TF hx))
    have zc := pin f valid ft
    have a := hf x (mem_union_right L hx) z (mem_union_left T hz) d
    have b := hf x (mem_union_right L hx) y (mem_union_left T hy) e
    rw [← zc]
    revert a b
    cases f x <;> cases f y <;> cases f z <;> decide
  have closed (f g k) (a : ok f) (b : ok g) (c : ok k) : ok (m f g k) :=
    ⟨fun _ u _ v e => maj_ne (a.1 _ u _ v e) (b.1 _ u _ v e) (c.1 _ u _ v e),
      pins (.inl ⟨a.2,b.2⟩)⟩
  obtain ⟨f,hf,pf⟩ := majorityGlue F ok P m closed (by
    intro x _ g h' k _ _ _ H y hy e
    apply pins
    rcases H with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨u _ hy e,v _ hy e⟩
    · exact .inr (.inl ⟨u _ hy e,v _ hy e⟩)
    · exact .inr (.inr ⟨u _ hy e,v _ hy e⟩)) small
  apply twoCost (fun v => if v ∈ F then !(p v) else f v)
  intro x hx y hy e
  dsimp only
  split_ifs with a b c
  · exact (stable _ a _ b e).elim
  · have d := (mem_union.mp hy).resolve_right b
    rw [pf _ a _ d e]
    simp
  · have d := (mem_union.mp hx).resolve_right a
    rw [pf _ c _ d e.symm]
    simp
  · exact hf.1 _ ((mem_union.mp hx).resolve_right a) _ ((mem_union.mp hy).resolve_right c) e

end Derived03

/- DR-03. R. Jerônimo de Lima e Silva with Codex. Short witnesses and disjoint packing. -/
namespace Derived03
open Finset E628 E628.Block E628.P83
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {L N Y Z F : Finset V} {t : V} {p : V → Bool} {n : ℕ}

/-- A bad block may keep arbitrary exceptional vertices. Only two regular vertices
are ever needed, even though the exceptional set need not be bipartite with L. -/
theorem shorten (anc : Anchored G L (N \ Y) t p) (sub : F ⊆ N) (st : Stable G F)
    (bad : 3 ≤ rk G (L ∪ F)) :
    ∃ T ⊆ F, (T \ Y).card ≤ 2 ∧ 3 ≤ rk G (L ∪ T) := by
  let D := L ∪ (F ∩ Y)
  have anc' : Anchored G D (N \ Y) t p := by
    refine ⟨mem_union_left _ anc.1,?_⟩
    intro x hx
    obtain ⟨z,hz,hxz,h⟩ := anc.2 x hx
    exact ⟨z,mem_union_left _ hz,hxz,fun f hf =>
      h f (fun _ a _ b => hf _ (mem_union_left _ a) _ (mem_union_left _ b))⟩
  have hsub : F \ Y ⊆ N \ Y := sdiff_subset_sdiff sub Subset.rfl
  have small := pairExtension anc' hsub
    (fun _ hx _ hy => st _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1)
  by_contra! contra
  have le : rk G (D ∪ (F \ Y)) ≤ 2 := by
    apply small.mpr
    intro T Tsub hT
    have a : (F ∩ Y) ∪ T ⊆ F :=
      union_subset inter_subset_left (Tsub.trans sdiff_subset)
    have b : ((F ∩ Y) ∪ T) \ Y ⊆ T := by
      intro z hz
      obtain ⟨or',ne⟩ := mem_sdiff.mp hz
      exact (mem_union.mp or').resolve_left fun m => ne (mem_inter.mp m).2
    have c := contra _ a ((card_le_card b).trans hT)
    dsimp only [D]
    rw [union_assoc]
    omega
  have e : D ∪ (F \ Y) = L ∪ F := by
    ext x
    simp only [D,mem_union,mem_inter,mem_sdiff]
    tauto
  rw [e] at le
  omega

/-- Every obstructing singleton or pair must be met. Empty T is included. -/
def Hits (G : SimpleGraph V) (N L Z : Finset V) :=
  ∀ T ⊆ N, Stable G T → T.card ≤ 2 → 3 ≤ rk G (L ∪ T) → (T ∩ Z).Nonempty

end Derived03

/- DR-03. Triple-wise anchoring. Each triple can have its own reference. -/
namespace Derived03
open Finset E628 E628.Block E628.P83
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {L N Z F : Finset V} {n : ℕ}

def LocalPins (G : SimpleGraph V) (L N : Finset V) :=
  ∀ T ⊆ N, T.card = 3 → Stable G T → ∃ t p, Anchored G L T t p

/-- A minimal odd obstruction cannot contain any anchored triple. -/
theorem tripleReduction (pins : LocalPins G L N) (sub : F ⊆ N) (st : Stable G F)
    (bad : 3 ≤ rk G (L ∪ F)) :
    ∃ T ⊆ F, T.card ≤ 2 ∧ 3 ≤ rk G (L ∪ T) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases cheap : F.card ≤ 2
    · exact ⟨F,Subset.rfl,cheap,bad⟩
    obtain ⟨B,bf,c⟩ := exists_subset_card_eq (show 3 ≤ F.card by omega)
    obtain ⟨t,p,anc⟩ := pins B (bf.trans sub) c (fun _ a _ b => st _ (bf a) _ (bf b))
    have an : Anchored G L (F \ (F \ B)) t p := by
      have e : F \ (F \ B) = B := by
        ext x
        simp only [mem_sdiff]
        exact ⟨fun h => of_not_not fun u => h.2 ⟨h.1,u⟩, fun h => ⟨bf h,fun k => k.2 h⟩⟩
      rwa [e]
    obtain ⟨U,s,small,u⟩ := shorten (F := F) an Subset.rfl st bad
    have lt : U ⊂ F := by
      refine ⟨s,fun fs => ?_⟩
      have h : B ⊆ U \ (F \ B) := fun x m => mem_sdiff.mpr
        ⟨fs (bf m),fun v => (mem_sdiff.mp v).2 m⟩
      have d := card_le_card h
      omega
    obtain ⟨T,ts,r⟩ := ih U lt (s.trans sub) (fun _ a _ b => st _ (s a) _ (s b)) u
    exact ⟨T,ts.trans s,r⟩

theorem localBound (pin : LocalPins G L (N \ Z)) (hit : Hits G N L Z)
    (pk : Packing G N L 3 n) : n ≤ Z.card := by
  obtain ⟨I,s,A,h,d⟩ := pk
  have lb (i) (hi : i ∈ I) : 1 ≤ (A i ∩ Z).card := by
    apply card_pos.mpr
    obtain ⟨a,b,c⟩ := h i hi
    by_contra h'
    have sub : A i ⊆ N \ Z := fun x hx => mem_sdiff.mpr
      ⟨a hx,fun z => h' ⟨x,mem_inter.mpr ⟨hx,z⟩⟩⟩
    obtain ⟨T,m,k,u⟩ := tripleReduction pin sub b c
    obtain ⟨x,hx⟩ := hit T (m.trans a) (fun _ z _ v => b _ (m z) _ (m v)) k u
    have ez := mem_inter.mp hx
    exact (mem_sdiff.mp (sub (m ez.1))).2 ez.2
  have e : ∑ i ∈ I, (A i ∩ Z).card ≤ Z.card := by
    let B := fun i => A i ∩ Z
    have dis : (↑I : Set ℕ).PairwiseDisjoint B :=
      fun i hi j hj ne => (d i hi j hj ne).mono inter_subset_left inter_subset_left
    have z : I.biUnion B ⊆ Z := fun x hx => by
      obtain ⟨i,_,v⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp v).2
    simpa only [card_biUnion dis,B] using card_le_card z
  simpa [s] using (sum_le_sum lb).trans e

theorem localMove {W U C O : Finset V} {w : V} {a : ℕ}
    (ru : rk G U = 3) (bal : a+3 = rk G W + 1) (uw : U ⊆ W) (cu : C ⊆ U)
    (st : Stable G C) (m : E628.P83.Minimal G U C O 3) (wo : w ∈ O ∩ C)
    (pin : LocalPins G (rest U C O w) (nb G (W \ U) w \ Z))
    (hit : Hits G (nb G (W \ U) w) (rest U C O w) Z)
    (cheap : Z.card < a-1) :
    a ≤ rk G (work W U C O) ∧ 3 ≤ rk G (W \ work W U C O) :=
  packMove ru bal uw cu st m wo fun pack => cheap.not_ge (localBound pin hit pack)

end Derived03

namespace E628.P84
open Finset Block Matched P83 Derived03 SimpleGraph SimpleGraph.Walk
variable {V : Type} {G : SimpleGraph V} {A L B I F : Finset V} {s t u v w x y : V}

/-- Reachability in the induced graph, including a walk of length zero. -/
def Inside (G : SimpleGraph V) (A : Finset V) (x y : V) :=
  ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ A

theorem here (h : x ∈ A) : Inside G A x x :=
  ⟨.nil, by simpa⟩

theorem stepIn (h : Inside G A x y) (e : G.Adj y v) (a : v ∈ A) : Inside G A x v := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.concat e, ?_⟩
  intro t ht
  rw [support_concat, List.mem_append, List.mem_singleton] at ht
  rcases ht with k|rfl
  · exact hp _ k
  exact a

theorem extendIn (h : Inside G A x y) (k : Inside G A y v) : Inside G A x v := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.append q, ?_⟩
  intro t ht
  rw [support_append, List.mem_append] at ht
  exact ht.elim (hp t) (fun j => hq _ (List.mem_of_mem_tail j))

theorem backIn (h : Inside G A x y) : Inside G A y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse, fun z a => hp z (by simpa using a)⟩
theorem boolEq (a b c : Bool) (h : c ≠ a) (k : c ≠ b) : a = b := by revert a b c; decide

theorem forced (p q : V → Bool) (hp : Proper2 G A p) (hq : Proper2 G A q)
    (h : Inside G A x y) (eq : p x = q x) : p y = q y := by
  obtain ⟨d,hd⟩ := h
  induction d with
  | nil => exact eq
  | @cons a b c e d ih =>
    rw [support_cons] at hd
    have ha := hd a (by simp)
    have hb := hd b (List.mem_cons_of_mem _ d.start_mem_support)
    refine ih ?_ (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    have f := hp _ ha _ hb e
    have g := hq _ ha _ hb e
    exact boolEq _ _ _ f (eq.symm ▸ g)

/-- All the edges outside the root component are absent. -/
structure Rooted (G : SimpleGraph V) (L : Finset V) (v : V) : Prop where
  root : v ∈ L
  edges : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → Inside G L v x

noncomputable def island (G : SimpleGraph V) (L : Finset V) (v : V) : Finset V := by
  classical
  exact L.filter (Inside G L v)

theorem islandMem : x ∈ island G L v ↔ x ∈ L ∧ Inside G L v x := by
  classical
  exact mem_filter

/-- Vertices of F touching one of the two sides of the rooted component. -/
def Mark (G : SimpleGraph V) (B : Finset V) (p : V → Bool) (i : Bool) (x : V) :=
  ∃ z ∈ B, G.Adj x z ∧ p z = i

def aux (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ z ∈ I, G.Adj x z ∧ G.Adj y z
  symm := by
    constructor
    rintro x y ⟨n,z,hz,a,b⟩
    exact ⟨n.symm,z,hz,b,a⟩
  loopless := by
    constructor
    exact fun x h => h.1 rfl

/-- Endpoints may be equal. Vertices witnessing the links are outside the path. -/
def Crosses (G : SimpleGraph V) (I B : Finset V) (p : V → Bool) (F : Finset V) :=
  ∃ x y, Mark G B p false x ∧ Mark G B p true y ∧
    ∃ d : (aux G I).Walk x y, d.IsPath ∧ ∀ z ∈ d.support, z ∈ F

theorem fromInside [DecidableEq V] {p : V → Bool} (mx : Mark G B p false x)
    (my : Mark G B p true y) (h : Inside (aux G I) F x y) : Crosses G I B p F := by
  obtain ⟨d,hd⟩ := h
  exact ⟨x,y,mx,my,d.bypass,d.bypass_isPath,fun z j => hd z (d.support_bypass_subset_support j)⟩

theorem constantAux [DecidableEq V] {q : V → Bool}
    (s : I ⊆ L) (hq : Proper2 G (L ∪ F) q)
    (h : Inside (aux G I) F x y) : q x = q y := by
  obtain ⟨d,hd⟩ := h
  induction d with
  | nil => rfl
  | @cons a b c e d ih =>
    rw [support_cons] at hd
    apply Eq.trans _ (ih (fun z hz => hd z (List.mem_cons_of_mem _ hz)))
    obtain ⟨_,z,hz,e₁,e₂⟩ := e
    have m := hq _ (mem_union_right _ (hd a (by simp))) _ (mem_union_left _ (s hz)) e₁
    have n := hq _ (mem_union_right _ (hd b (List.mem_cons_of_mem _ d.start_mem_support)))
      _ (mem_union_left _ (s hz)) e₂
    exact boolEq _ _ _ (Ne.symm m) (Ne.symm n)
end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 SimpleGraph SimpleGraph.Walk
variable {V : Type} {G : SimpleGraph V} {v w x y : V} {L R C : Finset V}

theorem walkProp (Q : V → Prop) (p : G.Walk x y)
    (hx : Q x) (h : ∀ a ∈ p.support, ∀ b ∈ p.support, G.Adj a b → Q a → Q b) :
    ∀ z ∈ p.support, Q z := by
  induction p with
  | nil => simpa
  | @cons a b c e p ih =>
    rw [support_cons] at h ⊢
    have s : ∀ d ∈ p.support, d ∈ a :: p.support := fun _ u => List.mem_cons_of_mem _ u
    have hb := h _ (by simp) _ (s _ p.start_mem_support) e hx
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    exact ih hb (fun i u j k => h i (s i u) j (s j k)) z m

/-- Two ends joined to the root suffice after losing any one path vertex. -/
theorem avoid (Q : V → Prop) (p : G.Walk x y) (nd : p.support.Nodup)
    (hx : x ≠ w → Q x) (hy : y ≠ w → Q y)
    (h : ∀ a ∈ p.support, ∀ b ∈ p.support, b ≠ w → G.Adj a b → Q a → Q b) :
    ∀ z ∈ p.support, z ≠ w → Q z := by
  induction p with
  | nil => simpa
  | @cons a b c e p ih =>
    rw [support_cons] at h nd ⊢
    have s : ∀ d ∈ p.support, d ∈ a :: p.support := fun _ u => List.mem_cons_of_mem _ u
    intro z hz ne
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx ne
    by_cases k : a = w
    · have outside : ∀ d ∈ p.reverse.support, d ≠ w := by
        intro d j eq
        exact (List.nodup_cons.mp nd).1 (by rw [k,← eq]; simpa using j)
      apply walkProp Q p.reverse (hy (outside _ p.reverse.start_mem_support)) _ z (by simpa)
      intro i u j t
      exact h i (s _ (by simpa using u)) j (s _ (by simpa using t)) (outside _ t)
    exact ih (List.nodup_cons.mp nd).2 (fun n => h _ (by simp) _ (s _ p.start_mem_support)
      n e (hx k)) hy (fun i u j t => h i (s _ u) j (s _ t)) z m ne

variable [DecidableEq V]
def cycleSet (v : V) (p : G.Walk x y) := insert v p.support.toFinset

theorem coreConnected {p : G.Walk x y} (q : Route G R v p)
    (vw : v ≠ w) (sub : (cycleSet v p).erase w ⊆ L) :
    ∀ z ∈ (cycleSet v p).erase w, Inside G L v z := by
  have hv := sub (mem_erase.mpr ⟨vw,mem_insert_self _ _⟩)
  have inc (z) (hz : z ∈ p.support) (ne : z ≠ w) : z ∈ L :=
    sub (mem_erase.mpr ⟨ne,mem_insert_of_mem (List.mem_toFinset.mpr hz)⟩)
  intro z hz
  obtain ⟨n,t⟩ := mem_erase.mp hz
  rcases mem_insert.mp t with rfl|h
  · exact here hv
  exact avoid (Inside G L v) p q.2.2.1.support_nodup
    (fun j => stepIn (here hv) q.1 (inc _ p.start_mem_support j))
    (fun j => stepIn (here hv) q.2.1 (inc _ p.end_mem_support j))
    (fun _ _ b hb ne e l => stepIn l e (inc b hb ne)) _ (List.mem_toFinset.mp h) n

theorem coreSub {O U : Finset V} (ou : O ⊆ U) : O.erase w ⊆ rest U C O w := by
  intro z hz
  obtain ⟨n,h⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨ou h,fun k => (mem_sdiff.mp k).2 h⟩⟩

theorem window {p : G.Walk x y} (q : Route G R v p) (s : Side G R C) (vr : v ∉ R)
    (wo : w ∈ cycleSet v p ∩ C) :
    Rooted G (rest (insert v R) C (cycleSet v p) w) v := by
  let O := cycleSet v p
  let L := rest (insert v R) C O w
  have vw : v ≠ w := fun h => vr (h.symm ▸ s.1 (mem_inter.mp wo).2)
  have ou : O ⊆ insert v R := insert_subset_insert v
    (fun _ m => q.2.2.2.2 _ (List.mem_toFinset.mp m))
  have sl : O.erase w ⊆ L := coreSub ou
  have tail (z) (h : z ∈ L) (k : z ∉ O.erase w) : z ∈ R \ C := by
    simp only [L,rest,mem_erase,mem_sdiff,mem_insert,O,cycleSet] at *
    tauto
  refine ⟨sl (mem_erase.mpr ⟨vw,mem_insert_self _ _⟩),?_⟩
  intro a ha b hb e
  by_cases aa : a ∈ O.erase w
  · exact coreConnected q vw sl _ aa
  by_cases bb : b ∈ O.erase w
  · exact stepIn (coreConnected q vw sl _ bb) e.symm ha
  exact (s.2.2 a (tail a ha aa) b (tail b hb bb) e).elim

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 SimpleGraph SimpleGraph.Walk
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F B L I N Z : Finset V}
  {v w x y : V} {p : V → Bool}

theorem paintCross (f : V → Bool)
    (same : ∀ x ∈ B, f x = p x) (sub : B ⊆ L) (isol : I ⊆ L)
    (d : Crosses G I B p F) (h : Proper2 G (L ∪ F) f) : False := by
  obtain ⟨a,b,⟨s,hs,e,u⟩,⟨t,ht,g,j⟩,c,_,hc⟩ := d
  have m := h _ (mem_union_right _ (hc _ c.start_mem_support)) _ (mem_union_left _ (sub hs)) e
  have n := h _ (mem_union_right _ (hc _ c.end_mem_support)) _ (mem_union_left _ (sub ht)) g
  rw [same _ hs,u,constantAux isol h ⟨c,hc⟩] at m
  rw [same _ ht,j] at n
  cases k : f b
  · exact m k
  exact n k

theorem extendPaint (sa : Stable G F) (dis : Disjoint F L)
    (edge : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → x ∈ B) (hp : Proper2 G L p)
    (no : ¬ Crosses G (L \ B) B p F) : ∃ f, Proper2 G (L ∪ F) f := by
  classical
  let I := L \ B
  let Q (z) := ∃ a, Mark G B p false a ∧ Inside (aux G I) F a z
  let D (z) := ∃ t ∈ F, G.Adj t z ∧ Q t
  let f (z) := if z ∈ F then decide (Q z) else if z ∈ B then p z else !(decide (D z))
  have atB (z) (hz : z ∈ L) (k : z ∈ B) : f z = p z := by
    have h : z ∉ F := fun t => disjoint_left.mp dis t hz
    simp [f,h,k]
  have link (a) (m : a ∈ F) (b) (r : b ∈ L) (e : G.Adj a b) : f a ≠ f b := by
    by_cases bb : b ∈ B
    · rw [atB b r bb]
      cases t : p b
      · have k : Q a := ⟨a,⟨b,bb,e,t⟩,here m⟩
        simp [f,m,k]
      · have k : ¬ Q a := by
          rintro ⟨z,mark,hz⟩
          exact no (fromInside mark ⟨b,bb,e,t⟩ hz)
        simp [f,m,k]
    have bn : b ∉ F := fun u => disjoint_left.mp dis u r
    have eq : D b ↔ Q a := by
      constructor
      · rintro ⟨z,hz,d,k⟩
        by_cases u : z = a
        · exact u ▸ k
        obtain ⟨i,mi,hi⟩ := k
        exact ⟨i,mi,stepIn hi ⟨u,b,mem_sdiff.mpr ⟨r,bb⟩,d,e⟩ m⟩
      exact fun k => ⟨a,m,e,k⟩
    simp [f,m,bn,bb,eq]
  refine ⟨f,?_⟩
  intro a ha b hb e
  rcases mem_union.mp ha with u|u <;> rcases mem_union.mp hb with t|t
  · rw [atB _ u (edge _ u _ t e),atB _ t (edge _ t _ u e.symm)]
    exact hp a u b t e
  · exact (link _ t _ u e.symm).symm
  · exact link _ u _ t e
  exact (sa a u b t e).elim

variable [Fintype V]

/-- Exact rooted bipartite obstruction. The independent set may be empty. -/
theorem pathIff (root : Rooted G L v) (hp : Proper2 G L p) (sa : Stable G F)
    (dis : Disjoint F L) :
    3 ≤ rk G (L ∪ F) ↔ Crosses G (L \ island G L v) (island G L v) p F := by
  constructor
  · intro hi
    by_contra no
    obtain ⟨f,hf⟩ := extendPaint sa dis
      (fun x hx y hy e => islandMem.mpr ⟨hx,root.edges _ hx _ hy e⟩) hp no
    have := twoCost f hf
    omega
  intro d
  by_contra! low
  obtain ⟨f,hf,hv⟩ := normalTwo (mem_union_left F root.root) (by omega : rk G (L ∪ F) ≤ 2)
  let g := fun z => if p v then !(f z) else f z
  have hg : Proper2 G (L ∪ F) g := by
    intro x hx y hy e
    have a := hf _ hx _ hy e
    cases t : p v <;> simp [g,t,a]
  have gl : Proper2 G L g := fun _ j _ k => hg _ (mem_union_left _ j) _ (mem_union_left _ k)
  apply paintCross g _ _ sdiff_subset d hg
  · exact fun _ m => forced g p gl hp (islandMem.mp m).2 (by cases i : p v <;> simp [g,hv,i])
  exact fun _ m => (islandMem.mp m).1

theorem connectedOne (r : v ∈ L) (all : ∀ t ∈ L, Inside G L v t)
    (hp : Proper2 G L p) (sa : Stable G F) (dis : Disjoint F L) :
    3 ≤ rk G (L ∪ F) ↔ ∃ z ∈ F, Mark G L p false z ∧ Mark G L p true z := by
  have root : Rooted G L v := ⟨r,fun a ha _ _ _ => all a ha⟩
  have eq : island G L v = L := by
    ext a
    exact islandMem.trans ⟨And.left,fun h => ⟨h,all a h⟩⟩
  rw [pathIff root hp sa dis,eq,sdiff_self]
  constructor
  · rintro ⟨a,b,m,n,d,_,s⟩
    have h := s a d.start_mem_support
    cases d with
    | nil => exact ⟨a,h,m,n⟩
    | cons e d =>
      obtain ⟨_,z,hz,_⟩ := e
      exact (notMem_empty z hz).elim
  rintro ⟨a,h,m,n⟩
  exact fromInside m n (here h)

omit [Fintype V] in
theorem noCutPath (sa : F ⊆ N) (miss : Disjoint F Z)
    (d : Crosses G I B p F) : Crosses G I B p (N \ Z) := by
  obtain ⟨a,b,m,n,q,h,s⟩ := d
  exact ⟨a,b,m,n,q,h,fun z j => mem_sdiff.mpr
    ⟨sa (s z j),disjoint_left.mp miss (s z j)⟩⟩

/-- Path supports can be shrunk independently. Shared witnesses in I have no capacity. -/
def PathPack (G : SimpleGraph V) (N I B : Finset V) (p : V → Bool) (n : ℕ) :=
  ∃ J : Finset ℕ, J.card = n ∧ ∃ F : ℕ → Finset V,
    (∀ i ∈ J, F i ⊆ N ∧ Stable G (F i) ∧ Crosses G I B p (F i)) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)

theorem packIff (root : Rooted G L v) (hp : Proper2 G L p) (dis : Disjoint N L) (n : ℕ) :
    Packing G N L 3 n ↔ PathPack G N (L \ island G L v) (island G L v) p n := by
  constructor
  · rintro ⟨J,sz,F,h,d⟩
    refine ⟨J,sz,F,?_,d⟩
    intro i j
    obtain ⟨s,t,r⟩ := h i j
    exact ⟨s,t,(pathIff root hp t (dis.mono_left s)).mp r⟩
  rintro ⟨J,sz,F,h,d⟩
  refine ⟨J,sz,F,?_,d⟩
  intro i j
  obtain ⟨s,t,r⟩ := h i j
  exact ⟨s,t,(pathIff root hp t (dis.mono_left s)).mpr r⟩

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 SimpleGraph SimpleGraph.Walk
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U R C O L N F Z : Finset V} {v w x y : V} {p : V → Bool} {a n : ℕ}

/-- The finite separating oracle. Empty sets are omitted. -/
def Obstacle (G : SimpleGraph V) (L N T : Finset V) :=
  T ⊆ N ∧ Stable G T ∧
    ((1 ≤ T.card ∧ T.card ≤ 2 ∧ 3 ≤ rk G (L ∪ T)) ∨
      (T.card = 3 ∧ ¬ ∃ t p, Anchored G L T t p))

def Through (G : SimpleGraph V) (L N Z : Finset V) :=
  Z ⊆ N ∧ ∀ T, Obstacle G L N T → (T ∩ Z).Nonempty

omit [Fintype V] in
theorem throughIff (lo : rk G L ≤ 2) (sub : Z ⊆ N) :
    Through G L N Z ↔ Hits G N L Z ∧ LocalPins G L (N \ Z) := by
  constructor
  · rintro ⟨_,h⟩
    constructor
    · intro T t s k hi
      have e : T.Nonempty := by
        by_contra no
        rw [not_nonempty_iff_eq_empty.mp no,union_empty] at hi
        omega
      exact h _ ⟨t,s,.inl ⟨card_pos.mpr e,k,hi⟩⟩
    intro T t k s
    by_contra no
    obtain ⟨z,hz⟩ := h _ ⟨t.trans sdiff_subset,s,.inr ⟨k,no⟩⟩
    exact (mem_sdiff.mp (t (mem_inter.mp hz).1)).2 (mem_inter.mp hz).2
  rintro ⟨h,l⟩
  refine ⟨sub,?_⟩
  rintro T ⟨t,s,⟨_,k,r⟩|⟨k,m⟩⟩
  · exact h T t s k r
  by_contra no
  exact m (l T (fun z hz => mem_sdiff.mpr ⟨t hz,fun j => no ⟨z,mem_inter.mpr ⟨hz,j⟩⟩⟩) k s)

omit [Fintype V] in
theorem branchPoint {T : Finset V} (t : Obstacle G L N T) (z : Through G L N Z) :
    T.card ≤ 3 ∧ ∃ u ∈ T, u ∈ Z := by
  obtain ⟨u,h⟩ := z.2 T t
  refine ⟨?_,u,mem_inter.mp h⟩
  rcases t.2.2 with ⟨_,k,_⟩|⟨k,_⟩ <;> omega

theorem throughMove {d : G.Walk x y} (s : Side G R C) (vr : v ∉ R)
    (q : Shortest G R v d) (uw : insert v R ⊆ W)
    (ru : rk G (insert v R) = 3) (bal : a+3 = rk G W + 1)
    (wo : w ∈ cycleSet v d ∩ C)
    (t : Through G (rest (insert v R) C (cycleSet v d) w)
      (nb G (W \ insert v R) w) Z) (cheap : Z.card < a-1) :
    a ≤ rk G (work W (insert v R) C (cycleSet v d)) ∧
      3 ≤ rk G (W \ work W (insert v R) C (cycleSet v d)) := by
  have m := (minSides s vr q).1
  have lo := P83.ceiling m wo
  obtain ⟨h,j⟩ := (throughIff (Nat.le_of_lt_succ lo) t.1).mp t
  exact localMove ru bal uw (s.1.trans (subset_insert _ _)) s.2.1 m wo j h cheap

theorem cutBound (root : Rooted G L v) (hp : Proper2 G L p) (dis : Disjoint N L)
    (cut : ¬ Crosses G (L \ island G L v) (island G L v) p (N \ Z))
    (pk : Packing G N L 3 n) : n ≤ Z.card := by
  obtain ⟨J,sz,A,h,d⟩ := (packIff root hp dis n).mp pk
  have lb (i) (hi : i ∈ J) : 1 ≤ (A i ∩ Z).card := by
    apply card_pos.mpr
    obtain ⟨s,_,r⟩ := h i hi
    by_contra no
    exact cut (noCutPath s (disjoint_left.mpr (fun z hz j => no ⟨z,mem_inter.mpr ⟨hz,j⟩⟩)) r)
  let B := fun i => A i ∩ Z
  have pair : (↑J : Set ℕ).PairwiseDisjoint B :=
    fun i hi j hj ne => (d i hi j hj ne).mono inter_subset_left inter_subset_left
  have sub : J.biUnion B ⊆ Z := fun x hx => by
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp m).2
  have e : ∑ i ∈ J, (A i ∩ Z).card ≤ Z.card := by
    simpa only [card_biUnion pair,B] using card_le_card sub
  simpa [sz] using (sum_le_sum lb).trans e

theorem pathMove {d : G.Walk x y} (s : Side G R C) (vr : v ∉ R)
    (q : Shortest G R v d) (uw : insert v R ⊆ W)
    (ru : rk G (insert v R) = 3) (bal : a+3 = rk G W + 1)
    (wo : w ∈ cycleSet v d ∩ C) (l : L = rest (insert v R) C (cycleSet v d) w)
    (eq : N = nb G (W \ insert v R) w)
    (hp : Proper2 G L p)
    (cut : ¬ Crosses G (L \ island G L v) (island G L v) p (N \ Z))
    (cheap : Z.card < a-1) :
    a ≤ rk G (work W (insert v R) C (cycleSet v d)) ∧
      3 ≤ rk G (W \ work W (insert v R) C (cycleSet v d)) := by
  subst L N
  have dis : Disjoint (nb G (W \ insert v R) w) (rest (insert v R) C (cycleSet v d) w) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp ((nbMem G).mp h).1).2
      (mem_sdiff.mp (mem_erase.mp k).2).1
  exact packMove ru bal uw (s.1.trans (subset_insert _ _)) s.2.1 (minSides s vr q).1 wo
    fun pk => cheap.not_ge (cutBound (window q.1 s vr wo) hp dis cut pk)

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 Partners SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U R C O L N F Z H : Finset V} {v w x y : V} {f : V → ℕ} {P : Finset ℕ} {a i : ℕ}

/-- Same recolouring as frozenPacking, retaining the actual index and the whole exterior. -/
theorem colorBlock (bal : a+3 = rk G W + 1) (hw : w ∈ O)
    (hf : Paint G (W \ O) f P) (size : P.card+1 = a) (hi : i ∈ P) :
    let A := W \ O
    let N := tight G A f P (nb G A w)
    let D := N.filter fun z => f z = i
    Stable G D ∧ 3 ≤ rk G (O.erase w ∪ D) := by
  intro A N D
  let L := O.erase w
  have ns : N ⊆ A := fun _ h => ((nbMem G).mp (tightMem.mp h).1).1
  have sub : D ⊆ N := filter_subset _ _
  have ind : Stable G (D) := by
    intro x h y k e
    exact hf.2 _ (ns (sub h)) _ (ns (sub k)) e
      ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
  refine ⟨ind,?_⟩
  obtain ⟨g,hg,law⟩ := refit hf hi
  have missing (z) (h : z ∈ A \ D) (e : G.Adj w z) : g z ≠ i := by
    intro j
    obtain ⟨p,q⟩ := mem_sdiff.mp h
    have u : z ∈ A := p
    obtain ⟨j',r⟩ := law z p j
    exact q (mem_filter.mpr ⟨tightMem.mpr ⟨(nbMem G).mpr ⟨u,e⟩,r⟩,j'⟩)
  have val : rk G (insert w (A \ D)) ≤ P.card := by
    apply P83.cost (f := fun x => if x = w then i else g x)
    constructor
    · intro x h; dsimp only; split
      · exact hi
      · exact hg.1 _ (mem_sdiff.mp ((mem_insert.mp h).resolve_left (by assumption))).1
    · intro x h y k e
      dsimp only
      split_ifs with r s t
      · exact (e.ne (r.trans s.symm)).elim
      · subst x; exact (missing _ ((mem_insert.mp k).resolve_left s) e).symm
      · subst y; exact missing _ ((mem_insert.mp h).resolve_left r) e.symm
      · exact hg.2 _ (mem_sdiff.mp ((mem_insert.mp h).resolve_left r)).1 _
          (mem_sdiff.mp ((mem_insert.mp k).resolve_left t)).1 e
  have sub' : W ⊆ insert w (A \ D) ∪ (L ∪ D) := by
    intro z hz
    have r : W \ insert w L = A := by dsimp [L,A]; rw [insert_erase hw]
    rw [← r]
    simp only [mem_union,mem_sdiff,mem_insert]; tauto
  have t := P83.cover (G := G) sub'
  change rk G W ≤ rk G (insert w (A \ D)) + rk G ((O.erase w) ∪ D) at t
  omega

/-- Global necessary condition per colour. The obstruction itself is a singleton. -/
theorem pinnedOne (bal : a+3 = rk G W + 1) (hw : w ∈ O)
    (hf : Paint G (W \ O) f P) (size : P.card+1 = a) (hi : i ∈ P)
    (rv : v ∈ O.erase w) (conn : ∀ z ∈ O.erase w, Inside G (O.erase w) v z)
    (lo : rk G (O.erase w) ≤ 2) :
    ∃ z ∈ W \ O, G.Adj w z ∧ f z = i ∧ FixedAt G (W \ O) f P z ∧
      3 ≤ rk G (insert z (O.erase w)) := by
  let A := W \ O
  let N := tight G A f P (nb G A w)
  let D := N.filter fun z => f z = i
  have un : ∀ z ∈ D, z ∈ A ∧ G.Adj w z ∧ f z = i ∧ FixedAt G A f P z := by
    intro z hz
    obtain ⟨t,u⟩ := mem_filter.mp hz
    obtain ⟨k,l⟩ := tightMem.mp t
    obtain ⟨j,b⟩ := (nbMem G).mp k
    exact ⟨j,b,u,l⟩
  have dis : Disjoint D (O.erase w) := disjoint_left.mpr
    fun z hz m => (mem_sdiff.mp (un z hz).1).2 (mem_erase.mp m).2
  obtain ⟨p,hp,_⟩ := normalTwo rv lo
  obtain ⟨ind,bad⟩ := colorBlock bal hw hf size hi
  obtain ⟨z,hz,m,n⟩ := (connectedOne rv conn hp ind dis).mp bad
  obtain ⟨j,e,u,t⟩ := un z hz
  refine ⟨z,j,e,u,t,?_⟩
  have sub := singleton_subset_iff.mpr hz
  rw [← singleton_union,union_comm]
  exact (connectedOne rv conn hp (fun _ r _ s => ind _ (sub r) _ (sub s))
    (dis.mono_left sub)).mpr ⟨z,mem_singleton_self _,m,n⟩

/-- An exterior witness adjacent to w cannot lie in the retained bipartite part. -/
theorem localize (m : P83.Minimal G U C O 3) (st : Stable G C) (wo : w ∈ O ∩ C)
    (zW : x ∈ W) (e : G.Adj w x) (hi : 3 ≤ rk G (insert x (O.erase w))) :
    x ∈ nb G (W \ U) w ∧ 3 ≤ rk G (insert x (rest U C O w)) := by
  have sub := insert_subset_insert x (coreSub (w := w) (C := C) m.1)
  refine ⟨(nbMem G).mpr ⟨mem_sdiff.mpr ⟨zW,?_⟩,e⟩,hi.trans (rmono G sub)⟩
  intro h
  have ne := e.ne.symm
  have xc : x ∉ C := fun j => st _ (mem_inter.mp wo).2 _ j e
  have q : x ∈ rest U C O w :=
    mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨h,fun b => xc (mem_sdiff.mp b).1⟩⟩
  exact (P83.ceiling m wo).not_ge (hi.trans (rmono G (insert_subset q (coreSub m.1))))

noncomputable def pins (G : SimpleGraph V) (N O : Finset V) (w : V) := by
  classical
  exact N.filter fun z => 3 ≤ rk G (insert z (O.erase w))

omit [Fintype V] in
theorem pinMem : x ∈ pins G N O w ↔ x ∈ N ∧ 3 ≤ rk G (insert x (O.erase w)) := by
  classical
  exact mem_filter

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 Partners SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U R C O N H : Finset V} {v w x y : V} {f : V → ℕ} {P : Finset ℕ} {a : ℕ}

theorem pinPalette (bal : a+3 = rk G W + 1) 
    (m : P83.Minimal G U C O 3) (st : Stable G C) (wo : w ∈ O ∩ C)
    (rv : v ∈ O.erase w) (conn : ∀ z ∈ O.erase w, Inside G (O.erase w) v z)
    (hf : Paint G (W \ O) f P) (size : P.card+1 = a) :
    let K := pins G (nb G (W \ U) w) O w
    let D := tight G (W \ O) f P K
    D.image f = P ∧ a-1 ≤ D.card ∧
    ∀ z ∈ K, 3 ≤ rk G (insert z (rest U C O w)) := by
  intro K D
  have low := (rmono G (coreSub (w := w) (C := C) m.1)).trans_lt (P83.ceiling m wo)
  have e : D.image f = P := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      have zW := mem_sdiff.mp ((nbMem G).mp (pinMem.mp (tightMem.mp hz).1).1).1
      exact hf.1 _ (mem_sdiff.mpr ⟨zW.1,fun h => zW.2 (m.1 h)⟩)
    intro i hi
    obtain ⟨z,j,h,n,r,t⟩ := pinnedOne bal (mem_inter.mp wo).1 hf size hi rv conn
      (Nat.le_of_lt_succ low)
    have h' := localize m st wo (mem_sdiff.mp j).1 h t
    exact mem_image.mpr ⟨z,tightMem.mpr ⟨pinMem.mpr ⟨h'.1,t⟩,r⟩,n⟩
  have sz := card_image_le (s := D) (f := f)
  rw [e] at sz
  refine ⟨e,by omega,?_⟩
  intro z hz
  obtain ⟨t,hi⟩ := pinMem.mp hz
  obtain ⟨j,b⟩ := (nbMem G).mp t
  exact (localize m st wo (mem_sdiff.mp j).1 b hi).2

/-- The exterior, not merely the smaller work set, must already be expensive. -/
theorem sparsePins (bal : a+3 = rk G W + 1) (ru : rk G U = 3)
    (m : P83.Minimal G U C O 3) (st : Stable G C) (wo : w ∈ O ∩ C)
    (rv : v ∈ O.erase w) (conn : ∀ z ∈ O.erase w, Inside G (O.erase w) v z)
    (few : (pins G (nb G (W \ U) w) O w).card < a-1) :
    a ≤ rk G (W \ O) ∧ 3 ≤ rk G O := by
  refine ⟨?_,m.2.1⟩
  by_contra! low
  obtain ⟨g,hg,sz⟩ := (color_minimum G (W \ O)).1
  have c : ((W \ O).image g).card = rk G (W \ O) := sz
  have sub : W ⊆ (W \ O) ∪ U := fun z h => by
    by_cases j : z ∈ O
    · exact mem_union_right _ (m.1 j)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,j⟩)
  have t := P83.cover (G := G) sub
  have f : Paint G (W \ O) g ((W \ O).image g) := ⟨fun _ h => mem_image_of_mem _ h,hg⟩
  have b := (pinPalette bal m st wo rv conn f (by omega)).2.1
  exact few.not_ge (b.trans (card_le_card (fun _ h => (tightMem.mp h).1)))

/-- One and the same exterior painting works for both sides, all orientations and all w. -/
theorem simultaneousPins (bal : a+3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (uw : insert v R ⊆ W) (ru : rk G (insert v R) = 3)
    (vr : v ∉ R) {d : G.Walk x y} (q : Shortest G R v d) :
    let O := cycleSet v d
    ∃ f P, Paint G (W \ O) f P ∧ P.card + 1 = a ∧
      ∀ C, Side G R C → ∀ w ∈ O ∩ C,
        let K := pins G (nb G (W \ insert v R) w) O w
        let D := tight G (W \ O) f P K
        D.image f = P ∧ a-1 ≤ D.card ∧
        ∀ z ∈ K, 3 ≤ rk G (insert z (rest (insert v R) C O w)) := by
  intro O
  have ou : O ⊆ insert v R := insert_subset_insert v
    (fun _ h => q.1.2.2.2.2 _ (List.mem_toFinset.mp h))
  have low := lowOutside G ns (ou.trans uw) (routeHigh q.1)
  obtain ⟨g,hg,sz⟩ := (color_minimum G (W \ O)).1
  have c : ((W \ O).image g).card = rk G (W \ O) := sz
  have t := P83.cover (G := G) (show W ⊆ (W \ O) ∪ insert v R by
    intro z h
    by_cases j : z ∈ O
    · exact mem_union_right _ (ou j)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,j⟩))
  have f : Paint G (W \ O) g ((W \ O).image g) := ⟨fun _ h => mem_image_of_mem _ h,hg⟩
  have e : ((W \ O).image g).card+1 = a := by omega
  refine ⟨g,_,f,e,?_⟩
  intro C s w wo
  have vw : v ≠ w := fun j => vr (j.symm ▸ s.1 (mem_inter.mp wo).2)
  exact pinPalette bal (minSides s vr q).1 s.2.1 wo
    (mem_erase.mpr ⟨vw,mem_insert_self _ _⟩) (coreConnected q.1 vw (Subset.refl _)) f e

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 Partners SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U R C O A D N H : Finset V} {v w x y : V} {f : V → ℕ} {P : Finset ℕ} {a i j : ℕ}

/-- Keep only spokes from the distinguished vertex to the prescribed set. -/
def trim (G : SimpleGraph V) (w : V) (D : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = w → y ∈ D) ∧ (y = w → x ∈ D)
  symm := by
    constructor
    exact fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by
    constructor
    exact fun _ h => h.1.ne rfl

omit [Fintype V] [DecidableEq V] in
theorem trimLe : trim G w D ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
theorem trimPaint (wa : w ∉ A) (h : Proper (trim G w D) A f) : Proper G A f :=
  fun _ hx _ hy e => h _ hx _ hy ⟨e,fun p => (wa (p ▸ hx)).elim,fun p => (wa (p ▸ hy)).elim⟩

/-- A reduced 6-chromatic subgraph with only the compulsory neighbours at w. -/
theorem projectedRank (bal : a+3 = rk G W + 1)
    (m : P83.Minimal G U C O 3) (st : Stable G C) (wo : w ∈ O ∩ C)
    (rv : v ∈ O.erase w) (conn : ∀ z ∈ O.erase w, Inside G (O.erase w) v z)
    (ru : rk G U = 3) :
    a ≤ rk (trim G w (pins G (nb G (W \ U) w) O w)) (insert w (W \ O)) := by
  let D := pins G (nb G (W \ U) w) O w
  let A := W \ O
  let J := trim G w D
  have wa : w ∉ A := fun h => (mem_sdiff.mp h).2 (mem_inter.mp wo).1
  by_contra! low
  obtain ⟨g,hg,s⟩ := (color_minimum J (insert w A)).1
  let P := (insert w A).image g
  have small : P.card < a := s.trans_lt low
  have ag : Proper G A g := trimPaint (D := D) wa
    (fun _ hx _ hy => hg _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))
  have f : Paint G A g P := ⟨fun _ hx => mem_image_of_mem _ (mem_insert_of_mem hx),ag⟩
  have z := P83.cost f
  have t := P83.cover (G := G) (show W ⊆ A ∪ U by
    intro x h
    by_cases j : x ∈ O
    · exact mem_union_right _ (m.1 j)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,j⟩))
  have e : P.card+1 = a := by omega
  have eq := (pinPalette bal m st wo rv conn f e).1
  obtain ⟨u,hu,k⟩ := mem_image.mp
    (show g w ∈ (tight G A g P D).image g by rw [eq]; exact mem_image_of_mem g (mem_insert_self _ _))
  have ud : u ∈ D := (tightMem.mp hu).1
  obtain ⟨j,b⟩ := (nbMem G).mp (pinMem.mp ud).1
  have ua : u ∈ A := mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,fun h => (mem_sdiff.mp j).2 (m.1 h)⟩
  exact hg _ (mem_insert_of_mem ua) _ (mem_insert_self _ _)
    ⟨b.symm,fun h => (b.ne h.symm).elim,fun _ => ud⟩ k

/-- Independence is in the original exterior. There is no bound on the size of S. -/
theorem survives {S : Finset V} (st : Stable G S) (dis : Disjoint S D)
    (r : a ≤ rk (trim G w D) (insert w A)) : a ≤ rk G (A \ S) + 1 := by
  have su : Stable (trim G w D) (insert w S) := by
    intro x h y k e
    rcases mem_insert.mp h with rfl|p <;> rcases mem_insert.mp k with t|u
    · exact e.1.ne t.symm
    · exact disjoint_left.mp dis u (e.2.1 rfl)
    · exact disjoint_left.mp dis p (e.2.2 t)
    exact st _ p _ u e.1
  have t := P83.cover (G := trim G w D) (show insert w A ⊆ (A \ S) ∪ insert w S by
    intro x h; simp only [mem_insert,mem_sdiff,mem_union] at *; tauto)
  obtain ⟨g,hg,sz⟩ := (color_minimum G (A \ S)).1
  have u : rk (trim G w D) (A \ S) ≤ rk G (A \ S) :=
    (color_minimum _ _).2 ⟨g,fun _ h _ k e => hg _ h _ k e.1,sz⟩
  exact r.trans (t.trans (Nat.add_le_add u (stableLow _ su)))

theorem exactTest (wa : w ∉ A) (sub : D ⊆ nb G A w) :
    a ≤ rk (trim G w D) (insert w A) ↔
    ∀ S ⊆ A, Stable G S → Disjoint S D → a ≤ rk G (A \ S) + 1 := by
  refine ⟨fun h _ _ st d => survives st d h,?_⟩
  intro h
  by_contra! low
  obtain ⟨f,hf,sz⟩ := (color_minimum (trim G w D) (insert w A)).1
  let S := A.filter (fun x => f x = f w)
  have ag : Proper G A f := trimPaint (D := D) wa
    (fun _ hx _ hy => hf _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))
  have s : Stable G S := by
    intro x hx y hy e
    obtain ⟨p,g⟩ := mem_filter.mp hx
    obtain ⟨q,j⟩ := mem_filter.mp hy
    exact ag x p y q e (g.trans j.symm)
  have d : Disjoint S D := by
    apply Finset.disjoint_left.mpr
    intro x hx t
    obtain ⟨p,g⟩ := mem_filter.mp hx
    have e := ((nbMem G).mp (sub t)).2
    exact hf _ (mem_insert_of_mem p) _ (mem_insert_self _ _)
      ⟨e.symm,fun l => (e.ne l.symm).elim,fun _ => t⟩ g
  have b := h S (filter_subset _ _) s d
  have u : (A \ S).image f ⊆ ((insert w A).image f).erase (f w) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨j,k⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun eq => k (mem_filter.mpr ⟨j,eq⟩),mem_image_of_mem f (mem_insert_of_mem j)⟩
  have t := P83.cost (G := G) (A := A \ S) (P := (A \ S).image f) (f := f)
    ⟨fun _ hx => mem_image_of_mem _ hx,fun _ x _ y => ag _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1⟩
  have k := card_lt_card (erase_ssubset (mem_image_of_mem f (mem_insert_self w A)))
  have z := (card_le_card u).trans_lt k
  have l := sz.trans_lt low
  omega

/-- Endpoints now have to be pinned, even when w has many other neighbours. -/
theorem pairPins (r : a ≤ rk (trim G w D) (insert w A)) (hf : Paint G A f P)
    (size : P.card < a) (hi : i ∈ P) (hj : j ∈ P) (ne : i ≠ j) :
    ∃ x ∈ D, ∃ y ∈ D, f x = i ∧ f y = j ∧
      ∃ d : G.Walk x y, d.IsPath ∧ Odd d.length ∧
        ∀ z ∈ d.support, z ∈ A ∧ (f z = i ∨ f z = j) := by
  have pg : Paint (trim G w D) A f P := ⟨hf.1,fun _ h _ k e => hf.2 _ h _ k e.1⟩
  obtain ⟨x,y,j₁,j₂,h,k,d,t,b,u⟩ := linkedPath pg.2 ne (noCut pg hi hj (size.trans_le r))
  have le : trim G w D ≤ G := trimLe
  exact ⟨x,j₁.2.1 rfl,y,j₂.2.1 rfl,h,k,d.mapLe le,t.mapLe le,by simpa using b,
    fun z hz => u z (by simpa using hz)⟩

/-- In the projected graph one can select a minimal core, whose spokes are all essential
under the original failure hypothesis. -/
theorem everyPin (ns : ¬ Split G W a 3) (sub : H ⊆ W)
    (rank : a ≤ rk (trim G w D) H)
    (avoid : Disjoint H (O.erase w)) (inc : O ⊆ W) (nw : N ⊆ W) :
    pins G N O w ⊆ H := by
  intro z hz
  obtain ⟨t,k⟩ := pinMem.mp hz
  by_contra missing
  have prev : a ≤ rk G H := by
    obtain ⟨g,hg,sz⟩ := (color_minimum G H).1
    exact rank.trans ((color_minimum _ _).2 ⟨g,fun _ h _ j e => hg _ h _ j e.1,sz⟩)
  apply ns
  refine ⟨H,sub,prev,k.trans (rmono G (insert_subset (mem_sdiff.mpr ⟨nw t,missing⟩) ?_))⟩
  exact fun _ j => mem_sdiff.mpr ⟨inc (mem_erase.mp j).2,Finset.disjoint_left.mp avoid.symm j⟩

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Derived03 Partners SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W R C O A D N Q H : Finset V} {v w x y : V} {f : V → ℕ} {P : Finset ℕ} {a : ℕ}

theorem coreWitness (ns : ¬ Split G W a 3) (ow : O ⊆ W) (wo : w ∈ O) (ro : 3 ≤ rk G O)
    (nw : N ⊆ W)
    (r : a ≤ rk (trim G w (pins G N O w)) (insert w (W \ O))) :
    let J := trim G w (pins G N O w)
    ∃ M ⊆ insert w (W \ O), Critical J M a ∧ w ∈ M ∧ pins G N O w ⊆ M ∧
      rk G (W \ M) ≤ 2 := by
  intro J
  obtain ⟨M,t,b⟩ := criticalExists r
  have mw : M ⊆ W := t.trans (insert_subset (ow wo) sdiff_subset)
  have dis : Disjoint M (O.erase w) := by
    apply Finset.disjoint_left.mpr
    intro z j h
    obtain ⟨ne,l⟩ := mem_erase.mp h
    exact (mem_sdiff.mp ((mem_insert.mp (t j)).resolve_left ne)).2 l
  have u := everyPin ns mw b.1.ge dis ow nw
  have big : a ≤ rk G M := by
    obtain ⟨g,hg,sz⟩ := (color_minimum G M).1
    exact b.1.ge.trans ((color_minimum _ _).2 ⟨g,fun _ h _ k e => hg _ h _ k e.1,sz⟩)
  have lo : rk G (W \ M) < 3 := Nat.lt_of_not_ge (fun h => ns ⟨M,mw,big,h⟩)
  refine ⟨M,t,b,?_,u,Nat.le_of_lt_succ lo⟩
  by_contra missed
  have s : M ⊆ W \ O := fun z j =>
    (mem_insert.mp (t j)).resolve_left (fun k => missed (k ▸ j))
  exfalso
  have sub : O ⊆ W \ M := fun z j => mem_sdiff.mpr ⟨ow j,fun k => (mem_sdiff.mp (s k)).2 j⟩
  exact lo.not_ge (ro.trans (rmono G sub))

/-- Structural constraints on one fixed H, with all paths quantified after H. -/
def Demands (G : SimpleGraph V) (W H : Finset V) :=
  let R := W \ H
  rk G R = 2 ∧ (∃ C, Side G R C) ∧
  ∀ v ∈ H, rk G (H.erase v) = 5 ∧ rk G (insert v R) = 3 ∧
    (∃ x y, ∃ d : G.Walk x y, Shortest G R v d) ∧
    ∀ x y, ∀ d : G.Walk x y, Shortest G R v d →
      let O := cycleSet v d
      ∃ f P, Paint G (W \ O) f P ∧ P.card = 5 ∧
        ∀ C, Side G R C → ∀ w ∈ O ∩ C,
          let N := nb G (H.erase v) w
          let B := pins G N O w
          let J := trim G w B
          let A := W \ O
          let M := tight G A f P B
          M.image f = P ∧ 5 ≤ M.card ∧
          (∀ z ∈ B, 3 ≤ rk G (insert z (rest (insert v R) C O w))) ∧
          6 ≤ rk J (insert w A) ∧
          (∃ K ⊆ insert w A, Critical J K 6 ∧ w ∈ K ∧ B ⊆ K ∧ rk G (W \ K) ≤ 2) ∧
          (∀ S, Stable G S → Disjoint S B → 5 ≤ rk G (A \ S)) ∧
          ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
            ∃ l ∈ B, ∃ r ∈ B, f l = i ∧ f r = j ∧
              ∃ e : G.Walk l r, e.IsPath ∧ Odd e.length ∧
                ∀ z ∈ e.support, z ∈ A ∧ (f z = i ∨ f z = j)

theorem demands (rw : rk G W = 8) (ns : ¬ Split G W 6 3)
    (hw : H ⊆ W) (cr : Critical G H 6) : Demands G W H := by
  have bal : 6+3 = rk G W+1 := by omega
  have lo : rk G (W \ H) < 3 := Nat.lt_of_not_ge (fun h => ns ⟨H,hw,cr.1.ge,h⟩)
  have un := runion G H (W \ H)
  rw [union_sdiff_of_subset hw,cr.1,rw] at un
  have costR : rk G (W \ H) = 2 := by omega
  let R := W \ H
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < R.card by
    have c := OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G _ (color_minimum G) R
    change rk G R = 2 at costR
    change rk G R ≤ R.card at c
    omega)
  obtain ⟨k,hk,_⟩ := normalTwo ht costR.le
  let C₀ := R.filter fun u => k u = false
  have side : Side G R C₀ := by
    refine ⟨filter_subset _ _,?_,?_⟩
    · intro a h b j e
      exact hk a (mem_filter.mp h).1 b (mem_filter.mp j).1 e
        ((mem_filter.mp h).2.trans (mem_filter.mp j).2.symm)
    intro a h b j e
    have l (z) (m : z ∈ R \ C₀) : k z ≠ false :=
      fun u => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,u⟩)
    exact hk a (mem_sdiff.mp h).1 b (mem_sdiff.mp j).1 e
      (boolEq _ _ _ (l a h).symm (l b j).symm)
  refine ⟨costR,⟨C₀,side⟩,?_⟩
  intro v vh
  have st : Stable G {v} := by simp [Stable]
  obtain ⟨k₀,u,eu⟩ := stableBatch bal ns hw cr (singleton_subset_iff.mpr vh)
    (singleton_nonempty _) st
  rw [sdiff_singleton_eq_erase] at k₀ eu
  rw [union_comm,singleton_union] at u eu
  have uw : insert v R ⊆ W := insert_subset (hw vh) sdiff_subset
  have vr : v ∉ R := fun j => (mem_sdiff.mp j).2 vh
  refine ⟨by omega,u,shortestExists side u.ge,?_⟩
  intro x y d q O
  obtain ⟨f,P,hf,sz,e⟩ := simultaneousPins bal ns uw u vr q
  refine ⟨f,P,hf,by omega,?_⟩
  intro C s w wo
  have vw : v ≠ w := fun b => vr (b.symm ▸ s.1 (mem_inter.mp wo).2)
  have m := (minSides s vr q).1
  have r := projectedRank bal m s.2.1 wo (mem_erase.mpr ⟨vw,mem_insert_self _ _⟩)
    (coreConnected q.1 vw (Subset.refl _)) u
  have h := e C s w wo
  change W \ insert v R = H.erase v at eu
  rw [eu] at h r
  have nw : nb G (H.erase v) w ⊆ W :=
    fun _ j => hw (mem_erase.mp ((nbMem G).mp j).1).2
  refine ⟨h.1,h.2.1,h.2.2,r,coreWitness ns (m.1.trans uw) (mem_inter.mp wo).1
    m.2.1 nw r,?_,?_⟩
  · intro S stS dis
    have keep := survives stS dis r
    change 5 ≤ rk G ((W \ insert v d.support.toFinset) \ S)
    omega
  exact fun _ hi _ hj ne => pairPins r hf (by omega) hi hj ne

/-- The two paintings and the three regions use this same H. -/
theorem frameDemands (rw : rk G W = 8) (ns : ¬ Split G W 6 3)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (mx : MaximalSize G W Q)
    (card : Q.card = 4 ∨ Q.card = 5) :
    ∃ X Y f g P B, Frame G W X Y f g P B ∧ X ⊆ Q ∧ Disjoint Y Q ∧
      P.card = 5 ∧ B.card = 3 ∧
      ∃ H ⊆ W \ P83.D W X Y f g B ∅, Critical G H 6 ∧ Demands G W H ∧
        ∀ i ∈ B, ∃ L ⊆ Z W X Y f g B {i}, Critical G L 4 ∧
          (∀ x ∈ X, g x = i → x ∈ L) ∧ (∀ y ∈ Y, f y = i → y ∈ L) ∧
          rk G (L ∩ H) = 2 ∧ rk G (L \ H) = 2 := by
  obtain ⟨X,Y,f,g,P,B,t,s,k,hp,hb⟩ :=
    frameExists (by omega : 6+3 = rk G W+1) (by decide) ns qw cq mx (by omega) (by omega)
  obtain ⟨H,sub,cr,all⟩ := three t (Subset.refl B) hp hb (by omega) ns
  refine ⟨X,Y,f,g,P,B,t,s,k,by omega,hb,H,sub,cr,demands rw ns (sub.trans sdiff_subset) cr,?_⟩
  intro i j
  obtain ⟨L,l,m,u,r,z,b⟩ := all i j
  exact ⟨L,l,m,u,r,z,by omega⟩

end E628.P84

namespace E628.P84
open Finset Block Matched P83 Partners SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W X Y H : Finset V} {w u v : V} {f g : V → ℕ} {P B : Finset ℕ} {k l : ℕ}

/-- One added vertex sees only the common neighbours of the entire clique.
The proof works in every clique size. -/
theorem cliqueTrim (s : X ⊆ W) (cl : G.IsClique (X : Set V)) (wx : w ∈ X)
    (r : rk G W = P.card + X.card) :
    P.card + 1 ≤ rk (trim G w (common G W X)) (insert w (W \ X)) := by
  let A := W \ X
  let J := trim G w (common G W X)
  by_contra! low
  obtain ⟨h,ph,c⟩ := (color_minimum J (insert w A)).1
  have wa : w ∉ A := fun j => (mem_sdiff.mp j).2 wx
  have pr : Proper G A h := trimPaint (D := common G W X) wa
    (fun _ j _ m e => ph _ (mem_insert_of_mem j) _ (mem_insert_of_mem m) e)
  have sub : A.image h ⊆ (insert w A).image h := image_subset_image (subset_insert _ _)
  have q := (card_le_card sub).trans_lt (c.trans_lt low)
  have hv : h w ∈ A.image h := by
    by_contra no
    have t : rk G A ≤ (A.image h).card := (color_minimum G A).2 ⟨h,pr,rfl⟩
    have b := runion G X (W \ X)
    rw [union_sdiff_of_subset s,clRank G cl] at b
    have eq := c.trans_lt low
    rw [image_insert,card_insert_of_notMem no] at eq
    change rk G W ≤ X.card + rk G A at b
    omega
  let K := X.erase w
  have ck : G.IsClique (K : Set V) := fun _ a _ b => cl (mem_erase.mp a).2 (mem_erase.mp b).2
  have z : K.card + 1 = X.card := card_erase_add_one wx
  obtain ⟨p,hp,sz⟩ := (color_minimum G K).1
  have d : (K.image p).card = rk G K := sz
  rw [clRank G ck] at d
  have eq : insert w K = X := insert_erase wx
  have hit := forcedColors G (x := w) (K := K) (W := W) (a := P.card + 1) (b := X.card)
    (by omega) (f := h) (by rw [eq]; exact pr) (by rw [eq]; exact q)
    hp (by omega) (c := h w) (by rw [eq]; exact hv)
  rw [(cliquePalette G ck z hp).1] at hit
  obtain ⟨x,hx,e,cx⟩ := hit
  obtain ⟨t,b⟩ := (commonMem G).mp hx
  have a : x ∈ A := mem_sdiff.mpr ⟨(mem_sdiff.mp t).1,fun y =>
    (mem_insert.mp (eq.symm ▸ y : x ∈ insert w K)).elim e.ne.symm (mem_sdiff.mp t).2⟩
  have y : x ∈ common G W X := (commonMem G).mpr ⟨a,fun j m => by
    rw [← eq] at m
    rcases mem_insert.mp m with rfl|n
    · exact e.symm
    exact b j n⟩
  exact ph _ (mem_insert_of_mem a) _ (mem_insert_self _ _)
    ⟨e.symm,fun k' => (e.ne k'.symm).elim,fun _ => y⟩ cx

theorem pinInBox (t : Frame G W X Y f g P B)
    (uX : u ∈ common G W X) (fr : f u ∉ B) : u ∈ D W X Y f g B ∅ := by
  obtain ⟨a,b⟩ := (commonMem G).mp uX
  have ny : u ∉ Y := fun h => fr (t.ty ▸ mem_image_of_mem _ h)
  have eq : g u ∉ B := by
    rw [← t.tx]
    intro h
    obtain ⟨z,j,e⟩ := mem_image.mp h
    exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw j,disjoint_left.mp t.dis j⟩)
      _ (mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,ny⟩) (b z j).symm e
  rw [dmem,sdiff_empty]
  exact ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp a).2,ny,fr,eq⟩

/-- A single path for all the terminals and every choice of the later common core. -/
def Fan (G : SimpleGraph V) (W X Y : Finset V) (f g : V → ℕ) (B : Finset ℕ)
    (k l : ℕ) : Prop :=
  let T := D W X Y f g B ∅
  ∃ u ∈ common G W X, ∃ v ∈ common G W X, u ∈ T ∧ v ∈ T ∧ f u = k ∧ f v = l ∧
    ∃ p : G.Walk u v, p.IsPath ∧ Odd p.length ∧
      (∀ z ∈ p.support, z ∈ W \ (X ∪ Y) ∧ (f z = k ∨ f z = l) ∧ (z ∈ T ∨ g z ∈ B)) ∧
      ∀ H ⊆ W \ T, rk G (W \ H) ≤ 2 →
        (X ⊆ H ∧ ∀ x ∈ X, Route G (W \ H) x p) ∨
        ∃ z ∈ p.support, z ∈ H ∧ g z ∈ B ∧ ∃ x ∈ X, g x = g z ∧ ¬ G.Adj x z

theorem cliqueFan (t : Frame G W X Y f g P B) (pos : 0 < B.card)
    (ik : k ∈ P \ B) (il : l ∈ P \ B) (ne : k ≠ l) :
    Fan G W X Y f g B k l := by
  have eq : X.card = B.card := by
    rw [← t.tx]
    symm
    apply card_image_of_injOn
    intro x hx y hy a
    by_contra d
    exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw hx,disjoint_left.mp t.dis hx⟩)
      _ (mem_sdiff.mpr ⟨t.xw hy,disjoint_left.mp t.dis hy⟩) (t.cx hx hy d) a
  obtain ⟨w,wx⟩ := card_pos.mp (eq.symm ▸ pos : 0 < X.card)
  have r := cliqueTrim (P := P) t.xw t.cx wx (eq.symm ▸ t.rank)
  obtain ⟨a,ha,b,hb,ea,eb,p,q,e,s⟩ := pairPins r t.hf (by omega)
    (mem_sdiff.mp ik).1 (mem_sdiff.mp il).1 ne
  let T := D W X Y f g B ∅
  have info : ∀ z ∈ p.support, z ∈ W \ (X ∪ Y) ∧ (f z = k ∨ f z = l) ∧
      (z ∈ T ∨ g z ∈ B) := by
    intro z h
    obtain ⟨m,d⟩ := s z h
    have fr : f z ∉ B := d.elim (fun m => m.symm ▸ (mem_sdiff.mp ik).2) (fun m => m.symm ▸ (mem_sdiff.mp il).2)
    have ny : z ∉ Y := fun y => fr (t.ty ▸ mem_image_of_mem _ y)
    obtain ⟨zw,nx⟩ := mem_sdiff.mp m
    refine ⟨mem_sdiff.mpr ⟨zw,fun i => (mem_union.mp i).elim nx ny⟩,d,?_⟩
    by_cases gg : g z ∈ B
    · exact .inr gg
    apply Or.inl
    rw [show T = D W X Y f g B ∅ from rfl,dmem,sdiff_empty]
    exact ⟨zw,nx,ny,fr,gg⟩
  refine ⟨a,ha,b,hb,pinInBox t ha (ea.symm ▸ (mem_sdiff.mp ik).2),
    pinInBox t hb (eb.symm ▸ (mem_sdiff.mp il).2),ea,eb,p,q,e,info,?_⟩
  intro H hw br
  by_cases exit : ∃ z ∈ p.support, z ∈ H
  · obtain ⟨z,j,m⟩ := exit
    have u := (info z j).2.2.resolve_left (mem_sdiff.mp (hw m)).2
    have nz := mem_sdiff.mp (info z j).1
    obtain ⟨x,hx,ex⟩ := mem_image.mp (show g z ∈ X.image g by rw [t.tx];exact u)
    exact .inr ⟨z,j,m,u,x,hx,ex,fun edge =>
      t.hg.2 _ (mem_sdiff.mpr ⟨t.xw hx,disjoint_left.mp t.dis hx⟩)
        _ (mem_sdiff.mpr ⟨nz.1,fun h => nz.2 (mem_union_right _ h)⟩) edge ex⟩
  have sub : ∀ z ∈ p.support, z ∈ W \ H := fun z j =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (info z j).1).1,fun m => exit ⟨z,j,m⟩⟩
  have rr : ∀ x ∈ X, Route G (W \ H) x p := fun x h =>
    ⟨((commonMem G).mp ha).2 x h |>.symm,((commonMem G).mp hb).2 x h |>.symm,q,e,sub⟩
  refine .inl ⟨?_,rr⟩
  intro x h
  by_contra o
  have z : insert x p.support.toFinset ⊆ W \ H :=
    insert_subset (mem_sdiff.mpr ⟨t.xw h,o⟩) (fun _ j => sub _ (List.mem_toFinset.mp j))
  exact absurd ((routeHigh (rr x h)).trans ((rmono G z).trans br)) (by decide)

theorem bothFans (t : Frame G W X Y f g P B) (pos : 0 < B.card)
    (ik : k ∈ P \ B) (il : l ∈ P \ B) (ne : k ≠ l) :
    Fan G W X Y f g B k l ∧ Fan G W Y X g f B k l :=
  ⟨cliqueFan t pos ik il ne,cliqueFan t.swap pos ik il ne⟩

end E628.P84


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


/-- A minimal obstruction to extending a fixed bipartite set. -/
def Bad (G : SimpleGraph V) (F D : Finset V) :=
  3 ≤ rk G (F ∪ D) ∧ ∀ z ∈ D, rk G (F ∪ D.erase z) ≤ 2

def Hit (G : SimpleGraph V) (F A K : Finset V) :=
  ∀ D ⊆ A, Bad G F D → ∃ z ∈ D, z ∈ K

def Small (G : SimpleGraph V) (F A K : Finset V) :=
  K ⊆ A ∧ Hit G F A K ∧ ∀ z ∈ K, ¬ Hit G F A (K.erase z)

def Away (G : SimpleGraph V) (W U H : Finset V) :=
  H ⊆ W \ U ∧ Critical G H 6

structure Setting (G : SimpleGraph V) (W F A : Finset V) : Prop where
  big : rk G W = 8
  fw : F ⊆ W
  aw : A ⊆ W \ F
  base : rk G F ≤ 2
  upper : rk G (W \ F) ≤ 6

theorem awayExists (r : rk G W = 8) (b : rk G U ≤ 2) : ∃ H, Away G W U H := by
  have e := P83.cover (G := G) (show W ⊆ W \ U ∪ U by
    intro x h; simp only [mem_union,mem_sdiff]; tauto)
  exact criticalExists (by omega : 6 ≤ rk G (W \ U))

omit [Fintype V] in
theorem awayLow (n : ¬ Split G W 6 3) (h : Away G W U H) :
    rk G (W \ H) ≤ 2 :=
  Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun k => n ⟨H,h.1.trans sdiff_subset,h.2.1.ge,k⟩))

theorem mandatory (n : ¬ Split G W 6 3) (h : Away G W U H) (uw : U ⊆ W)
    (zw : z ∈ W) (b : 3 ≤ rk G (insert z U)) : z ∈ H := by
  by_contra no
  have s : insert z U ⊆ W \ H := insert_subset (mem_sdiff.mpr ⟨zw,no⟩)
    (fun _ t => mem_sdiff.mpr ⟨uw t,fun a => (mem_sdiff.mp (h.1 a)).2 t⟩)
  exact absurd (b.trans ((rmono G s).trans (awayLow n h))) (by decide)

/-- Exact intersection even for a nonmaximal bipartite base U. -/
theorem intersection (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (uw : U ⊆ W) (low : rk G U ≤ 2) :
    (∀ H, Away G W U H → z ∈ H) ↔ z ∈ W \ U ∧ 3 ≤ rk G (insert z U) := by
  constructor
  · intro all
    obtain ⟨H,h⟩ := awayExists r low
    refine ⟨h.1 (all H h),?_⟩
    by_contra! lo
    obtain ⟨M,m⟩ := awayExists r (Nat.le_of_lt_succ lo)
    have s := sdiff_subset_sdiff_right W (subset_insert z U)
    exact (mem_sdiff.mp (m.1 (all M ⟨m.1.trans s,m.2⟩))).2 (mem_insert_self _ _)
  exact fun ⟨w,b⟩ _ h => mandatory n h uw (mem_sdiff.mp w).1 b

omit [Fintype V] in
theorem extractBad (b : 3 ≤ rk G (F ∪ A)) : ∃ D ⊆ A, Bad G F D := by
  classical
  let t := A.powerset.filter fun D => 3 ≤ rk G (F ∪ D)
  obtain ⟨D,d,m⟩ := exists_min_image t Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),b⟩⟩
  have s := mem_powerset.mp (mem_filter.mp d).1
  refine ⟨D,s,(mem_filter.mp d).2,fun z h => ?_⟩
  by_contra! no
  exact (card_lt_card (erase_ssubset h)).not_ge (m _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset z D).trans s),no⟩))

theorem hitIff : Hit G F A K ↔ rk G (F ∪ (A \ K)) ≤ 2 := by
  constructor
  · intro h
    by_contra! no
    obtain ⟨D,d,b⟩ := extractBad no
    obtain ⟨z,i,j⟩ := h D (d.trans sdiff_subset) b
    exact (mem_sdiff.mp (d i)).2 j
  intro lo D s d
  by_contra! no
  have j : D ⊆ A \ K := fun _ i => mem_sdiff.mpr ⟨s i,no _ i⟩
  exact absurd (d.1.trans ((rmono G (union_subset_union (Subset.refl F) j)).trans lo))
    (by decide)

theorem dual (t : Setting G W F A) (n : ¬ Split G W 6 3) :
    Hit G F A K ↔ rk G (W \ (F ∪ (A \ K))) = 6 := by
  have d := union_subset t.fw (sdiff_subset.trans (t.aw.trans sdiff_subset) :
    A \ K ⊆ W)
  rw [hitIff]
  have e := runion G (F ∪ (A \ K)) (W \ (F ∪ (A \ K)))
  rw [union_sdiff_of_subset d,t.big] at e
  have ub := (rmono G (sdiff_subset_sdiff_right W (subset_union_left (s₁ := F)
    (s₂ := A \ K)))).trans t.upper
  constructor
  · omega
  intro hi
  by_contra! lo
  exact (lowOutside G n d lo).ne hi

omit [Fintype V] in
theorem privateSet (q : Small G F A K) (j : z ∈ K) :
    ∃ D ⊆ A, Bad G F D ∧ z ∈ D ∧ ∀ u ∈ D, u ∈ K → u = z := by
  obtain ⟨D,d,r,m⟩ := show ∃ D ⊆ A, Bad G F D ∧ ∀ u ∈ D, u ∉ K.erase z from by
    simpa [Hit] using q.2.2 z j
  have only : ∀ u ∈ D, u ∈ K → u = z := fun u h k =>
    Classical.byContradiction fun ne => m _ h (mem_erase.mpr ⟨ne,k⟩)
  obtain ⟨u,h,k⟩ := q.2.1 D d r
  exact ⟨D,d,r,only u h k ▸ h,only⟩

theorem traceExact (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (q : Small G F A K) (h : Away G W (F ∪ (A \ K)) H) : H ∩ A = K := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    by_contra no
    exact (mem_sdiff.mp (h.1 a)).2 (mem_union_right _ (mem_sdiff.mpr ⟨b,no⟩))
  intro z j
  obtain ⟨D,da,d,_,only⟩ := privateSet q j
  refine mem_inter.mpr ⟨?_,q.1 j⟩
  have sub : F ∪ D ⊆ insert z (F ∪ (A \ K)) := by
    intro x k
    rcases mem_union.mp k with l|l
    · exact mem_insert_of_mem (mem_union_left _ l)
    by_cases p : x ∈ K
    · exact mem_insert.mpr (.inl (only _ l p))
    exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨da l,p⟩))
  exact mandatory n h (union_subset t.fw (sdiff_subset.trans (t.aw.trans sdiff_subset)))
    (mem_sdiff.mp (t.aw (q.1 j))).1 (d.1.trans (rmono G sub))

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


omit [Fintype V] in
theorem reduceHit (s : S ⊆ A) (h : Hit G F A S) : ∃ K ⊆ S, Small G F A K := by
  classical
  let M := S.powerset.filter (Hit G F A)
  obtain ⟨K,k,m⟩ := exists_min_image M Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  have r := mem_powerset.mp (mem_filter.mp k).1
  refine ⟨K,r,r.trans s,(mem_filter.mp k).2,fun z j p => ?_⟩
  exact (card_lt_card (erase_ssubset j)).not_ge (m _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset z K).trans r),p⟩))

theorem reversePrivate (d : Bad G F D) (da : D ⊆ A) (j : z ∈ D) :
    ∃ K, Small G F A K ∧ K ∩ D = {z} := by
  let S := A \ D.erase z
  have h : Hit G F A S := hitIff.mpr (by
    dsimp [S]; rw [Finset.sdiff_sdiff_eq_self ((erase_subset z D).trans da)];exact d.2 z j)
  obtain ⟨K,k,q⟩ := reduceHit sdiff_subset h
  obtain ⟨v,i,l⟩ := q.2.1 _ da d
  have e (u) (a : u ∈ K) (b : u ∈ D) : u = z :=
    Classical.byContradiction fun p => (mem_sdiff.mp (k a)).2 (mem_erase.mpr ⟨p,b⟩)
  refine ⟨K,q,Subset.antisymm (fun u r => mem_singleton.mpr
    (e _ (mem_inter.mp r).1 (mem_inter.mp r).2)) (singleton_subset_iff.mpr ?_)⟩
  exact e v l i ▸ mem_inter.mpr ⟨l,i⟩

theorem traceHit (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (h : Away G W F H) : Hit G F A (H ∩ A) := by
  apply hitIff.mpr
  refine (rmono G ?_).trans (awayLow n h)
  intro x hx
  rcases mem_union.mp hx with a|a
  · exact mem_sdiff.mpr ⟨t.fw a,fun m => (mem_sdiff.mp (h.1 m)).2 a⟩
  obtain ⟨j,k⟩ := mem_sdiff.mp a
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp (t.aw j)).1,fun m => k (mem_inter.mpr ⟨m,j⟩)⟩

theorem realize (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (q : Small G F A K) : ∃ H, Away G W F H ∧ H ∩ A = K := by
  obtain ⟨H,h⟩ := awayExists t.big (hitIff.mp q.2.1)
  exact ⟨H,⟨h.1.trans (sdiff_subset_sdiff_right _ subset_union_left),h.2⟩,traceExact t n q h⟩

def Best (G : SimpleGraph V) (F A Q K : Finset V) : Prop :=
  Small G F A K ∧
  (∀ S, Hit G F (A ∩ Q) S → (K ∩ Q).card ≤ (S ∩ (A ∩ Q)).card) ∧
  ∀ S ⊆ A, Hit G F A S → (S ∩ Q).card = (K ∩ Q).card → K.card ≤ S.card

omit [Fintype V] in
theorem restrictHit (h : Hit G F A K) (Q : Finset V) : Hit G F (A ∩ Q) (K ∩ Q) := by
  intro D d b
  obtain ⟨u,i,j⟩ := h D (d.trans inter_subset_left) b
  exact ⟨u,i,mem_inter.mpr ⟨j,(mem_inter.mp (d i)).2⟩⟩

theorem chooseBest (t : Setting G W F A) (Q : Finset V) : ∃ K, Best G F A Q K := by
  classical
  let M := A.powerset.filter (Hit G F A)
  have ha : Hit G F A A := hitIff.mpr (by simpa using t.base)
  obtain ⟨L,l,m⟩ := exists_min_image M (fun S => (S ∩ Q).card)
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha⟩⟩
  obtain ⟨K,k,p⟩ := exists_min_image (M.filter fun S => (S ∩ Q).card = (L ∩ Q).card)
    Finset.card ⟨L,mem_filter.mpr ⟨l,rfl⟩⟩
  obtain ⟨r,e⟩ := mem_filter.mp k
  have ks := mem_powerset.mp (mem_filter.mp r).1
  have aux (S) (s : S ⊆ A) (b : Hit G F A S) (j : (S ∩ Q).card ≤ (K ∩ Q).card) :
      K.card ≤ S.card := by
    have a : S ∈ M := mem_filter.mpr ⟨mem_powerset.mpr s,b⟩
    exact p _ (mem_filter.mpr ⟨a,le_antisymm (j.trans e.le) (m S a)⟩)
  refine ⟨K,⟨ks,(mem_filter.mp r).2,fun z j h => ?_⟩,?_,fun S s b j => aux S s b j.le⟩
  · exact (card_lt_card (erase_ssubset j)).not_ge (aux _
      ((erase_subset _ _).trans ks) h (card_le_card (inter_subset_inter
        (erase_subset _ _) (Subset.refl _))))
  intro S s
  let U := (A \ Q) ∪ (S ∩ (A ∩ Q))
  have ua : U ⊆ A := union_subset sdiff_subset (inter_subset_right.trans inter_subset_left)
  have b : Hit G F A U := by
    intro D d w
    by_cases h : D ⊆ Q
    · have c := subset_inter d h
      obtain ⟨x,i,j⟩ := s _ c w
      exact ⟨x,i,mem_union_right _ (mem_inter.mpr ⟨j,c i⟩)⟩
    obtain ⟨x,i,j⟩ := not_subset.mp h
    exact ⟨x,i,mem_union_left _ (mem_sdiff.mpr ⟨d i,j⟩)⟩
  rw [e]
  apply (m U (mem_filter.mpr ⟨mem_powerset.mpr ua,b⟩)).trans
  apply card_le_card
  intro x hx
  simp only [U,mem_inter,mem_union,mem_sdiff] at *
  tauto

omit [Fintype V] in
theorem onPath (q : Best G F A Q K) : Small G F (A ∩ Q) (K ∩ Q) := by
  have s := inter_subset_inter q.1.1 (Subset.refl Q)
  refine ⟨s,restrictHit q.1.2.1 Q,fun z i h => ?_⟩
  exact (card_lt_card (erase_ssubset i)).not_ge
    ((q.2.1 _ h).trans (card_le_card inter_subset_left))

theorem emptyIff (q : Best G F A Q K) (j : Q ⊆ F ∪ A) :
    K ∩ Q = ∅ ↔ rk G (F ∪ Q) ≤ 2 := by
  have e : F ∪ Q = F ∪ (A ∩ Q) := by
    ext x
    have := @j x
    simp only [mem_union,mem_inter] at *
    tauto
  rw [e]
  constructor
  · intro h
    simpa [h] using hitIff.mp (onPath q).2.1
  intro b
  have r : Hit G F (A ∩ Q) ∅ := hitIff.mpr (by simpa using b)
  simpa using q.2.1 _ r

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


open OMA.R_Erdos628_erdos_628_R2_H2_R1

theorem fullCritical {a : ℕ} (c : Critical G O a) (s : U ⊆ O) (b : a ≤ rk G U) :
    O ⊆ U := by
  intro x h
  by_contra j
  have i : U ⊆ O.erase x := fun _ k => mem_erase.mpr ⟨fun e => j (e ▸ k),s k⟩
  exact (c.2 x h).not_ge (b.trans (rmono G i))

theorem sidesOf (ht : z ∈ R) (costR : rk G R ≤ 2) : ∃ S, Side G R S := by
  obtain ⟨k,hk,_⟩ := normalTwo ht costR
  let S := R.filter fun u => k u = false
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro a h b j e
    exact hk a (mem_filter.mp h).1 b (mem_filter.mp j).1 e
      ((mem_filter.mp h).2.trans (mem_filter.mp j).2.symm)
  intro a h b j e
  have l (x) (m : x ∈ R \ S) : k x ≠ false :=
    fun u => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,u⟩)
  exact hk a (mem_sdiff.mp h).1 b (mem_sdiff.mp j).1 e
    (boolEq _ _ _ (l a h).symm (l b j).symm)

theorem cycleOf (c : Critical G O 3) (j : z ∈ O) :
    ∃ x y, ∃ p : G.Walk x y, Route G (O.erase z) z p ∧
      p.support.toFinset = O.erase z ∧ ∀ u ∈ O.erase z, Inside G (O.erase z) x u := by
  have r := rankSmall G _ (color_minimum G) O
  change rk G O ≤ O.card at r
  rw [c.1] at r
  have o := card_erase_add_one j
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (O.erase z).card by omega)
  obtain ⟨S,s⟩ := sidesOf hv (Nat.le_of_lt_succ (c.2 z j))
  obtain ⟨x,y,p,q,m⟩ := routeOfHigh s (show O ⊆ insert z (O.erase z) by
    rw [insert_erase j]) c.1.ge
  have sub : p.support.toFinset ⊆ O.erase z :=
    fun _ h => q.2.2.2.2 _ (List.mem_toFinset.mp h)
  have l := fullCritical c (insert_subset j (sub.trans (erase_subset _ _))) (routeHigh q)
  have e : p.support.toFinset = O.erase z := Subset.antisymm sub fun u h =>
    (mem_insert.mp (l (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  refine ⟨x,y,p,q,e,fun u h => ?_⟩
  exact walkProp (Inside G (O.erase z) x) p (here (q.2.2.2.2 _ p.start_mem_support))
    (fun _ _ _ b a k => stepIn k a (q.2.2.2.2 _ b)) u (List.mem_toFinset.mp (e.symm ▸ h))

theorem allObstructions (d : Bad G F D) (s : O ⊆ F ∪ D) (b : 3 ≤ rk G O) : D ⊆ O := by
  intro x h
  by_contra j
  have u : O ⊆ F ∪ D.erase x := by
    intro y k
    exact (mem_union.mp (s k)).elim (mem_union_left _) fun i =>
      mem_union_right _ (mem_erase.mpr ⟨fun e => j (e ▸ k),i⟩)
  exact absurd (b.trans ((rmono G u).trans (d.2 x h))) (by decide)

theorem exteriorCost (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (ow : O ⊆ W) (b : rk G O = 3) : rk G (W \ O) = 5 := by
  have l := lowOutside G n ow b.ge
  have t := runion G O (W \ O)
  rw [union_sdiff_of_subset ow] at t
  omega

theorem obstructionCost (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (s : D ⊆ A) (d : Bad G F D) : rk G (F ∪ D) = 3 ∧ rk G (W \ (F ∪ D)) = 5 := by
  have pos : D.Nonempty := by
    by_contra! e
    have k := d.1
    rw [e,union_empty] at k
    exact absurd (k.trans t.base) (by decide)
  obtain ⟨z,j⟩ := pos
  have a := P83.cover (G := G) (show F ∪ D ⊆ F ∪ D.erase z ∪ {z} by
    intro x h; simp only [mem_union,mem_erase,mem_singleton] at *;tauto)
  have k := stableLow G (show Stable G {z} by simp [Stable])
  have e := d.2 z j
  have b := le_antisymm (by omega) d.1
  exact ⟨b,exteriorCost t.big n (union_subset t.fw (s.trans (t.aw.trans sdiff_subset))) b⟩

theorem compatible (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (s : D ⊆ A) (d : Bad G F D) (j : z ∈ D) :
    Away G W (F ∪ D.erase z) H ↔ Away G W F H ∧ H ∩ D = {z} := by
  constructor
  · intro h
    have i : F ∪ D ⊆ insert z (F ∪ D.erase z) := by
      intro x hx;simp only [mem_union,mem_insert,mem_erase] at *;tauto
    have zw := (mem_sdiff.mp (t.aw (s j))).1
    have a := mandatory n h (union_subset t.fw ((erase_subset _ _).trans
      (s.trans (t.aw.trans sdiff_subset)))) zw (d.1.trans (rmono G i))
    refine ⟨⟨h.1.trans (sdiff_subset_sdiff_right _ subset_union_left),h.2⟩,
      Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨a,j⟩))⟩
    intro u b
    obtain ⟨v,k⟩ := mem_inter.mp b
    exact mem_singleton.mpr (Classical.byContradiction (fun l =>
      (mem_sdiff.mp (h.1 v)).2 (mem_union_right _ (mem_erase.mpr ⟨l,k⟩))))
  rintro ⟨h,e⟩
  refine ⟨fun x l => ?_,h.2⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp (h.1 l)
  exact mem_sdiff.mpr ⟨a,fun k => (mem_union.mp k).elim b fun v =>
    (mem_erase.mp v).1 (mem_singleton.mp (e ▸ mem_inter.mpr ⟨l,(mem_erase.mp v).2⟩ :
      x ∈ ({z} : Finset V)))⟩

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


noncomputable def witnesses (G : SimpleGraph V) (W O : Finset V) (z : V) :=
  pins G (nb G (W \ O) z) O z

theorem forced (n : ¬ Split G W 6 3) (ow : O ⊆ W) (h : Away G W (O.erase z) H) :
    witnesses G W O z ⊆ H.erase z := by
  intro u j
  obtain ⟨a,b⟩ := pinMem.mp j
  obtain ⟨w,e⟩ := (nbMem G).mp a
  exact mem_erase.mpr ⟨e.ne.symm,mandatory n h ((erase_subset _ _).trans ow)
    (mem_sdiff.mp w).1 b⟩

theorem allFive (r : rk G W = 8) (n : ¬ Split G W 6 3)
    (ow : O ⊆ W) (c : Critical G O 3) :
    ∃ f P, Paint G (W \ O) f P ∧ P.card = 5 ∧ ∀ z ∈ O,
      (∀ H, Away G W (O.erase z) H → witnesses G W O z ⊆ H.erase z) ∧
      (∀ i ∈ P, ∃ u ∈ witnesses G W O z, f u = i ∧ FixedAt G (W \ O) f P u) ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j →
        ∃ x ∈ witnesses G W O z, ∃ y ∈ witnesses G W O z, f x = i ∧ f y = j ∧
          ∃ d : G.Walk x y, d.IsPath ∧ Odd d.length ∧
            ∀ u ∈ d.support, u ∈ W \ O ∧ (f u = i ∨ f u = j)) := by
  obtain ⟨f,hf,s⟩ := (color_minimum G (W \ O)).1
  let P := (W \ O).image f
  have sz : P.card = 5 := s.trans (exteriorCost r n ow c.1)
  have p : Paint G (W \ O) f P := ⟨fun _ h => mem_image_of_mem _ h,hf⟩
  have a : 6+3 = rk G W+1 := by omega
  refine ⟨f,P,p,sz,fun z l => ⟨fun _ h => forced n ow h,?_⟩⟩
  obtain ⟨x,y,q,b,_,k⟩ := cycleOf c l
  have j := b.2.2.2.2 _ q.start_mem_support
  constructor
  · intro i hi
    obtain ⟨u,w,e,m,t,d⟩ := pinnedOne a l p (by omega) hi j k (Nat.le_of_lt_succ (c.2 z l))
    exact ⟨u,pinMem.mpr ⟨(nbMem G).mpr ⟨w,e⟩,d⟩,m,t⟩
  have mi : P83.Minimal G O {z} O 3 :=
    ⟨Subset.refl _,c.1.ge,fun _ s' h _ => inter_subset_inter (fullCritical c s' h) (Subset.refl _)⟩
  have v := projectedRank a mi (by simp [Stable]) (mem_inter.mpr ⟨l,mem_singleton_self _⟩)
    j k c.1
  exact fun _ i _ i' ne => pairPins v p (by omega) i i' ne

theorem shared (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (s : D ⊆ A) (d : Bad G F D) (o : O ⊆ F ∪ D) (c : Critical G O 3)
    (j : z ∈ D) (h : Away G W F H) (e : H ∩ D = {z}) :
    witnesses G W O z ⊆ H.erase z ∧ H.erase z ⊆ W \ (F ∪ D) ∧ W \ (F ∪ D) ⊆ W \ O := by
  have l := (compatible t n s d j).mpr ⟨h,e⟩
  have u : O.erase z ⊆ F ∪ D.erase z := by
    intro x hx
    obtain ⟨a,b⟩ := mem_erase.mp hx
    exact (mem_union.mp (o b)).elim (mem_union_left _) fun k =>
      mem_union_right _ (mem_erase.mpr ⟨a,k⟩)
  have w := union_subset t.fw (s.trans (t.aw.trans sdiff_subset))
  have _ := allObstructions d o c.1.ge j
  refine ⟨forced n (o.trans w) ⟨l.1.trans (sdiff_subset_sdiff_right _ u),h.2⟩,
    ?_,sdiff_subset_sdiff_right _ o⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_erase.mp hx
  obtain ⟨m,k⟩ := mem_sdiff.mp (l.1 b)
  exact mem_sdiff.mpr ⟨m,fun r => k ((mem_union.mp r).elim (mem_union_left _)
    fun i => mem_union_right _ (mem_erase.mpr ⟨a,i⟩))⟩

/-- Every separator of a prescribed pair of colours forces a new odd obstruction. -/
theorem separator (r : rk G W = 8) (uw : U ⊆ W) (u : rk G U ≤ 2)
    (zw : z ∈ W) (b : 3 ≤ rk G (insert z U))
    (p : Paint G (W \ insert z U) f P) (sz : P.card = 5)
    (hi : i ∈ P) (hj : j ∈ P) (ne : i ≠ j) (s : S ⊆ W \ insert z U)
    (no : ∀ x y, G.Adj z x → G.Adj z y → f x = i → f y = j →
      ∀ d : G.Walk x y, d.IsPath → Odd d.length →
      (∀ v ∈ d.support, v ∈ W \ insert z U ∧ (f v = i ∨ f v = j)) →
        ∃ v ∈ d.support, v ∈ S)
    (n : ¬ Split G W 6 3) : ∃ D ⊆ S, Bad G U D := by
  apply extractBad
  by_contra! lo
  obtain ⟨H,h⟩ := awayExists r (Nat.le_of_lt_succ lo)
  have jz := mandatory n (U := U) (H := H)
    ⟨h.1.trans (sdiff_subset_sdiff_right _ subset_union_left),h.2⟩ uw zw b
  have sub : H.erase z ⊆ W \ insert z U := by
    intro v k
    obtain ⟨a,l⟩ := mem_erase.mp k
    obtain ⟨m,o⟩ := mem_sdiff.mp (h.1 l)
    exact mem_sdiff.mpr ⟨m,fun e => (mem_insert.mp e).elim a fun t => o (mem_union_left _ t)⟩
  have g : Paint G (H.erase z) f P :=
    ⟨fun _ l => p.1 _ (sub l),fun _ l _ k => p.2 _ (sub l) _ (sub k)⟩
  have a : P.card < rk G (insert z (H.erase z)) := by rw [insert_erase jz,h.2.1,sz];decide
  obtain ⟨x,y,j₁,j₂,hx,hy,d,t,k,m⟩ := linkedPath g.2 ne (noCut g hi hj a)
  obtain ⟨v,l,vS⟩ := no x y j₁ j₂ hx hy d t k fun v l => ⟨sub (m v l).1,(m v l).2⟩
  have vs := s vS
  have _ := u
  exact (mem_sdiff.mp (h.1 (mem_of_mem_erase (m v l).1))).2 (mem_union_right _ vS)

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


open OMA.R_Erdos628_erdos_628_R2_H2_R1
def free (W X : Finset V) (f : V → ℕ) (P B : Finset ℕ) := strip W X f (P \ B)

omit [Fintype V] in
theorem sizeX (t : Frame G W X Y f g P B) : X.card = B.card := by
  rw [← t.tx]
  symm
  apply card_image_of_injOn
  intro x hx y hy a
  by_contra d
  exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw hx,disjoint_left.mp t.dis hx⟩)
    _ (mem_sdiff.mpr ⟨t.xw hy,disjoint_left.mp t.dis hy⟩) (t.cx hx hy d) a

omit [Fintype V] in
theorem supportB (t : Frame G W X Y f g P B) (s : H ⊆ W \ free W X f P B) :
    Paint G (H \ X) f B := by
  have j : H \ X ⊆ W \ X := sdiff_subset_sdiff (s.trans sdiff_subset) (Subset.refl _)
  refine ⟨fun z h => ?_,fun _ a _ b => t.hf.2 _ (j a) _ (j b)⟩
  by_contra n
  exact (mem_sdiff.mp (s (mem_sdiff.mp h).1)).2 (mem_filter.mpr
    ⟨j h,mem_sdiff.mpr ⟨t.hf.1 _ (j h),n⟩⟩)

theorem frameSetting (t : Frame G W X Y f g P B) (p : P.card = 5) (b : B.card = 3) :
    Setting G W (free W X f P B) (free W Y g P B \ free W X f P B) := by
  have sz := card_sdiff_add_card_eq_card t.bp
  have s : free W X f P B ⊆ W := (filter_subset _ _).trans sdiff_subset
  have j : free W Y g P B ⊆ W := (filter_subset _ _).trans sdiff_subset
  refine ⟨by rw [t.rank,p,b],s,sdiff_subset_sdiff j (Subset.refl _),
    (stripCost t.hf _).trans (by omega),?_⟩
  let M := W \ free W X f P B
  have a := P83.cost (supportB t (Subset.refl M))
  have e := P83.cover (G := G) (show M ⊆ M \ X ∪ X by
    intro x h; simp only [mem_union,mem_sdiff];tauto)
  rw [clRank G t.cx,sizeX t] at e
  change rk G M ≤ 6
  omega

theorem containsX (t : Frame G W X Y f g P B) (b : B.card = 3)
    (h : Away G W (free W X f P B) H) : X ⊆ H := by
  have a := P83.cost (supportB t h.1)
  intro x j
  by_contra k
  have e := P83.cover (G := G) (show H ⊆ H \ X ∪ X.erase x by
    intro y l; by_cases m : y ∈ X
    · exact mem_union_right _ (mem_erase.mpr ⟨fun w => k (w ▸ l),m⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨l,m⟩))
  have c := rankSmall G _ (color_minimum G) (X.erase x)
  change rk G (X.erase x) ≤ (X.erase x).card at c
  have q := card_erase_add_one j
  rw [sizeX t] at q
  rw [h.2.1] at e
  omega

theorem commonFree (t : Frame G W X Y f g P B) :
    common G W X ⊆ free W Y g P B := by
  intro z h
  obtain ⟨a,d⟩ := (commonMem G).mp h
  have nz : z ∉ Y := by
    intro k
    have i : f z ∈ B := t.ty ▸ mem_image_of_mem _ k
    rw [← t.tx] at i
    obtain ⟨x,j,m⟩ := mem_image.mp i
    exact t.cross x j z k (d x j).symm m
  have r := mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,nz⟩
  refine mem_filter.mpr ⟨r,mem_sdiff.mpr ⟨t.hg.1 _ r,?_⟩⟩
  intro i
  rw [← t.tx] at i
  obtain ⟨x,j,m⟩ := mem_image.mp i
  exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw j,disjoint_left.mp t.dis j⟩) _ r (d x j).symm m

theorem corePaths (t : Frame G W X Y f g P B) (b : B.card = 3)
    (h : Away G W (free W X f P B) H) (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) :
    ∃ x ∈ common G H X, ∃ y ∈ common G H X, f x = i ∧ f y = j ∧
      ∃ q : G.Walk x y, q.IsPath ∧ Odd q.length ∧
      ∀ u ∈ q.support, u ∈ H \ X ∧ (f u = i ∨ f u = j) := by
  have sz := sizeX t
  obtain ⟨v,a⟩ := card_pos.mp (show 0 < X.card by omega)
  have e := cliqueTrim (P := B) (containsX t b h) t.cx a (by rw [h.2.1,sz,b])
  exact pairPins e (supportB t h.1) (by omega) hi hj ne

noncomputable def row (G : SimpleGraph V) (W X : Finset V) (f : V → ℕ) (i : ℕ) :=
  (common G W X).filter fun u => f u = i

theorem coreRow (t : Frame G W X Y f g P B) (b : B.card = 3)
    (h : Away G W (free W X f P B) H) (hi : i ∈ B) :
    ∃ z ∈ row G W X f i, z ∈ H := by
  obtain ⟨j,a⟩ := card_pos.mp (show 0 < (B.erase i).card by
    have := card_erase_add_one hi;omega)
  obtain ⟨k,l⟩ := mem_erase.mp a
  obtain ⟨z,u,_,_,e,_⟩ := corePaths t b h hi l k.symm
  obtain ⟨v,w⟩ := (commonMem G).mp u
  have m := (mem_sdiff.mp v).1
  exact ⟨z,mem_filter.mpr ⟨(commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (h.1 m)).1,(mem_sdiff.mp v).2⟩,w⟩,e⟩,m⟩

theorem rowObstruction (t : Frame G W X Y f g P B) (p : P.card = 5) (b : B.card = 3)
    (hi : i ∈ B) :
    row G W X f i ⊆ free W Y g P B \ free W X f P B ∧
    rk G (free W X f P B ∪ row G W X f i) = 3 ∧
    ∃ L ⊆ row G W X f i, Bad G (free W X f P B) L := by
  have e := frameSetting t p b
  let S := row G W X f i
  have low : Stable G S := fun x a y k d =>
    t.hf.2 _ ((commonMem G).mp (mem_filter.mp a).1).1 _
      ((commonMem G).mp (mem_filter.mp k).1).1 d
      ((mem_filter.mp a).2.trans (mem_filter.mp k).2.symm)
  have m := (runion G (free W X f P B) S).trans
    (Nat.add_le_add e.base (stableLow G low))
  have l : 3 ≤ rk G (free W X f P B ∪ S) := by
    by_contra! no
    obtain ⟨H,h⟩ := awayExists e.big (Nat.le_of_lt_succ no)
    obtain ⟨z,u,j⟩ := coreRow t b ⟨h.1.trans (sdiff_subset_sdiff_right _ subset_union_left),
      h.2⟩ hi
    exact (mem_sdiff.mp (h.1 j)).2 (mem_union_right _ u)
  refine ⟨?_,le_antisymm m l,extractBad l⟩
  intro z a
  obtain ⟨k,j⟩ := mem_filter.mp a
  exact mem_sdiff.mpr ⟨commonFree t k,fun r =>
    (mem_sdiff.mp (mem_filter.mp r).2).2 (j.symm ▸ hi)⟩

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


theorem externalRegions (t : Frame G W X Y f g P B) (p : P.card = 5) (b : B.card = 3)
    (n : ¬ Split G W 6 3) (h : Away G W (free W X f P B) H) :
    X ⊆ H ∧ rk G (W \ H) = 2 ∧
    ∀ i ∈ B, ∃ L ⊆ Z W X Y f g B {i}, Critical G L 4 ∧
      (∀ x ∈ X, g x = i → x ∈ L) ∧ (∀ y ∈ Y, f y = i → y ∈ L) ∧
      rk G (L ∩ H) = 2 ∧ rk G (L \ H) = 2 := by
  have sz : (P \ B).card = 2 := by have := card_sdiff_add_card_eq_card t.bp;omega
  have sub : P83.D W X Y f g B ∅ ⊆ free W X f P B := by
    intro x j
    obtain ⟨m,u,_,i,_⟩ := dmem.mp j
    rw [sdiff_empty] at i
    have a := mem_sdiff.mpr ⟨m,u⟩
    exact mem_filter.mpr ⟨a,mem_sdiff.mpr ⟨t.hf.1 _ a,i⟩⟩
  have v := h.1.trans (sdiff_subset_sdiff_right _ sub)
  have u := runion G H (W \ H)
  rw [union_sdiff_of_subset (h.1.trans sdiff_subset),t.rank,h.2.1] at u
  refine ⟨containsX t b h,le_antisymm (awayLow n h) (by omega),fun i j => ?_⟩
  have r := (t.ranks (Subset.refl B) (singleton_subset_iff.mpr j)).2
  rw [card_singleton,sz] at r
  obtain ⟨L,l,c⟩ := criticalExists r.ge
  have eq : rk G L = (P \ B).card + 2 := by rw [sz,c.1]
  obtain ⟨_,a,k⟩ := t.commonCore (Subset.refl B) (singleton_subset_iff.mpr j)
    (by omega) n v h.2.1.ge l (by rw [card_singleton,sz,c.1])
  exact ⟨L,l,c,fun _ x y => t.term (Subset.refl _) j x y l eq,
    fun _ x y => t.swap.term (Subset.refl _) j x y (by rw [zswap];exact l) eq,
    by simpa using a,by omega⟩

theorem asymmetric (t : Frame G W X Y f g P B) (b : B.card = 3)
    (h : Away G W (free W X f P B) H) (y : Y ⊆ H) :
    common G H Y = ∅ ∧ 4 ≤ rk G (H \ Y) := by
  have e : common G H Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x k
    obtain ⟨m,u⟩ := (commonMem G).mp k
    obtain ⟨a,i⟩ := mem_sdiff.mp (h.1 (mem_sdiff.mp m).1)
    exact i (commonFree t.swap ((commonMem G).mpr
      ⟨mem_sdiff.mpr ⟨a,(mem_sdiff.mp m).2⟩,u⟩))
  refine ⟨e,?_⟩
  by_contra! lo
  have v := E628.Escape.faceDegree G (by rw [h.2.1]) (by decide) y t.cy
    ((sizeX t.swap).trans b) lo
  rw [e,card_empty] at v
  omega

theorem noEntry (t : Frame G W X Y f g P B) (b : B.card = 3) (n : ¬ Split G W 6 3)
    (h : Away G W (free W X f P B) H)
    (q : Q ⊆ free W Y g P B) (trace : H ∩ (free W Y g P B \ free W X f P B) = K)
    (m : K ∩ Q = ∅) (routes : ∀ y ∈ Y, 3 ≤ rk G (insert y Q)) :
    X ∪ Y ⊆ H ∧ 4 ≤ rk G (H \ Y) := by
  have s : Q ⊆ W \ H := by
    intro x j
    have a := q j
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp a).1).1,fun u => ?_⟩
    have k : x ∈ K := by
      rw [← trace]
      exact mem_inter.mpr ⟨u,mem_sdiff.mpr ⟨a,(mem_sdiff.mp (h.1 u)).2⟩⟩
    exact (notMem_empty x) (m ▸ mem_inter.mpr ⟨k,j⟩)
  have yh : Y ⊆ H := by
    intro y l
    by_contra v
    have g' := insert_subset (mem_sdiff.mpr ⟨t.yw l,v⟩) s
    exact absurd ((routes y l).trans ((rmono G g').trans (awayLow n h))) (by decide)
  exact ⟨union_subset (containsX t b h) yh,(asymmetric t b h yh).2⟩

theorem localTrace (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (q : Best G F A Q K) (s : Q ⊆ F ∪ A)
    (h : Away G W F H) (e : H ∩ A = K) (j : z ∈ K ∩ Q) :
    rk G (F ∪ (Q \ K)) ≤ 2 ∧ 3 ≤ rk G (insert z (F ∪ (Q \ K))) ∧
    ∃ D ⊆ A ∩ Q, Bad G F D ∧ H ∩ D = {z} ∧
      ∀ O ⊆ F ∪ D, Critical G O 3 → witnesses G W O z ∩ Q ⊆ (K ∩ Q).erase z := by
  obtain ⟨D,d,b,l,o⟩ := privateSet (onPath q) j
  have a : H ∩ D = {z} := by
    apply Subset.antisymm
    · intro x u
      obtain ⟨v,w⟩ := mem_inter.mp u
      obtain ⟨r,m⟩ := mem_inter.mp (d w)
      have k : x ∈ K := by rw [← e]; exact mem_inter.mpr ⟨v,r⟩
      exact mem_singleton.mpr (o _ w (mem_inter.mpr ⟨k,m⟩))
    exact singleton_subset_iff.mpr (mem_inter.mpr
      ⟨(mem_inter.mp (show z ∈ H ∩ A by rw [e];exact (mem_inter.mp j).1)).1,l⟩)
  have r : F ∪ (Q \ K) ⊆ F ∪ (A \ K) := by
    intro x v
    rcases mem_union.mp v with m|m
    · exact mem_union_left _ m
    exact (mem_union.mp (s (mem_sdiff.mp m).1)).elim (mem_union_left _)
      fun w => mem_union_right _ (mem_sdiff.mpr ⟨w,(mem_sdiff.mp m).2⟩)
  have w : F ∪ D ⊆ insert z (F ∪ (Q \ K)) := by
    intro x v
    rcases mem_union.mp v with m|m
    · exact mem_insert_of_mem (mem_union_left _ m)
    have k := (mem_inter.mp (d m)).2
    by_cases u : x ∈ K
    · exact mem_insert.mpr (.inl (o _ m (mem_inter.mpr ⟨u,k⟩)))
    exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨k,u⟩))
  refine ⟨(rmono G r).trans (hitIff.mp q.1.2.1),b.1.trans (rmono G w),D,d,b,a,?_⟩
  intro O sub c x v
  obtain ⟨k,m⟩ := mem_inter.mp v
  obtain ⟨u,y⟩ := mem_erase.mp ((shared t n (d.trans inter_subset_left) b sub c l h a).1 k)
  have i := (mem_sdiff.mp (h.1 y)).2
  have ax := (mem_union.mp (s m)).resolve_left i
  rw [← e]
  exact mem_erase.mpr ⟨u,mem_inter.mpr ⟨mem_inter.mpr ⟨y,ax⟩,m⟩⟩

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


noncomputable def compulsory (G : SimpleGraph V) (W U : Finset V) : Finset V := by
  classical
  exact (W \ U).filter fun u => 3 ≤ rk G (insert u U)

/-- All neighbours counted here are mandatory for every admissible core. -/
theorem localCut (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (q : Best G F A Q K) (s : Q ⊆ F ∪ A) (j : z ∈ K ∩ Q) :
    let U := F ∪ (Q \ K)
    let T := nb G (compulsory G W U) z
    5 ≤ T.card ∧ T ∩ Q ⊆ nb G ((K ∩ Q).erase z) z ∧
      5 ≤ (T \ Q).card + (nb G ((K ∩ Q).erase z) z).card := by
  classical
  intro U T
  obtain ⟨H,h,e⟩ := realize t n q.1
  obtain ⟨_,a,D,d,r,c,_⟩ := localTrace t n q s h e j
  obtain ⟨O,o,l⟩ := criticalExists r.1
  have w := o.trans (union_subset t.fw (d.trans (inter_subset_left.trans
    (t.aw.trans sdiff_subset))))
  have u : O.erase z ⊆ U := by
    intro x k
    obtain ⟨v,b⟩ := mem_erase.mp k
    rcases mem_union.mp (o b) with y|y
    · exact mem_union_left _ y
    refine mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp (d y)).2,?_⟩)
    intro p
    have m : x ∈ H := (mem_inter.mp (show x ∈ H ∩ A by rw [e];exact p)).1
    exact v (mem_singleton.mp (show x ∈ ({z} : Finset V) by rw [← c];exact mem_inter.mpr ⟨m,y⟩))
  have zo := allObstructions r o l.1.ge (show z ∈ D by
    have m : z ∈ H ∩ D := by rw [c];simp
    exact (mem_inter.mp m).2)
  obtain ⟨f,P,_,sz,b⟩ := allFive t.big n w l
  have m : P ⊆ T.image f := by
    intro i hi
    obtain ⟨x,k,y,_⟩ := (b z zo).2.1 i hi
    obtain ⟨v,hi'⟩ := pinMem.mp k
    obtain ⟨xw,adj⟩ := (nbMem G).mp v
    have high := hi'.trans (rmono G (insert_subset_insert x u))
    have xu : x ∉ U := by
      intro xu
      rw [insert_eq_of_mem xu] at high
      exact absurd (high.trans (localTrace t n q s h e j).1) (by decide)
    exact mem_image.mpr ⟨x,(nbMem G).mpr ⟨mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp xw).1,xu⟩,high⟩,adj⟩,y⟩
  have card : 5 ≤ T.card := sz ▸ (card_le_card m).trans card_image_le
  have sub : T ∩ Q ⊆ nb G ((K ∩ Q).erase z) z := by
    intro x k
    obtain ⟨v,y⟩ := mem_inter.mp k
    obtain ⟨r',g⟩ := (nbMem G).mp v
    have nu := (mem_sdiff.mp (mem_filter.mp r').1).2
    have k' : x ∈ K := by
      by_contra b'
      exact nu (mem_union_right _ (mem_sdiff.mpr ⟨y,b'⟩))
    exact (nbMem G).mpr ⟨mem_erase.mpr ⟨g.ne.symm,mem_inter.mpr ⟨k',y⟩⟩,g⟩
  have p := card_sdiff_add_card_inter T Q
  have k := card_le_card sub
  exact ⟨card,sub,by omega⟩

theorem extension (t : Setting G W F A) (n : ¬ Split G W 6 3) (q : Small G F A K)
    (j : z ∈ K) :
    let M := W \ (F ∪ (A \ K))
    rk G M = 6 ∧ rk G (M.erase z) = 5 := by
  intro M
  have r := (dual t n).mp q.2.1
  have u : M.erase z = W \ (F ∪ (A \ K.erase z)) := by
    ext x
    have a := q.1 j
    simp only [M,mem_erase,mem_union,mem_sdiff]
    grind
  have d : rk G (M.erase z) ≠ 6 := fun h =>
    q.2.2 z j ((dual t n).mpr (u ▸ h))
  have b := (rmono G (erase_subset z M)).trans r.le
  have v := P83.cover (G := G) (show M ⊆ M.erase z ∪ {z} by
    intro x h; simp only [mem_erase,mem_union,mem_singleton];tauto)
  have l := stableLow G (show Stable G {z} by simp [Stable])
  change rk G M = 6 at r
  exact ⟨r,by omega⟩

/-- Each member of a stable minimal transversal is singled out by a colouring
of the same exterior. No prescribed correspondence between the palettes. -/
theorem singled (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (q : Small G F A K) (st : Stable G K) (j : z ∈ K) :
    let C := W \ (F ∪ A)
    rk G C = 5 ∧ ∃ g, Proper G C g ∧ (C.image g).card = 5 ∧ sig G C K g = {z} := by
  classical
  intro C
  let M := W \ (F ∪ (A \ K))
  obtain ⟨l,u⟩ := extension t n q j
  have a : M = C ∪ K := by
    ext x
    have h : x ∈ K → x ∈ W \ F := fun k => t.aw (q.1 k)
    have b : x ∈ K → x ∈ A := fun k => q.1 k
    simp only [M,C,mem_sdiff,mem_union] at *
    tauto
  change rk G M = 6 at l
  change rk G (M.erase z) = 5 at u
  have dis : Disjoint C K := disjoint_left.mpr fun x k m =>
    (mem_union.mp (show x ∈ F ∪ A from mem_union_right _ (q.1 m))).elim
      (fun i => (mem_sdiff.mp k).2 (mem_union_left _ i)) fun i =>
      (mem_sdiff.mp k).2 (mem_union_right _ i)
  have s : C ⊆ M.erase z := fun x k => mem_erase.mpr
    ⟨fun e => disjoint_left.mp dis k (e.symm ▸ j),by rw [a];exact mem_union_left _ k⟩
  have b := (rmono G s).trans u.le
  rw [a] at l
  have d := (runion G C K).trans (Nat.add_le_add_left (stableLow G st) _)
  obtain ⟨g,hg,e⟩ := (color_minimum G (M.erase z)).1
  have pr : Proper G C g := fun _ k _ i => hg _ (s k) _ (s i)
  have w : (C.image g).card ≤ 5 :=
    (card_le_card (image_subset_image s)).trans (e.trans u).le
  have lo := (color_minimum G C).2 ⟨g,pr,rfl⟩
  change rk G C ≤ (C.image g).card at lo
  have m : sig G C K g ⊆ {z} := by
    intro x k
    obtain ⟨i,all⟩ := (sigMem G).mp k
    by_contra no
    have v : x ∈ M.erase z := mem_erase.mpr ⟨fun eq => no (mem_singleton.mpr eq),
      by rw [a]; exact mem_union_right _ i⟩
    have colors := image_subset_image (f := g) s
    have y := eq_of_subset_of_card_le colors (by rw [e.trans u];omega)
    obtain ⟨x',i',k',y'⟩ := all (g x) (by rw [y]; exact mem_image_of_mem _ v)
    exact hg _ v _ (s i') k' y'.symm
  have nz : z ∈ sig G C K g := by
    by_contra no
    have r : sig G C K g = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x k => no (mem_singleton.mp (m k) ▸ k)
    have v := absorb G pr st dis
    rw [r,sdiff_empty,l] at v
    omega
  exact ⟨by omega,g,pr,by omega,Subset.antisymm m (singleton_subset_iff.mpr nz)⟩

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


theorem lowerUpper (t : Frame G W X Y f g P B) (p : P.card = 5) (b : B.card = 3)
    (n : ¬ Split G W 6 3) :
    let C := W \ (free W X f P B ∪ free W Y g P B)
    4 ≤ rk G C ∧ rk G C ≤ 5 := by
  intro C
  have k := frameSetting t p b
  have l := (frameSetting t.swap p b).base
  have sub := union_subset k.fw (frameSetting t.swap p b).fw
  have u := runion G (free W X f P B ∪ free W Y g P B) C
  dsimp [C] at *
  rw [union_sdiff_of_subset sub,k.big] at u
  have r := runion G (free W X f P B) (free W Y g P B)
  have a := k.base
  obtain ⟨i,j⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨s,e,_⟩ := rowObstruction t p b j
  have d := rmono G (union_subset_union (Subset.refl (free W X f P B))
    (s.trans sdiff_subset))
  exact ⟨by omega,Nat.le_of_lt_succ (lowOutside G n sub (e.ge.trans d))⟩

/-- The two colours absent on X link neighbours of z in the very same
critical subgraph. Their odd path avoids X even if X has no prescribed
colour correspondence with the original matching. -/
theorem spare (r : Critical G H 6) (xh : X ⊆ H) (cl : G.IsClique (X : Set V))
    (sz : X.card = 3) (zh : z ∈ H \ X) (p : Paint G (H.erase z) f P) (b : P.card = 5) :
    ∃ i ∈ P \ X.image f, ∃ j ∈ P \ X.image f, i ≠ j ∧
      ∃ x y, ∃ d : G.Walk x y, Route G (H \ X) z d ∧
      ∀ u ∈ d.support, u ∈ H.erase z ∧ (f u = i ∨ f u = j) := by
  obtain ⟨h,k⟩ := mem_sdiff.mp zh
  have s : X ⊆ H.erase z := fun _ v => mem_erase.mpr ⟨fun e => k (e ▸ v),xh v⟩
  have sub : X.image f ⊆ P := by
    intro i v
    obtain ⟨x,a,rfl⟩ := mem_image.mp v
    exact p.1 _ (s a)
  have eq : (X.image f).card = X.card := card_image_of_injOn fun x a y c e =>
    Classical.byContradiction fun ne => p.2 _ (s a) _ (s c) (cl a c ne) e
  have v := card_sdiff_add_card_eq_card sub
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (P \ X.image f).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((P \ X.image f).erase i).card by
    have := card_erase_add_one hi;omega)
  obtain ⟨ne,jp⟩ := mem_erase.mp hj
  have a : P.card < rk G (insert z (H.erase z)) := by rw [insert_erase h,r.1,b];decide
  obtain ⟨x,y,adj,adj',_,_,d,w,m,u⟩ := linkedPath p.2 ne.symm
    (noCut p (mem_sdiff.mp hi).1 (mem_sdiff.mp jp).1 a)
  refine ⟨i,hi,j,jp,ne.symm,x,y,d,⟨adj,adj',w,m,?_⟩,u⟩
  intro v hv
  obtain ⟨l,t⟩ := u v hv
  refine mem_sdiff.mpr ⟨mem_of_mem_erase l,fun vx => ?_⟩
  exact t.elim (fun e => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨v,vx,e⟩))
    fun e => (mem_sdiff.mp jp).2 (mem_image.mpr ⟨v,vx,e⟩)

/-- The private vertex has another odd cycle on the core side, avoiding X. -/
theorem privatePath (t : Frame G W X Y f g P B) (p : P.card = 5) (b : B.card = 3)
    (n : ¬ Split G W 6 3)
    (q : Small G (free W X f P B) (free W Y g P B \ free W X f P B) K)
    (j : z ∈ K) :
    ∃ H, Away G W (free W X f P B) H ∧ H ∩ (free W Y g P B \ free W X f P B) = K ∧
      ∃ x y, ∃ d : G.Walk x y, Route G (H \ X) z d ∧ ∀ u ∈ d.support, u ≠ z := by
  have a := frameSetting t p b
  obtain ⟨H,h,e⟩ := realize a n q
  have v : z ∈ H := (mem_inter.mp (show z ∈ H ∩ _ by rw [e];exact j)).1
  have zx : z ∉ X := by
    intro m
    have r := (mem_filter.mp (mem_sdiff.mp (q.1 j)).1).2
    exact (mem_sdiff.mp r).2 (t.tx ▸ mem_image_of_mem _ m)
  obtain ⟨g',l,k⟩ := (color_minimum G (H.erase z)).1
  change ((H.erase z).image g').card = rk G (H.erase z) at k
  have u := P83.cover (G := G) (show H ⊆ H.erase z ∪ {z} by
    intro x h';simp only [mem_union,mem_erase,mem_singleton];tauto)
  rw [h.2.1] at u
  have w := stableLow G (show Stable G {z} by simp [Stable])
  have r := h.2.2 z v
  have paint : Paint G (H.erase z) g' ((H.erase z).image g') :=
    ⟨fun _ i => mem_image_of_mem _ i,l⟩
  obtain ⟨_,_,_,_,_,x,y,d,m,s⟩ := spare h.2 (containsX t b h) t.cx ((sizeX t).trans b)
    (mem_sdiff.mpr ⟨v,zx⟩) paint (by omega)
  exact ⟨H,h,e,x,y,d,m,fun _ i => (mem_erase.mp (s _ i).1).1⟩

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


/-- The two spare colours are fixed before the critical subgraph is chosen. -/
theorem mirror (t : Frame G W X Y f g P B) (p : P.card = 5) (b : B.card = 3)
    (n : ¬ Split G W 6 3)
    (s : D ⊆ free W Y g P B \ free W X f P B) (d : Bad G (free W X f P B) D)
    (o : O ⊆ free W X f P B ∪ D) (c : Critical G O 3) :
    ∃ h L, Paint G (W \ O) h L ∧ L.card = 5 ∧
    ∃ i ∈ L \ X.image h, ∃ j ∈ L \ X.image h, i ≠ j ∧
    ∀ z ∈ D,
      (∀ k ∈ L, ∃ u ∈ witnesses G W O z, h u = k ∧ FixedAt G (W \ O) h L u) ∧
      ∀ H, Away G W (free W X f P B ∪ D.erase z) H →
        witnesses G W O z ⊆ H.erase z ∧
        ∃ x y, ∃ a : G.Walk x y, Route G (H \ X) z a ∧
          ∀ u ∈ a.support, u ∈ H.erase z ∧ (h u = i ∨ h u = j) := by
  have e := frameSetting t p b
  have ow := o.trans (union_subset e.fw (s.trans (e.aw.trans sdiff_subset)))
  obtain ⟨h,L,l,q,v⟩ := allFive e.big n ow c
  have m : 2 ≤ (L \ X.image h).card := by
    have u := card_sdiff_add_card_inter L (X.image h)
    have r := (card_le_card (show L ∩ X.image h ⊆ X.image h from inter_subset_right)).trans
      (card_image_le (f := h))
    rw [sizeX t] at r
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (L \ X.image h).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((L \ X.image h).erase i).card by
    have := card_erase_add_one hi;omega)
  obtain ⟨ne,jp⟩ := mem_erase.mp hj
  refine ⟨h,L,l,q,i,hi,j,jp,ne.symm,fun z iz =>
    ⟨(v z (allObstructions d o c.1.ge iz)).2.1,fun H r => ?_⟩⟩
  obtain ⟨a,k⟩ := (compatible e n s d iz).mp r
  obtain ⟨inc,m',v'⟩ := shared e n s d o c iz a k
  have u := m'.trans v'
  have f' : Paint G (H.erase z) h L :=
    ⟨fun _ y => l.1 _ (u y),fun _ y _ w => l.2 _ (u y) _ (u w)⟩
  have zh := (mem_inter.mp (show z ∈ H ∩ D by rw [k];simp)).1
  have low : L.card < rk G (insert z (H.erase z)) := by rw [insert_erase zh,r.2.1,q];decide
  obtain ⟨x,y,adj,adj',_,_,a',w,m'',b'⟩ := linkedPath f'.2 ne.symm
    (noCut f' (mem_sdiff.mp hi).1 (mem_sdiff.mp jp).1 low)
  refine ⟨inc,x,y,a',⟨adj,adj',w,m'',?_⟩,b'⟩
  intro u hu
  obtain ⟨w',d'⟩ := b' u hu
  refine mem_sdiff.mpr ⟨mem_of_mem_erase w',fun ux => ?_⟩
  exact d'.elim (fun t' => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨u,ux,t'⟩))
    fun t' => (mem_sdiff.mp jp).2 (mem_image.mpr ⟨u,ux,t'⟩)

/-- A set meeting all spare paths on the opposite side is itself an
obstruction, after shrinking. Apply with the colours and paths of mirror. -/
theorem mirrorCut (r : rk G W = 8)
    (links : ∀ H, Away G W U H →
      ∃ x y, ∃ p : G.Walk x y, Route G (H \ X) z p ∧
        ∀ u ∈ p.support, u ∈ H.erase z ∧ (f u = i ∨ f u = j))
    (cut : ∀ x y, ∀ p : G.Walk x y, Route G ((W \ insert z U) \ X) z p →
      (∀ u ∈ p.support, f u = i ∨ f u = j) → ∃ u ∈ p.support, u ∈ S) :
    ∃ D ⊆ S, Bad G U D := by
  apply extractBad
  by_contra! lo
  obtain ⟨H,h⟩ := awayExists r (Nat.le_of_lt_succ lo)
  have k : Away G W U H := ⟨h.1.trans (sdiff_subset_sdiff_right _ subset_union_left),h.2⟩
  obtain ⟨x,y,p,m,d⟩ := links H k
  have g : Route G ((W \ insert z U) \ X) z p := by
    refine ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,fun u e => ?_⟩
    obtain ⟨w,j⟩ := mem_sdiff.mp (m.2.2.2.2 u e)
    obtain ⟨b,c⟩ := mem_sdiff.mp (k.1 w)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨b,fun v => (mem_insert.mp v).elim
      (mem_erase.mp (d u e).1).1 c⟩,j⟩
  obtain ⟨u,e,b'⟩ := cut x y p g fun u e => (d u e).2
  exact (mem_sdiff.mp (h.1 (mem_of_mem_erase (d u e).1))).2 (mem_union_right _ b')

end E628.P85


namespace E628.P85
open Finset Block P83 P84 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J : Finset V} {z u v w : V}
  {f g : V → ℕ} {P B : Finset ℕ} {i j : ℕ}


/-- One can move a stable set S to H-z exactly when it meets every
five-colour signature. The statement is independent of a nonsplitting
assumption. -/
theorem transfer (tight : 5 ≤ rk G U) (dis : Disjoint U S) (st : Stable G S) :
    6 ≤ rk G (U ∪ S) ↔
    ∀ f, Proper G U f → (U.image f).card ≤ 5 → (sig G U S f).Nonempty := by
  constructor
  · intro l f p e
    by_contra! k
    have a := absorb G p st dis
    rw [k,sdiff_empty] at a
    omega
  intro v
  by_contra! l
  obtain ⟨f,p,e⟩ := (color_minimum G (U ∪ S)).1
  change ((U ∪ S).image f).card = rk G (U ∪ S) at e
  have i : U ⊆ U ∪ S := subset_union_left
  have x : Proper G U f := fun _ a _ b => p _ (i a) _ (i b)
  have m := card_le_card (image_subset_image (f := f) i)
  obtain ⟨z,r⟩ := v f x (by omega)
  obtain ⟨a,b⟩ := (sigMem G).mp r
  by_cases t : f z ∈ U.image f
  · obtain ⟨y,h,g,k⟩ := b _ t
    exact p _ (mem_union_right _ a) _ (i h) g k.symm
  -- For a non-tight U the palette may acquire a new colour on S.
  -- Tightness supplies the reverse implication.
  have q := (color_minimum G U).2 ⟨f,x,rfl⟩
  change rk G U ≤ (U.image f).card at q
  have eq := eq_of_subset_of_card_le (image_subset_image (f := f) i) (by omega)
  exact t (by rw [eq];exact mem_image_of_mem _ (mem_union_right _ a))

theorem exchange (tight : 5 ≤ rk G U) (ow : O ⊆ W) (b : 3 ≤ rk G O)
    (u : U ⊆ W \ O) (s : S ⊆ W \ O) (dis : Disjoint U S) (st : Stable G S)
    (hit : ∀ f, Proper G U f → (U.image f).card ≤ 5 → (sig G U S f).Nonempty) :
    Split G W 6 3 := by
  have sub := union_subset u s
  have m : O ⊆ W \ (U ∪ S) := fun _ j => mem_sdiff.mpr
    ⟨ow j,fun l => (mem_sdiff.mp (sub l)).2 j⟩
  exact ⟨_,sub.trans sdiff_subset,(transfer tight dis st).mpr hit,b.trans (rmono G m)⟩

/-- A single exterior colouring constrains every compatible core.
Its signature on the complementary bipartite graph hits both sides,
and has no vertices off the prescribed odd path. -/
theorem narrow (r : rk G W = 8) 
    (p : Paint G (W \ O) f P) (e : P.card = 5)
    (h : Away G W (O.erase z) H) :
    sig G (H.erase z) (W \ H) f ⊆ O.erase z ∧
    ∀ S ⊆ W \ H, Stable G S → Stable G ((W \ H) \ S) →
      ∃ u ∈ S, u ∈ sig G (H.erase z) (W \ H) f := by
  have sub : H.erase z ⊆ W \ O := by
    intro v j
    obtain ⟨n,t⟩ := mem_erase.mp j
    obtain ⟨k,m⟩ := mem_sdiff.mp (h.1 t)
    exact mem_sdiff.mpr ⟨k,fun i => m (mem_erase.mpr ⟨n,i⟩)⟩
  have cols : (H.erase z).image f ⊆ P := by
    intro i j
    obtain ⟨_,k,rfl⟩ := mem_image.mp j
    exact p.1 _ (sub k)
  have pr : Proper G (H.erase z) f := fun _ a _ b => p.2 _ (sub a) _ (sub b)
  have a := P83.cover (G := G) (show H ⊆ H.erase z ∪ {z} by
    intro x hx;simp only [mem_union,mem_erase,mem_singleton];tauto)
  have l := stableLow G (show Stable G {z} by simp [Stable])
  have j := (color_minimum G (H.erase z)).2 ⟨f,pr,rfl⟩
  change rk G (H.erase z) ≤ ((H.erase z).image f).card at j
  have b := h.2.1
  have sz := card_le_card cols
  have eq := eq_of_subset_of_card_le cols (by omega)
  have zh : z ∈ H := by
    by_contra no
    have d : H ⊆ H.erase z := fun _ x => mem_erase.mpr ⟨fun n => no (n ▸ x),x⟩
    have y := rmono G d
    omega
  constructor
  · intro x k
    obtain ⟨w,d⟩ := (sigMem G).mp k
    obtain ⟨m,u⟩ := mem_sdiff.mp w
    refine mem_erase.mpr ⟨fun n => u (n.symm ▸ zh),?_⟩
    by_contra xo
    have t := mem_sdiff.mpr ⟨m,xo⟩
    obtain ⟨y,q,g,v⟩ := d (f x) (by rw [eq];exact p.1 _ t)
    exact p.2 _ t _ (sub q) g v.symm
  intro S s ind comp
  by_contra! miss
  have empty : sig G (H.erase z) S f = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x k
    obtain ⟨j',k'⟩ := (sigMem G).mp k
    exact miss x j' ((sigMem G).mpr ⟨s j',k'⟩)
  have v := absorb G pr ind (disjoint_left.mpr fun x k t =>
    (mem_sdiff.mp (s t)).2 (mem_of_mem_erase k))
  rw [empty,sdiff_empty] at v
  have y := P83.cover (G := G)
    (show W ⊆ H.erase z ∪ S ∪ ((W \ H) \ S) ∪ {z} by
      intro x hx;simp only [mem_union,mem_erase,mem_sdiff,mem_singleton];tauto)
  have d := runion G (H.erase z ∪ S) ((W \ H) \ S)
  have g := stableLow G comp
  omega

end E628.P85


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- The bipartition of R is free to vary. -/
structure Scene (G : SimpleGraph V) (W U R : Finset V) (z : V) : Prop where
  big : rk G W = 8
  total : W = insert z (U ∪ R)
  dis : Disjoint U R
  outU : z ∉ U
  outR : z ∉ R
  tight : rk G U = 5

theorem sceneOf (r : rk G W = 8) (h : H ⊆ W) (b : Critical G H 6) (t : z ∈ H) :
    Scene G W (H.erase z) (W \ H) z := by
  have a := P83.cover (G := G) (show H ⊆ H.erase z ∪ {z} by
    intro x k;simp only [mem_union,mem_erase,mem_singleton];tauto)
  have l := stableLow G (show Stable G {z} by simp [Stable])
  refine ⟨r,?_,disjoint_left.mpr fun _ j k => (mem_sdiff.mp k).2 (mem_of_mem_erase j),
    notMem_erase _ _,fun j => (mem_sdiff.mp j).2 t,?_⟩
  · rw [← insert_union,insert_erase t,union_sdiff_of_subset h]
  · have c := b.2 _ t
    have d := b.1
    omega

omit [Fintype V] in
theorem switch (s : Side G R S) : Side G R (R \ S) :=
  ⟨sdiff_subset,s.2.2,by rw [Finset.sdiff_sdiff_eq_self s.1];exact s.2.1⟩

omit [Fintype V] in
theorem onPart (s : Side G R S) (d : D ⊆ R) : Side G D (D ∩ S) :=
  ⟨inter_subset_left,fun _ i _ j => s.2.1 _ (mem_inter.mp i).2 _ (mem_inter.mp j).2,by
    have k : D \ (D ∩ S) ⊆ R \ S := by
      intro x h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨d a,fun g => b (mem_inter.mpr ⟨a,g⟩)⟩
    exact fun _ i _ j => s.2.2 _ (k i) _ (k j)⟩

theorem balance (a : Scene G W U R z) (_d : D ⊆ R) :
    8 ≤ rk G (U ∪ D) + rk G (insert z (R \ D)) := by
  rw [← a.big]
  exact P83.cover (by rw [a.total];intro x k
                      simp only [mem_insert,mem_sdiff,mem_union] at *;tauto)

theorem cutRank (a : Scene G W U R z) (n : ¬ Split G W 6 3) (d : D ⊆ R) :
    6 ≤ rk G (U ∪ D) ↔ rk G (insert z (R \ D)) ≤ 2 := by
  refine ⟨fun b => ?_,fun k => by have := balance a d; omega⟩
  have i : U ∪ D ⊆ W := by
    rw [a.total]
    exact Subset.trans (union_subset_union (Subset.refl _) d) (subset_insert _ _)
  have j : insert z (R \ D) ⊆ W \ (U ∪ D) := by
    rw [a.total]
    refine insert_subset (mem_sdiff.mpr ⟨mem_insert_self _ _,?_⟩) ?_
    · exact fun k => (mem_union.mp k).elim a.outU (fun l => a.outR (d l))
    intro x k
    obtain ⟨u,v⟩ := mem_sdiff.mp k
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ u),
      fun l => (mem_union.mp l).elim (fun q => disjoint_left.mp a.dis q u) v⟩
  exact Nat.le_of_lt_succ (lt_of_not_ge (fun k => n ⟨_,i,b,k.trans (rmono G j)⟩))

theorem sideRank (a : Scene G W U R z) (s : Side G R S) :
    rk G (U ∪ nb G S z) = 6 := by
  have j : nb G S z ⊆ S := fun _ h => ((nbMem G).mp h).1
  have k := balance a (j.trans s.1)
  have b := P83.cover (G := G) (show insert z (R \ nb G S z) ⊆
      insert z (S \ nb G S z) ∪ (R \ S) by
    intro x h;simp only [mem_insert,mem_sdiff,mem_union] at *;tauto)
  have st : Stable G (insert z (S \ nb G S z)) := by
    intro x h y g e
    rcases mem_insert.mp h with rfl|u <;> rcases mem_insert.mp g with rfl|v
    · exact e.ne rfl
    · exact (mem_sdiff.mp v).2 ((nbMem G).mpr ⟨(mem_sdiff.mp v).1,e⟩)
    · exact (mem_sdiff.mp u).2 ((nbMem G).mpr ⟨(mem_sdiff.mp u).1,e.symm⟩)
    · exact s.2.1 _ (mem_sdiff.mp u).1 _ (mem_sdiff.mp v).1 e
  have m := stableLow G st
  have l := stableLow G s.2.2
  have t := stableLow G (show Stable G (nb G S z) from fun _ h _ g => s.2.1 _ (j h) _ (j g))
  have c := runion G U (nb G S z)
  have r := a.tight
  omega

theorem saturated (a : Scene G W U R z) (s : Side G R S) (p : Proper G U f)
    (c : (U.image f).card ≤ 5) : (sig G U (nb G S z) f).Nonempty := by
  have j : nb G S z ⊆ S := fun _ h => ((nbMem G).mp h).1
  exact (transfer a.tight.ge (Disjoint.mono_right (j.trans s.1) a.dis)
    (fun _ h _ g => s.2.1 _ (j h) _ (j g))).mp (sideRank a s).ge f p c

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- The vertices outside N may be deleted in advance. -/
def Link (G : SimpleGraph V) (R : Finset V) (z x y : V) :=
  ∃ p : G.Walk x y, Route G R z p ∧ ∀ u ∈ p.support, G.Adj z u → u = x ∨ u = y

def Covers (G : SimpleGraph V) (R : Finset V) (z : V) (D : Finset V) :=
  ∀ x y, Link G R z x y → x ∈ D ∨ y ∈ D

omit [Fintype V] in
theorem opposite (s : Side G R S) {p : G.Walk x y} (q : Route G R z p) :
    x ∈ S ↔ y ∉ S := by
  have l := countSide s p q.2.2.1.support_nodup q.2.2.2.2
  obtain ⟨k,t⟩ := q.2.2.2.1
  split_ifs at l <;> first | omega | tauto

omit [Fintype V] in
theorem ends (s : Side G R S) (l : Link G R z x y) :
    x ∈ nb G R z ∧ y ∈ nb G R z ∧ x ≠ y ∧ (x ∈ S ↔ y ∉ S) := by
  obtain ⟨p,q,_⟩ := l
  have h := opposite s q
  refine ⟨(nbMem G).mpr ⟨q.2.2.2.2 _ p.start_mem_support,q.1⟩,
    (nbMem G).mpr ⟨q.2.2.2.2 _ p.end_mem_support,q.2.1⟩,?_,h⟩
  rintro rfl
  tauto

omit [Fintype V] [DecidableEq V] in
theorem actual (a : x ∈ nb G R z) (b : y ∈ nb G R z) (e : G.Adj x y) :
    Link G R z x y := by
  obtain ⟨hx,k⟩ := (nbMem G).mp a
  obtain ⟨hy,m⟩ := (nbMem G).mp b
  refine ⟨e.toWalk,⟨k,m,?_,?_,?_⟩,?_⟩
  · exact e.isPath_toWalk
  · simp
  · simpa using And.intro hx hy
  · intro u h _
    simpa using h

omit [Fintype V] in
theorem shortLink {p : G.Walk x y} (q : Shortest G R z p) : Link G R z x y := by
  refine ⟨p,q.1,?_⟩
  intro w h a
  by_contra! j
  have sum := congrArg (fun d => Walk.length d) (p.take_spec h)
  simp only [length_append] at sum
  have o := q.1.2.2.2.1
  have split : Odd (p.takeUntil w h).length ∨ Odd (p.dropUntil w h).length := by
    rw [Nat.odd_iff] at o
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  rcases split with u|v
  · exact (length_takeUntil_lt_length h j.2).not_ge
      (q.2 _ _ (p.takeUntil w h) ⟨q.1.1,a,q.1.2.2.1.takeUntil h,u,
       fun _ k => q.1.2.2.2.2 _ (p.support_takeUntil_subset_support h k)⟩)
  · exact (length_dropUntil_lt_length h j.1).not_ge
      (q.2 _ _ (p.dropUntil w h) ⟨a,q.1.2.1,q.1.2.2.1.dropUntil h,v,
       fun _ k => q.1.2.2.2.2 _ (p.support_dropUntil_subset_support h k)⟩)

omit [Fintype V] [DecidableEq V] in
theorem liftLink (l : Link G D z x y) (d : D ⊆ R) : Link G R z x y := by
  obtain ⟨p,⟨k,m,t,o,u⟩,h⟩ := l
  exact ⟨p,⟨k,m,t,o,fun _ j => d (u _ j)⟩,h⟩

theorem coverIff (s : Side G R S) (d : D ⊆ nb G R z) :
    Covers G R z D ↔ rk G (insert z (R \ D)) ≤ 2 := by
  constructor
  · intro h
    by_contra! high
    obtain ⟨x,y,p,q⟩ := shortestExists (onPart s (sdiff_subset (t := D))) high
    have l := h x y (liftLink (shortLink q) sdiff_subset)
    exact l.elim (mem_sdiff.mp (q.1.2.2.2.2 _ p.start_mem_support)).2
      (mem_sdiff.mp (q.1.2.2.2.2 _ p.end_mem_support)).2
  intro k x y l
  obtain ⟨p,q,h⟩ := l
  by_contra! no
  have sub : p.support.toFinset ⊆ R \ D := by
    intro w i
    have j := List.mem_toFinset.mp i
    refine mem_sdiff.mpr ⟨q.2.2.2.2 _ j,fun u => ?_⟩
    rcases h _ j ((nbMem G).mp (d u)).2 with rfl|rfl
    · exact no.1 u
    · exact no.2 u
  have m := (routeHigh q).trans (rmono G (insert_subset_insert z sub))
  omega

theorem coverRank (a : Scene G W U R z) (s : Side G R S) (n : ¬ Split G W 6 3)
    (d : D ⊆ nb G R z) : Covers G R z D ↔ 6 ≤ rk G (U ∪ D) :=
  (coverIff s d).trans (cutRank a n (fun _ h => ((nbMem G).mp (d h)).1)).symm

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem revLink (l : Link G R z x y) : Link G R z y x := by
  obtain ⟨p,q,k⟩ := l
  refine ⟨p.reverse,⟨q.2.1,q.1,q.2.2.1.reverse,by simpa using q.2.2.2.1,?_⟩,?_⟩
  · exact fun _ h => q.2.2.2.2 _ (by simpa using h)
  · exact fun _ h a => (k _ (by simpa using h) a).symm

omit [Fintype V] [DecidableEq V] in
theorem subsetN (G : SimpleGraph V) (R : Finset V) (z : V) : nb G R z ⊆ R :=
  fun _ h => ((nbMem G).mp h).1

/-- With fewer than three neighbours left, failure of bipartiteness
detects a particular pair. The ambient set may have other components. -/
theorem twoLeft (s : Side G R S) (l : nb G R z ⊆ {x,y}) (k : 3 ≤ rk G (insert z R)) :
    Link G R z x y := by
  obtain ⟨u,v,p,q⟩ := shortestExists s k
  have a := shortLink q
  obtain ⟨b,c,d,_⟩ := ends s a
  have h := l b
  have j := l c
  simp only [mem_insert,mem_singleton] at h j
  rcases h with rfl|rfl <;> rcases j with rfl|rfl <;> first | exact a | exact revLink a | tauto

/-- Exact test after deleting an arbitrary set D in R. -/
theorem bypass (a : Scene G W U R z) (n : ¬ Split G W 6 3) (s : Side G R S)
    (d : D ⊆ R) (l : nb G (R \ D) z ⊆ {x,y}) :
    rk G (U ∪ D) = 5 ↔ Link G (R \ D) z x y := by
  have j := rmono G (show U ⊆ U ∪ D from subset_union_left)
  rw [a.tight] at j
  have m := cutRank a n d
  constructor
  · intro h
    exact twoLeft (onPart s sdiff_subset) l (by omega)
  rintro ⟨p,q,_⟩
  have f := (routeHigh q).trans (rmono G (insert_subset_insert z
    (show p.support.toFinset ⊆ R \ D from fun _ t => q.2.2.2.2 _ (List.mem_toFinset.mp t))))
  omega

theorem recover (a : Scene G W U R z) (n : ¬ Split G W 6 3) (s : Side G R S) :
    rk G (U ∪ (nb G R z \ {x,y})) = 5 ↔ Link G R z x y := by
  let D := nb G R z \ {x,y}
  have d : D ⊆ R := sdiff_subset.trans (subsetN G R z)
  have b : nb G (R \ D) z ⊆ {x,y} := by
    intro w k
    obtain ⟨h,e⟩ := (nbMem G).mp k
    exact of_not_not (fun u => (mem_sdiff.mp h).2
      (mem_sdiff.mpr ⟨(nbMem G).mpr ⟨(mem_sdiff.mp h).1,e⟩,u⟩))
  rw [bypass a n s d b]
  refine ⟨fun h => liftLink h sdiff_subset,?_⟩
  rintro ⟨p,q,h⟩
  refine ⟨p,⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1,?_⟩,h⟩
  intro w i
  refine mem_sdiff.mpr ⟨q.2.2.2.2 w i,fun k => (mem_sdiff.mp k).2 ?_⟩
  simpa only [mem_insert,mem_singleton] using h w i ((nbMem G).mp (mem_sdiff.mp k).1).2

/-- The intersection is over colourings of the enlarged domain U ∪ D.
For a singleton, this is the exact converse of the obstruction test. -/
theorem unavoidable (a : Scene G W U R z) (n : ¬ Split G W 6 3) (s : Side G R S)
    (d : D ⊆ R) (l : nb G (R \ D) z ⊆ {x,y}) (vR : v ∈ R \ D) :
    (∀ g, Proper G (U ∪ D) g → ((U ∪ D).image g).card ≤ 5 →
      v ∈ sig G (U ∪ D) R g) ↔ ¬ Link G ((R \ D).erase v) z x y := by
  have h : U ⊆ U ∪ D := subset_union_left
  have base := a.tight.ge.trans (rmono G h)
  obtain ⟨u,k⟩ := mem_sdiff.mp vR
  have vv : Disjoint (U ∪ D) {v} := disjoint_singleton_right.mpr
    (fun q => (mem_union.mp q).elim (fun j => disjoint_left.mp a.dis j u) k)
  have st : Stable G {v} := by simp [Stable]
  have b := transfer base vv st
  have du : insert v D ⊆ R := insert_subset u d
  have e : R \ insert v D = (R \ D).erase v := by
    ext w;simp only [mem_sdiff,mem_insert,mem_erase];tauto
  have t : nb G (R \ insert v D) z ⊆ {x,y} := by
    rw [e]
    intro w j
    obtain ⟨p,q⟩ := (nbMem G).mp j
    exact l ((nbMem G).mpr ⟨mem_of_mem_erase p,q⟩)
  have o := bypass a n s du t
  rw [e] at o
  have c : U ∪ insert v D = U ∪ D ∪ {v} := by ext w;simp
  rw [c] at o
  have hi := base.trans (rmono G (show U ∪ D ⊆ U ∪ D ∪ {v} from subset_union_left))
  rw [← o,show ¬ rk G (U ∪ D ∪ {v}) = 5 ↔ 6 ≤ rk G (U ∪ D ∪ {v}) by omega,b]
  constructor
  · intro j g p w
    exact ⟨v,(sigMem G).mpr ⟨mem_singleton_self _,((sigMem G).mp (j g p w)).2⟩⟩
  intro j g p w
  obtain ⟨t,h'⟩ := j g p w
  obtain ⟨i,r⟩ := (sigMem G).mp h'
  obtain rfl := mem_singleton.mp i
  exact (sigMem G).mpr ⟨u,r⟩

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- List constraints use the same function, evaluated separately on
two disjoint domains. -/
def Listed (G : SimpleGraph V) (U D : Finset V) (f : V → ℕ) (P : Finset ℕ) :=
  Paint G D f P ∧ ∀ v ∈ D, ∀ u ∈ U, G.Adj v u → f u ≠ f v

omit [Fintype V] in
theorem paste : Paint G (U ∪ D) f P ↔ Paint G U f P ∧ Listed G U D f P := by
  have a : U ⊆ U ∪ D := subset_union_left
  have b : D ⊆ U ∪ D := subset_union_right
  constructor
  · intro h
    exact ⟨⟨fun _ j => h.1 _ (a j),fun _ j _ k => h.2 _ (a j) _ (a k)⟩,
      ⟨fun _ j => h.1 _ (b j),fun _ j _ k => h.2 _ (b j) _ (b k)⟩,
      fun _ j _ k e => h.2 _ (a k) _ (b j) e.symm⟩
  rintro ⟨h,l,t⟩
  refine ⟨fun _ j => (mem_union.mp j).elim (h.1 _) (l.1 _),?_⟩
  intro x j y k e
  rcases mem_union.mp j with c|c <;> rcases mem_union.mp k with m|m
  · exact h.2 _ c _ m e
  · exact t _ m _ c e.symm
  · exact (t _ c _ m e).symm
  · exact l.2 _ c _ m e

omit [DecidableEq V] in
theorem palette (r : rk G U = 5) (p : Paint G U f P) (sz : P.card = 5) :
    U.image f = P := by
  have h : U.image f ⊆ P := by
    intro c k
    obtain ⟨_,a,rfl⟩ := mem_image.mp k
    exact p.1 _ a
  have j : rk G U ≤ (U.image f).card := (color_minimum G U).2 ⟨f,p.2,rfl⟩
  exact eq_of_subset_of_card_le h (by omega)

theorem exactPair (a : Scene G W U R z) (s : Side G R S)
    (m : Paint G (U ∪ (nb G R z \ {x,y})) f P) (sz : P.card = 5) :
    sig G U (nb G R z) f = {x,y} := by
  obtain ⟨p,h⟩ := paste.mp m
  have e := palette a.tight p sz
  have sub : sig G U (nb G R z) f ⊆ {x,y} := by
    intro w j
    obtain ⟨r,t⟩ := (sigMem G).mp j
    by_contra k
    have i := mem_sdiff.mpr ⟨r,k⟩
    obtain ⟨v,l,d,c⟩ := t (f w) (by rw [e]; exact h.1.1 _ i)
    exact h.2 _ i _ l d c
  have l (T) (g : Side G R T) : ∃ w ∈ sig G U (nb G R z) f, w ∈ T := by
    obtain ⟨w,t⟩ := saturated a g p.2 (by rw [e,sz])
    obtain ⟨b,c⟩ := (sigMem G).mp t
    obtain ⟨u,v⟩ := (nbMem G).mp b
    exact ⟨w,(sigMem G).mpr ⟨(nbMem G).mpr ⟨g.1 u,v⟩,c⟩,u⟩
  obtain ⟨u,j,k⟩ := l _ s
  obtain ⟨v,b,c⟩ := l _ (switch s)
  have t : u ≠ v := fun q => (mem_sdiff.mp c).2 (q ▸ k)
  have d := card_le_card (show ({u,v} : Finset V) ⊆ sig G U (nb G R z) f from
    insert_subset j (singleton_subset_iff.mpr b))
  rw [card_pair t] at d
  exact eq_of_subset_of_card_le sub ((card_insert_le _ _).trans (by simp;omega))

theorem realization (a : Scene G W U R z) (s : Side G R S) :
    rk G (U ∪ (nb G R z \ {x,y})) = 5 ↔
      ∃ f P, Paint G U f P ∧ P.card = 5 ∧ sig G U (nb G R z) f = {x,y} ∧
      Listed G U (nb G R z \ {x,y}) f P := by
  let L := U ∪ (nb G R z \ {x,y})
  constructor
  · intro j
    obtain ⟨g,t,c⟩ := (color_minimum G L).1
    have sz : (L.image g).card = 5 := c.trans j
    have m : Paint G L g (L.image g) := ⟨fun _ h => mem_image_of_mem _ h,t⟩
    exact ⟨_,_,(paste.mp m).1,sz,exactPair a s m sz,(paste.mp m).2⟩
  rintro ⟨g,B,h,c,_,e⟩
  have d := a.tight.ge.trans (rmono G (show U ⊆ L from subset_union_left))
  exact le_antisymm ((P83.cost (paste.mpr ⟨h,e⟩)).trans c.le) d

theorem nonedge (a : Scene G W U R z) (s : Side G R S) (n : ¬ Split G W 6 3)
    (l : Link G R z x y) (m : ¬ G.Adj x y) : rk G (U ∪ nb G R z) = 6 := by
  have j := (recover a n s).mpr l
  have hi := (coverRank a s n (Subset.refl _)).mp
    (fun _ _ h => Or.inl (ends s h).1)
  have h := P83.cover (G := G) (show U ∪ nb G R z ⊆
      U ∪ (nb G R z \ {x,y}) ∪ {x,y} by
    intro v t;simp only [mem_union,mem_sdiff] at *;tauto)
  have b := stableLow G (show Stable G {x,y} by
    intro v t w r e
    simp only [mem_insert,mem_singleton] at t r
    rcases t with rfl|rfl <;> rcases r with rfl|rfl <;> first | exact e.ne rfl | exact m e | exact m e.symm)
  omega

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

def cells (U : Finset V) (f : V → ℕ) (I : Finset ℕ) :=
  U.filter fun v => f v ∈ I

noncomputable def forcedPart (G : SimpleGraph V) (U D : Finset V)
    (f : V → ℕ) (I : Finset ℕ) : Finset V := by
  classical
  exact D.filter fun v => ∀ c ∈ U.image f \ I, ∃ u ∈ U, G.Adj v u ∧ f u = c

omit [Fintype V] [DecidableEq V] in
theorem partMem : v ∈ forcedPart G U D f I ↔
    v ∈ D ∧ ∀ c ∈ U.image f \ I, ∃ u ∈ U, G.Adj v u ∧ f u = c := by
  classical
  unfold forcedPart
  exact mem_filter

theorem remainder (p : Paint G U f P) (st : Stable G D) (dis : Disjoint U D) :
    rk G ((U \ cells U f I) ∪ (D \ forcedPart G U D f I)) ≤ (P \ I).card := by
  let J := U \ cells U f I
  have e : J.image f = U.image f \ I := by
    ext c
    simp only [J,mem_image,mem_sdiff,cells,mem_filter]
    constructor
    · rintro ⟨u,⟨h,k⟩,rfl⟩
      exact ⟨⟨u,h,rfl⟩,fun a => k ⟨h,a⟩⟩
    rintro ⟨⟨u,h,rfl⟩,k⟩
    exact ⟨u,⟨h,fun t => k t.2⟩,rfl⟩
  have small : sig G J D f ⊆ forcedPart G U D f I := by
    intro v a
    obtain ⟨d,k⟩ := (sigMem G).mp a
    rw [e] at k
    apply partMem.mpr
    refine ⟨d,fun c l => ?_⟩
    obtain ⟨u,j,t,g⟩ := k _ l
    exact ⟨u,(mem_sdiff.mp j).1,t,g⟩
  have sub : J ⊆ U := sdiff_subset
  have lo := absorb G (show Proper G J f from fun _ j _ k => p.2 _ (sub j) _ (sub k))
    st (Disjoint.mono_left sub dis)
  have sz : U.image f ⊆ P := by
    intro c j
    obtain ⟨_,u,rfl⟩ := mem_image.mp j
    exact p.1 _ u
  rw [e] at lo
  exact (rmono G (union_subset_union (Subset.refl J) (sdiff_subset_sdiff (Subset.refl D) small))).trans
    (lo.trans (card_le_card (sdiff_subset_sdiff sz (Subset.refl _))))

theorem paletteLower (p : Paint G U f P) (st : Stable G D) (dis : Disjoint U D)
    (iP : I ⊆ P) (Y : Finset V) :
    rk G (U ∪ D ∪ Y) + I.card ≤
    rk G (cells U f I ∪ forcedPart G U D f I ∪ Y) + P.card := by
  have sub := P83.cover (G := G) (show U ∪ D ∪ Y ⊆
      cells U f I ∪ forcedPart G U D f I ∪ Y ∪ ((U \ cells U f I) ∪
      (D \ forcedPart G U D f I)) by
    intro v h;simp only [mem_union,mem_sdiff] at *;tauto)
  have b := remainder (I := I) p st dis
  have j := card_sdiff_add_card_eq_card iP
  omega

theorem paletteUpper (p : Paint G U f P) (st : Stable G D) :
    rk G (cells U f I ∪ forcedPart G U D f I) ≤ I.card + 1 := by
  have col : Paint G (cells U f I) f I := by
    refine ⟨fun _ h => (mem_filter.mp h).2,fun _ j _ k =>
      p.2 _ (mem_filter.mp j).1 _ (mem_filter.mp k).1⟩
  have k : Stable G (forcedPart G U D f I) :=
    fun _ h _ j => st _ (partMem.mp h).1 _ (partMem.mp j).1
  exact (runion G _ _).trans (Nat.add_le_add (P83.cost col) (stableLow G k))

theorem paletteRank (p : Paint G U f P) (st : Stable G D) (dis : Disjoint U D)
    (iP : I ⊆ P) (r : rk G (U ∪ D) = P.card + 1) :
    rk G (cells U f I ∪ forcedPart G U D f I) = I.card + 1 := by
  have g := paletteLower p st dis iP ∅
  rw [union_empty,union_empty] at g
  have b := paletteUpper (I := I) p st
  omega

theorem fullRank (a : Scene G W U R z) (p : Paint G U f P) (sz : P.card = 5)
    (s : Side G R S) (iP : I ⊆ P) :
    rk G (cells U f I ∪ forcedPart G U S f I ∪ {z}) = I.card + 2 := by
  have k := P83.cover (G := G) (show W ⊆ U ∪ S ∪ {z} ∪ (R \ S) by
    rw [a.total];intro v h;simp only [mem_union,mem_sdiff,mem_insert,mem_singleton] at *;tauto)
  have h := paletteLower p s.2.1 (Disjoint.mono_right s.1 a.dis) iP {z}
  have l := paletteUpper (I := I) p s.2.1
  have m := runion G (cells U f I ∪ forcedPart G U S f I) {z}
  have n := stableLow G (show Stable G {z} by simp [Stable])
  have b := stableLow G s.2.2
  have t := a.big
  omega

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- A connector on a two-colour chain must see all four colours
other than its assigned colour already on U. -/
def ForcedAt (G : SimpleGraph V) (U : Finset V) (f : V → ℕ) (P : Finset ℕ) (v : V) :=
  ∀ c ∈ P, c ≠ f v → ∃ u ∈ U, G.Adj v u ∧ f u = c

def Chain (G : SimpleGraph V) (U D : Finset V) (f : V → ℕ)
    (P : Finset ℕ) (x : V) (i j : ℕ) :=
  ∃ u ∈ U, ∃ v ∈ U, G.Adj x u ∧ G.Adj x v ∧ f u = i ∧ f v = j ∧
    ∃ p : G.Walk u v, p.IsPath ∧ Odd p.length ∧
      ∀ w ∈ p.support, (f w = i ∨ f w = j) ∧
        (w ∈ U ∨ (w ∈ D.erase x ∧ ForcedAt G U f P w))

/-- A single 5-colouring works for all the indicated pairs.
The stable set need not be a neighbourhood. -/
theorem separatorChain (rU : rk G U = 5) (st : Stable G D) (dis : Disjoint U D)
    (dx : x ∈ D) (six : rk G (U ∪ D) = 6) (ud : U ⊆ K) (dd : D.erase x ⊆ K)
    (m : Paint G K f P) (sz : P.card = 5) (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) :
    Chain G U D f P x i j := by
  let I : Finset ℕ := {i,j}
  let A := cells U f I ∪ forcedPart G U D f I
  have h : Paint G U f P := ⟨fun _ j => m.1 _ (ud j),fun _ j _ k => m.2 _ (ud j) _ (ud k)⟩
  have col := palette rU h sz
  have r : rk G A = I.card + 1 := paletteRank h st dis
    (insert_subset ip (singleton_subset_iff.mpr jp)) (by rw [six,sz])
  have sub : A.erase x ⊆ K := by
    intro w t
    obtain ⟨k,l⟩ := mem_erase.mp t
    exact (mem_union.mp l).elim (fun j => ud (mem_filter.mp j).1)
      (fun j => dd (mem_erase.mpr ⟨k,(partMem.mp j).1⟩))
  have p : Paint G (A.erase x) f I := by
    refine ⟨?_,fun _ j _ k => m.2 _ (sub j) _ (sub k)⟩
    intro w q
    rcases mem_union.mp (mem_of_mem_erase q) with g|g
    · exact (mem_filter.mp g).2
    by_contra no
    obtain ⟨u,hu,e,k⟩ := (partMem.mp g).2 (f w)
      (mem_sdiff.mpr ⟨by rw [col]; exact m.1 _ (sub q),no⟩)
    exact m.2 _ (sub q) _ (ud hu) e k.symm
  have high : I.card < rk G (insert x (A.erase x)) := by
    have t := rmono G (show A ⊆ insert x (A.erase x) by intro w l;simp [l];tauto)
    omega
  obtain ⟨u,v,e,g,k,l,q,t,o,d⟩ := linkedPath p.2 ne
    (noCut p (show i ∈ I by simp [I]) (show j ∈ I by simp [I]) high)
  have ep (w) (wq : w ∈ q.support) (e' : G.Adj x w) : w ∈ U := by
    rcases mem_union.mp (mem_of_mem_erase (d _ wq).1) with j|j
    · exact (mem_filter.mp j).1
    exact (st _ dx _ (partMem.mp j).1 e').elim
  refine ⟨u,ep _ q.start_mem_support e,v,ep _ q.end_mem_support g,e,g,k,l,q,t,o,?_⟩
  let Z := fun w => w ∈ U ∨ (w ∈ D.erase x ∧ ForcedAt G U f P w)
  have step (w) (hw : w ∈ q.support) (v) (hv : v ∈ q.support) (e' : G.Adj w v)
      (_ : Z w) : Z v := by
    rcases mem_union.mp (mem_of_mem_erase (d _ hv).1) with j'|j'
    · exact .inl (mem_filter.mp j').1
    obtain ⟨dv,yv⟩ := partMem.mp j'
    have wu : w ∈ U := by
      rcases mem_union.mp (mem_of_mem_erase (d _ hw).1) with a'|a'
      · exact (mem_filter.mp a').1
      exact (st _ (partMem.mp a').1 _ dv e').elim
    refine .inr ⟨mem_erase.mpr ⟨(mem_erase.mp (d _ hv).1).1,dv⟩,?_⟩
    intro c cp n
    by_cases r' : c ∈ I
    · have l' := (d w hw).2
      have m' := (d v hv).2
      have n' := p.2 _ (d w hw).1 _ (d v hv).1 e'
      simp only [I,mem_insert,mem_singleton] at r'
      exact ⟨w,wu,e'.symm,by grind⟩
    exact yv _ (mem_sdiff.mpr ⟨by rw [col];exact cp,r'⟩)
  exact fun _ j' => ⟨(d _ j').2,walkProp Z q (.inl (ep _ q.start_mem_support e)) step _ j'⟩

theorem oneChain (a : Scene G W U R z) (s : Side G R S) (b : y ∉ S)
    (m : Paint G (U ∪ (nb G R z \ {x,y})) f P) (sz : P.card = 5)
    (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) :
    Chain G U (nb G S z) f P x i j := by
  let D := nb G S z
  have du := subsetN G S z
  have st : Stable G D := fun _ k _ l => s.2.1 _ (du k) _ (du l)
  have h := (paste.mp m).1
  have col := palette a.tight h sz
  have base (w) (d : w ∈ D) (k : w ≠ x) : w ∈ nb G R z \ {x,y} := by
    obtain ⟨l,e⟩ := (nbMem G).mp d
    exact mem_sdiff.mpr ⟨(nbMem G).mpr ⟨s.1 l,e⟩,by
      simp only [mem_insert,mem_singleton]
      exact fun q => q.elim k (fun z' => b (z' ▸ l))⟩
  have dx : x ∈ D := by
    have k' := (sigMem G).mp (show x ∈ sig G U (nb G R z) f by
      rw [exactPair a s m sz];simp)
    have xx := ((nbMem G).mp k'.1).2
    have t' : x ∈ S := by
      by_contra no
      obtain ⟨v,w⟩ := saturated a s h.2 (by rw [col,sz])
      obtain ⟨w',u'⟩ := (sigMem G).mp w
      obtain ⟨v',e''⟩ := (nbMem G).mp w'
      have c : v ∈ sig G U (nb G R z) f :=
        (sigMem G).mpr ⟨(nbMem G).mpr ⟨s.1 v',e''⟩,u'⟩
      rw [exactPair a s m sz,mem_insert,mem_singleton] at c
      rcases c with rfl|rfl <;> contradiction
    exact (nbMem G).mpr ⟨t',xx⟩
  exact separatorChain a.tight st (Disjoint.mono_right (du.trans s.1) a.dis) dx
    (sideRank a s) subset_union_left (fun w k => mem_union_right _
      (base w (mem_erase.mp k).2 (mem_erase.mp k).1)) m sz ip jp ne

theorem twenty (a : Scene G W U R z) (s : Side G R S) (xs : x ∈ S) (ys : y ∉ S)
    (m : Paint G (U ∪ (nb G R z \ {x,y})) f P) (sz : P.card = 5) :
    ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      Chain G U (nb G S z) f P x i j ∧ Chain G U (nb G (R \ S) z) f P y i j := by
  intro i ip j jp ne
  exact ⟨oneChain a s ys m sz ip jp ne,oneChain a (switch s)
    (fun h => (mem_sdiff.mp h).2 xs) (by rw [pair_comm y x];exact m) sz ip jp ne⟩

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- A vertex can receive c without changing the painting of A. -/
def Free (G : SimpleGraph V) (A : Finset V) (f : V → ℕ) (v : V) (c : ℕ) :=
  ∀ u ∈ A, G.Adj v u → f u ≠ c

/-- Any simultaneous deletion of fitting vertices leaves a route;
this direction uses no non-splitting assumption. -/
theorem leftover (a : Scene G W U R z) (s : Side G R S) (_d : D ⊆ R)
    (m : Paint G (U ∪ D) f P) (sz : P.card = 5)
    (b : nb G (R \ D) z ⊆ {x,y}) (k : K ⊆ R \ D)
    (pre : ∀ u ∈ K, g u ∈ P ∧ Free G (U ∪ D) f u (g u))
    (good : Proper G K g) : Link G ((R \ D) \ K) z x y := by
  let A := U ∪ D
  have dis : Disjoint A K := by
    refine disjoint_left.mpr fun w j h => ?_
    obtain ⟨q,v⟩ := mem_sdiff.mp (k h)
    exact (mem_union.mp j).elim (fun t => disjoint_left.mp a.dis t q) v
  let F := fun u => if u ∈ A then f u else g u
  have left (u) (h : u ∈ A) : F u = f u := if_pos h
  have right (u) (h : u ∈ K) : F u = g u :=
    if_neg (fun j => disjoint_left.mp dis j h)
  have p : Paint G (A ∪ K) F P := by
    apply paste.mpr
    refine ⟨⟨fun u h => by rw [left _ h];exact m.1 _ h,?_⟩,⟨fun u h => by
      rw [right _ h];exact (pre _ h).1,?_⟩,?_⟩
    · intro u h v j e
      rw [left _ h,left _ j]
      exact m.2 _ h _ j e
    · intro u h v j e
      rw [right _ h,right _ j]
      exact good _ h _ j e
    · intro u h v j e
      rw [right _ h,left _ j]
      exact (pre _ h).2 _ j e
  have small := P83.cost p
  have r := P83.cover (G := G) (show W ⊆ A ∪ K ∪ insert z ((R \ D) \ K) by
    rw [a.total];intro w h;simp only [A,mem_union,mem_insert,mem_sdiff] at *;tauto)
  have big := a.big
  have t : nb G ((R \ D) \ K) z ⊆ {x,y} := by
    intro w h
    obtain ⟨j,l⟩ := (nbMem G).mp h
    exact b ((nbMem G).mpr ⟨(mem_sdiff.mp j).1,l⟩)
  exact twoLeft (onPart s (sdiff_subset.trans sdiff_subset)) t (by omega)

/-- Every missing colour can independently select one stable subset
of its availability graph. This includes either side in each component. -/
theorem simultaneous (a : Scene G W U R z) (s : Side G R S) (d : D ⊆ R)
    (m : Paint G (U ∪ D) f P) (sz : P.card = 5)
    (b : nb G (R \ D) z ⊆ {x,y}) (choice : ℕ → Finset V)
    (st : ∀ c ∈ P, Stable G (choice c))
    (ok : ∀ c ∈ P, ∀ v ∈ choice c, v ∈ R \ D ∧ Free G (U ∪ D) f v c) :
    Link G ((R \ D) \ P.biUnion choice) z x y := by
  have k : ∀ v ∈ P.biUnion choice, ∃ c ∈ P, v ∈ choice c :=
    fun _ h => mem_biUnion.mp h
  choose! g hg l using k
  exact leftover (g := g) a s d m sz b
    (fun _ i => (ok _ (hg _ i) _ (l _ i)).1)
    (fun _ i => ⟨hg _ i,(ok _ (hg _ i) _ (l _ i)).2⟩) (by
      intro u h v j e q
      have l' := l v j
      rw [← q] at l'
      exact st _ (hg _ h) _ (l _ h) _ l' e)

/-- Exterior colourings sharing their base must disagree along every
admissible cut separating their two sets of missing vertices.
The formulation permits an arbitrary common deletion L of rank ≤ 2. -/
theorem crossing (big : rk G W = 8) (sz : P.card = 5)
    (r : rk G J ≤ 2) (p : Paint G (W \ O) f P) (q : Paint G (W \ Q) g P)
    (h : ∀ v ∈ W \ J, v ∈ O → v ∈ K)
    (l : ∀ v ∈ W \ J, v ∈ K → v ∉ Q) :
    ∃ u ∈ (W \ J) ∩ K, ∃ v ∈ (W \ J) \ K, G.Adj u v ∧ g u = f v := by
  by_contra! no
  let F := fun v => if v ∈ K then g v else f v
  have a (u) (t : u ∈ W \ J) (k : u ∈ K) : u ∈ W \ Q :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp t).1,l _ t k⟩
  have b (u) (t : u ∈ W \ J) (k : u ∉ K) : u ∈ W \ O :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp t).1,fun j => k (h _ t j)⟩
  have fit : Paint G (W \ J) F P := by
    constructor
    · intro v j
      unfold F
      split_ifs with k
      · exact q.1 _ (a _ j k)
      · exact p.1 _ (b _ j k)
    intro u i v j e
    unfold F
    split_ifs with t k k
    · exact q.2 _ (a _ i t) _ (a _ j k) e
    · exact no _ (mem_inter.mpr ⟨i,t⟩) _ (mem_sdiff.mpr ⟨j,k⟩) e
    · exact (no _ (mem_inter.mpr ⟨j,k⟩) _ (mem_sdiff.mpr ⟨i,t⟩) e.symm).symm
    · exact p.2 _ (b _ i t) _ (b _ j k) e
  have v := P83.cost fit
  have t := P83.cover (G := G) (show W ⊆ W \ J ∪ J by
    intro u i;simp only [mem_sdiff,mem_union];tauto)
  omega

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- Entire traces of (possibly different) routes are saturated in each side.
Here the initial painting may have no extension to the exterior. -/
theorem sideTrace (a : Scene G W U R z) (s : Side G R S)
    (h : Proper G U f) (sz : (U.image f).card ≤ 5) :
    ∃ x y, ∃ p : G.Walk x y, Route G R z p ∧
      p.support.toFinset ∩ S ⊆ sig G U R f ∩ S := by
  let D := S \ sig G U S f
  have b := balance a (show D ⊆ R from sdiff_subset.trans s.1)
  have c := absorb G h s.2.1 (Disjoint.mono_right s.1 a.dis)
  change rk G (U ∪ D) ≤ _ at c
  obtain ⟨u,v,q,t,d⟩ := routeOfHigh s (show insert z (R \ D) ⊆ insert z R from
    insert_subset_insert _ sdiff_subset) (by omega)
  refine ⟨u,v,q,t,?_⟩
  intro w i
  obtain ⟨e,j⟩ := mem_inter.mp i
  have k := List.mem_toFinset.mp e
  have r := t.2.2.2.2 w k
  have n : w ≠ z := fun eq => a.outR (eq ▸ r)
  have m := (mem_sdiff.mp ((mem_insert.mp (d _ k)).resolve_left n)).2
  have y : w ∈ sig G U S f := of_not_not fun l => m (mem_sdiff.mpr ⟨j,l⟩)
  exact mem_inter.mpr ⟨(sigMem G).mpr ⟨r,((sigMem G).mp y).2⟩,j⟩

theorem traceSize (a : Scene G W U R z) (s : Side G R S)
    (h : Proper G U f) (sz : (U.image f).card ≤ 5)
    {p : G.Walk x y} (t : Shortest G R z p) :
    (p.support.toFinset ∩ S).card ≤ (sig G U R f ∩ S).card := by
  obtain ⟨u,v,q,l,m⟩ := sideTrace a s h sz
  have k := card_le_card m
  have r := half s t.1
  have j := half s l
  have n := t.2 u v q l
  omega

theorem lengthFloor (a : Scene G W U R z) (s : Side G R S)
    (h : Proper G U f) (sz : (U.image f).card ≤ 5)
    {p : G.Walk x y} (t : Shortest G R z p) :
    p.length + 1 ≤ (sig G U R f).card := by
  have b := traceSize a s h sz t
  have c := traceSize a (switch s) h sz t
  have i := half s t.1
  have j := half (switch s) t.1
  have k : sig G U R f ∩ (R \ S) = sig G U R f \ S := by
    ext w
    simp only [mem_inter,mem_sdiff,sigMem]
    tauto
  rw [k] at c
  have u := card_inter_add_card_sdiff (sig G U R f) S
  omega

theorem exactShortest (a : Scene G W U R z) (s : Side G R S)
    (h : Proper G U f) (sz : (U.image f).card ≤ 5)
    {p : G.Walk x y} (t : Shortest G R z p)
    (sub : sig G U R f ⊆ p.support.toFinset) :
    sig G U R f = p.support.toFinset := by
  apply eq_of_subset_of_card_le sub
  rw [List.toFinset_card_of_nodup t.1.2.2.1.support_nodup,length_support]
  exact lengthFloor a s h sz t

/-- To fix the pair before minimization, first enlarge U by the other neighbours.
The theorem below applies to either choice of domain. -/
theorem outsideShortest (a : Scene G W U R z) (s : Side G R S)
    {p : G.Walk x y} (t : Shortest G R z p)
    (m : Paint G (W \ insert z p.support.toFinset) f P) (sz : P.card = 5) :
    sig G U R f = p.support.toFinset := by
  have sub : U ⊆ W \ insert z p.support.toFinset := by
    rw [a.total]
    intro w i
    refine mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_left _ i),?_⟩
    intro j
    rcases mem_insert.mp j with rfl|k
    · exact a.outU i
    exact disjoint_left.mp a.dis i (t.1.2.2.2.2 _ (List.mem_toFinset.mp k))
  have b : Paint G U f P := ⟨fun _ k => m.1 _ (sub k),fun _ k _ l => m.2 _ (sub k) _ (sub l)⟩
  have eq := palette a.tight b sz
  apply exactShortest a s b.2 (by rw [eq,sz]) t
  intro w j
  obtain ⟨r,h⟩ := (sigMem G).mp j
  by_contra no
  have g : w ∈ W \ insert z p.support.toFinset := by
    rw [a.total]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ r),fun k =>
      (mem_insert.mp k).elim (fun l => a.outR (l ▸ r)) no⟩
  obtain ⟨u,i,e,d⟩ := h (f w) (by rw [eq];exact m.1 _ g)
  exact m.2 _ g _ (sub i) e d.symm

omit [Fintype V] in
theorem enlarge (a : Scene G W U R z) (d : D ⊆ R) (lo : rk G (U ∪ D) = 5) :
    Scene G W (U ∪ D) (R \ D) z := by
  refine ⟨a.big,?_,disjoint_left.mpr ?_,fun h =>
    (mem_union.mp h).elim a.outU (fun j => a.outR (d j)),
    fun t => a.outR (mem_sdiff.mp t).1,lo⟩
  · rw [a.total,union_assoc,union_sdiff_of_subset d]
  intro u h k
  obtain ⟨i,j⟩ := mem_sdiff.mp k
  exact (mem_union.mp h).elim (fun t => disjoint_left.mp a.dis t i) j

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- Any stable cut meeting the deleted route only in w suffices. -/
theorem cutChains (a : Scene G W U R z) (s : Side G R S)
    (m : Paint G (W \ insert z Q) f P) (sz : P.card = 5) (qr : Q ⊆ R)
    (d : D ⊆ S) (wD : w ∈ D) (only : D.erase w ⊆ R \ Q)
    (kill : rk G (insert z (R \ D)) ≤ 2) :
    ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Chain G U D f P w i j := by
  have st : Stable G D := fun _ h _ k => s.2.1 _ (d h) _ (d k)
  have b := balance a (d.trans s.1)
  have h := a.tight
  have c := runion G U D
  have l := stableLow G st
  have uu : U ⊆ W \ insert z Q := by
    rw [a.total]
    exact fun u t => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_left _ t),fun r =>
      (mem_insert.mp r).elim (fun e => a.outU (e ▸ t))
      (fun j => disjoint_left.mp a.dis t (qr j))⟩
  have dd : D.erase w ⊆ W \ insert z Q := by
    rw [a.total]
    intro u t
    obtain ⟨r,k⟩ := mem_sdiff.mp (only t)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ r),
      fun j => (mem_insert.mp j).elim (fun e => a.outR (e ▸ r)) k⟩
  exact fun _ i _ j ne => separatorChain h st (Disjoint.mono_right (d.trans s.1) a.dis)
    wD (by omega) uu dd m sz i j ne

/-- Ten two-colour connections at EVERY position of the shortest path.
No connector is an internal vertex of that path. For the other side
apply this theorem with the complementary side. -/
theorem allPositions (a : Scene G W U R z) (s : Side G R S)
    {p : G.Walk x y} (t : Shortest G R z p)
    (m : Paint G (W \ insert z p.support.toFinset) f P) (sz : P.card = 5)
    (wq : w ∈ p.support.toFinset ∩ S) :
    ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      Chain G U (insert w (S \ p.support.toFinset)) f P w i j := by
  let Q := p.support.toFinset
  let D := insert w (S \ Q)
  obtain ⟨k,b⟩ := mem_inter.mp wq
  have qr : Q ⊆ R := fun _ h => t.1.2.2.2.2 _ (List.mem_toFinset.mp h)
  have only : D.erase w ⊆ R \ Q := by
    intro v h
    obtain ⟨u,j⟩ := mem_erase.mp h
    obtain ⟨r,l⟩ := mem_sdiff.mp ((mem_insert.mp j).resolve_left u)
    exact mem_sdiff.mpr ⟨s.1 r,l⟩
  apply cutChains a s m sz qr (insert_subset b sdiff_subset) (mem_insert_self _ _) only
  by_contra! hi
  have j := (minSides s a.outR t).2 _ (insert_subset_insert z sdiff_subset) hi
  have r : z ∉ S := fun h => a.outR (s.1 h)
  rw [insert_inter_of_notMem r,insert_inter_of_notMem r] at j
  have sub : (R \ D) ∩ S ⊆ (Q ∩ S).erase w := by
    intro v h
    obtain ⟨t',u⟩ := mem_inter.mp h
    have n := (mem_sdiff.mp t').2
    exact mem_erase.mpr ⟨fun e => n (mem_insert.mpr (.inl e)),
      mem_inter.mpr ⟨of_not_not (fun k' => n (mem_insert_of_mem (mem_sdiff.mpr ⟨u,k'⟩))),u⟩⟩
  exact (card_erase_lt_of_mem wq).not_ge (j.trans (card_le_card sub))

/-- In the stable neighbourhood case a signature itself contains a link.
No exterior extension is needed. -/
theorem containsLink (a : Scene G W U R z) (s : Side G R S)
    (h : Proper G U f) (sz : (U.image f).card ≤ 5) (st : Stable G (nb G R z)) :
    ∃ x ∈ sig G U (nb G R z) f, ∃ y ∈ sig G U (nb G R z) f, Link G R z x y := by
  let D := nb G R z \ sig G U (nb G R z) f
  have sub := subsetN G R z
  have k := absorb G h st (Disjoint.mono_right sub a.dis)
  have t := balance a (show D ⊆ R from sdiff_subset.trans sub)
  change rk G (U ∪ D) ≤ _ at k
  obtain ⟨u,v,p,q⟩ := shortestExists (onPart s (show R \ D ⊆ R from sdiff_subset))
    (by omega : 3 ≤ rk G (insert z (R \ D)))
  have b (w) (i : w ∈ p.support) (e : G.Adj z w) : w ∈ sig G U (nb G R z) f := by
    obtain ⟨j,r⟩ := mem_sdiff.mp (q.1.2.2.2.2 _ i)
    exact of_not_not fun l => r (mem_sdiff.mpr ⟨(nbMem G).mpr ⟨j,e⟩,l⟩)
  exact ⟨_,b _ p.start_mem_support q.1.1,_,b _ p.end_mem_support q.1.2.1,
    liftLink (shortLink q) sdiff_subset⟩

end E628.P86


namespace E628.P86
open Finset Block P83 P84 P85 Matched Partners Derived03 SimpleGraph SimpleGraph.Walk
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W F A K D H U R S O Q X Y J N T : Finset V} {z u v w x y : V}
  {f g : V → ℕ} {P B I : Finset ℕ} {i j : ℕ}

/-- This base does not change with the private point z, the compatible
core or the shortest cycle. -/
theorem privateScene (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (s : D ⊆ A) (d : Bad G F D) (j : z ∈ D) :
    Scene G W (W \ (F ∪ D)) (F ∪ D.erase z) z := by
  have dw := s.trans t.aw
  have i := union_subset t.fw (dw.trans sdiff_subset)
  have l : z ∉ F := (mem_sdiff.mp (dw j)).2
  have m : z ∈ F ∪ D := mem_union_right _ j
  refine ⟨t.big,?_,disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2
      (union_subset_union (Subset.refl F) (erase_subset z D) k)),
    fun k => (mem_sdiff.mp k).2 m,fun k => (mem_union.mp k).elim l (notMem_erase _ _),
    (obstructionCost t n s d).2⟩
  rw [← union_insert,← union_insert,insert_erase j,sdiff_union_of_subset i]

/-- Equality of the full signature, at once on D and on the free strip. -/
theorem privateExact (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (s : D ⊆ A) (d : Bad G F D) (j : z ∈ D) (b : Side G (F ∪ D.erase z) S)
    {p : G.Walk x y} (q : Shortest G (F ∪ D.erase z) z p)
    (m : Paint G (W \ insert z p.support.toFinset) f P) (sz : P.card = 5) :
    sig G (W \ (F ∪ D)) (F ∪ D) f = insert z p.support.toFinset := by
  let U := W \ (F ∪ D)
  let R := F ∪ D.erase z
  have a := privateScene t n s d j
  have h := outsideShortest a b q m sz
  have eq : F ∪ D = insert z R := by rw [show insert z R = F ∪ D by
    unfold R;rw [← union_insert,insert_erase j]]
  have v : U ⊆ W \ insert z p.support.toFinset := by
    intro u k
    obtain ⟨w,r⟩ := mem_sdiff.mp k
    rw [eq] at r
    exact mem_sdiff.mpr ⟨w,fun g => r (insert_subset_insert z
      (show p.support.toFinset ⊆ R from
        fun _ l => q.1.2.2.2.2 _ (List.mem_toFinset.mp l)) g)⟩
  have col : Paint G U f P := ⟨fun _ k => m.1 _ (v k),fun _ k _ l => m.2 _ (v k) _ (v l)⟩
  have high := P83.cover (G := G) (show W ⊆ U ∪ {z} ∪ R by
    rw [a.total];intro w k;simp only [R,U,mem_union,mem_insert,mem_singleton] at *;tauto)
  have l := d.2 z j
  have r := a.big
  change rk G R ≤ 2 at l
  have dis : Disjoint U {z} := disjoint_singleton_right.mpr a.outU
  obtain ⟨w,g⟩ := (transfer (U := U) a.tight.ge dis (by simp [Stable])).mp (by omega)
    f col.2 (by rw [palette a.tight col sz,sz])
  obtain ⟨u,k⟩ := (sigMem G).mp g
  obtain rfl := mem_singleton.mp u
  change sig G U (F ∪ D) f = _
  rw [eq,← h]
  ext v
  simp only [sigMem,mem_insert]
  by_cases e : v = w
  · subst v
    exact iff_of_true ⟨.inl rfl,k⟩ (.inl rfl)
  tauto

/-- Minimal covers need not be stable for the exact rank statement. -/
theorem minimalCover (a : Scene G W U R z) (s : Side G R S) (n : ¬ Split G W 6 3)
    (k : K ⊆ nb G R z) (cov : Covers G R z K)
    (mn : ∀ w ∈ K, ¬ Covers G R z (K.erase w)) :
    rk G (U ∪ K) = 6 ∧ (∀ w ∈ K, rk G (U ∪ K.erase w) = 5) ∧
      ∀ H ⊆ U ∪ K, Critical G H 6 → K ⊆ H := by
  have r := (coverRank a s n k).mp cov
  have t := a.tight
  have l (w) (h : w ∈ K) : rk G (U ∪ K.erase w) = 5 := by
    have i := (coverRank a s n ((erase_subset w K).trans k)).not.mp (mn _ h)
    have j := rmono G (show U ⊆ U ∪ K.erase w from subset_union_left)
    omega
  refine ⟨?_,l,?_⟩
  · have h : K.Nonempty := by
      by_contra! empty
      rw [empty,union_empty] at r
      omega
    obtain ⟨v,q⟩ := h
    have i := l _ q
    have b := P83.cover (G := G) (show U ∪ K ⊆ U ∪ K.erase v ∪ {v} by
      intro u j;simp only [mem_union,mem_erase,mem_singleton] at *;tauto)
    have g := stableLow G (show Stable G {v} by simp [Stable])
    omega
  intro H h c w j
  by_contra no
  have sub : H ⊆ U ∪ K.erase w := by
    intro u g
    exact (mem_union.mp (h g)).elim (mem_union_left _) fun f =>
      mem_union_right _ (mem_erase.mpr ⟨fun e => no (e ▸ g),f⟩)
  have hi := rmono G sub
  rw [c.1,l w j] at hi
  omega

omit [Fintype V] in
theorem loss (a : Scene G W U R z) (d : D ⊆ R)
    (least : ∀ J ⊆ W, 6 ≤ rk G J → U.card + 1 ≤ J.card)
    (sub : H ⊆ U ∪ D) (hi : 6 ≤ rk G H) : (U \ H).card + 1 ≤ D.card := by
  have w : U ∪ D ⊆ W := by
    rw [a.total]; exact (union_subset_union (Subset.refl _) d).trans (subset_insert _ _)
  have c := least _ (sub.trans w) hi
  have i : H ⊆ U ∩ H ∪ D := by
    intro x j
    exact (mem_union.mp (sub j)).elim (fun k => mem_union_left _ (mem_inter.mpr ⟨k,j⟩))
      (mem_union_right _)
  have l := (card_le_card i).trans (card_union_le _ _)
  have t := card_inter_add_card_sdiff U H
  omega

end E628.P86



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

/- A fixed palette, whether or not every name is needed. -/
omit [DecidableEq V] in
theorem paletteExists (h : rk G X ≤ P.card) : ∃ f, Paint G X f P := by
  obtain ⟨g,p,n⟩ := (color_minimum G X).1
  change (X.image g).card = rk G X at n
  obtain ⟨T',t,ct⟩ := exists_subset_card_eq (n.le.trans h)
  let e : ↥(X.image g) ≃ ↥T' := equivOfCardEq ct.symm
  let b (x : V) := if j : g x ∈ X.image g then (e ⟨g x,j⟩).val else 0
  refine ⟨b,fun x hx => ?_,fun x hx y hy a hxy => ?_⟩
  · dsimp only [b]; rw [dif_pos (mem_image_of_mem g hx)]
    exact t (Subtype.property _)
  · dsimp only [b] at hxy
    rw [dif_pos (mem_image_of_mem g hx),dif_pos (mem_image_of_mem g hy)] at hxy
    exact p _ hx _ hy a (congrArg Subtype.val (e.injective (Subtype.ext hxy)))

omit [Fintype V] [DecidableEq V] in
theorem restrictPaint (p : Paint G X f P) (s : B ⊆ X) : Paint G B f P :=
  ⟨fun _ h => p.1 _ (s h),fun _ h _ k => p.2 _ (s h) _ (s k)⟩

/-- The partition into colour classes, independent of colour names. -/
def pattern (B : Finset V) (f : V → ℕ) : Finset (V × V) :=
  (B ×ˢ B).filter fun v => f v.1 = f v.2

omit [Fintype V] [DecidableEq V] in
theorem patternIff : pattern B f = pattern B g ↔
    ∀ x ∈ B, ∀ y ∈ B, f x = f y ↔ g x = g y := by
  constructor
  · intro h x hx y hy
    have e : (x,y) ∈ pattern B f ↔ (x,y) ∈ pattern B g := by rw [h]
    simpa [pattern,hx,hy] using e
  · intro h
    ext ⟨x,y⟩
    simp only [pattern,mem_filter,mem_product]
    exact and_congr_right fun a => h _ a.1 _ a.2

omit [Fintype V] [DecidableEq V] in
theorem rename (p : Paint G X f P) (q : Paint G Y g I)
    (b : B ⊆ X) (c : B ⊆ Y) (e : pattern B f = pattern B g) (sz : I.card = P.card) :
    ∃ h, Paint G Y h P ∧ ∀ x ∈ B, h x = f x := by
  let E : ↥I ≃ ↥P := equivOfCardEq sz
  have pick (i : ↥(B.image g)) : ∃ x ∈ B, g x = i.val := mem_image.mp i.property
  choose t ht kt using pick
  let a (i : ↥(B.image g)) : ↥P := E ⟨i.val,kt i ▸ q.1 _ (c (ht i))⟩
  let d (i : ↥(B.image g)) : ↥P := ⟨f (t i),p.1 _ (b (ht i))⟩
  have ia : Function.Injective a := by
    intro i j h
    have e₁ := congrArg Subtype.val (E.injective h)
    exact Subtype.ext e₁
  have id' : Function.Injective d := by
    intro i j h
    have l := (patternIff.mp e _ (ht i) _ (ht j)).mp (congrArg Subtype.val h)
    exact Subtype.ext ((kt i).symm.trans (l.trans (kt j)))
  obtain ⟨σ,s⟩ := Equiv.Perm.exists_extending_pair a d ia id'
  let h (x : V) := if j : g x ∈ I then (σ (E ⟨g x,j⟩)).val else 0
  refine ⟨h,⟨fun x k => ?_,fun x u y v adj eq => ?_⟩,fun x k => ?_⟩
  · dsimp only [h]; rw [dif_pos (q.1 x k)]
    exact Subtype.property _
  · dsimp only [h] at eq
    rw [dif_pos (q.1 x u),dif_pos (q.1 y v)] at eq
    exact q.2 x u y v adj (congrArg Subtype.val (E.injective (σ.injective (Subtype.ext eq))))
  · let i : ↥(B.image g) := ⟨g x,mem_image_of_mem _ k⟩
    dsimp only [h]; rw [dif_pos (q.1 x (c k))]
    change (σ (a i)).val = f x
    rw [s i]
    exact (patternIff.mp e _ (ht i) _ k).mpr (kt i)

omit [Fintype V] in
theorem joinPaint (p : Paint G X f P) (q : Paint G Y g P)
    (eq : ∀ x ∈ X, x ∈ Y → f x = g x)
    (clean : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, G.Adj x y → f x ≠ g y) :
    ∃ h, Paint G (X ∪ Y) h P := by
  let h (x : V) := if x ∈ X then f x else g x
  have lf (x) (t : x ∈ X) : h x = f x := if_pos t
  have rg (x) (t : x ∈ Y) : h x = g x := by
    by_cases u : x ∈ X
    · exact (lf x u).trans (eq x u t)
    exact if_neg u
  have mix (x) (u : x ∈ X) (y) (v : y ∈ Y) (a : G.Adj x y) : h x ≠ h y := by
    by_cases r : x ∈ Y
    · rw [rg _ r,rg _ v]; exact q.2 x r y v a
    by_cases s : y ∈ X
    · rw [lf _ u,lf _ s]; exact p.2 x u y s a
    rw [lf _ u,rg _ v]
    exact clean x (mem_sdiff.mpr ⟨u,r⟩) y (mem_sdiff.mpr ⟨v,s⟩) a
  refine ⟨h,fun x u => ?_,fun x u y v a => ?_⟩
  · rcases mem_union.mp u with t|t
    · rw [lf _ t]; exact p.1 x t
    · rw [rg _ t]; exact q.1 x t
  rcases mem_union.mp u with t|t <;> rcases mem_union.mp v with r|r
  · rw [lf _ t,lf _ r]; exact p.2 _ t _ r a
  · exact mix _ t _ r a
  · exact (mix _ r _ t a.symm).symm
  · rw [rg _ t,rg _ r]; exact q.2 _ t _ r a

/-- Arbitrary equal-sized palettes on the two sides. -/
theorem shared (p : Paint G X f P) (q : Paint G Y g I)
    (e : pattern (X ∩ Y) f = pattern (X ∩ Y) g) (sz : I.card = P.card)
    (sep : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, ¬ G.Adj x y) : rk G (X ∪ Y) ≤ P.card := by
  obtain ⟨h,r,m⟩ := rename p q inter_subset_left inter_subset_right e sz
  obtain ⟨_,a⟩ := joinPaint p r (fun _ u v => (m _ (mem_inter.mpr ⟨u,v⟩)).symm)
    (fun _ u _ v adj => False.elim (sep _ u _ v adj))
  exact P83.cost a

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

/-- No edges between the two exclusive parts of a cover. -/
def Separated (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, ¬ G.Adj x y

/-- Two private palettes can be discarded separately. Only the retained
overlap must induce the same partition in both colourings. -/
theorem windowBound (p : Paint G X f P) (q : Paint G Y g P)
    (sep : Separated G X Y) (a : I ⊆ P) (b : K ⊆ P) (c : K.card = I.card)
    (compat : ∀ x ∈ X ∩ Y, f x ∈ I → g x ∈ K →
      ∀ y ∈ X ∩ Y, f y ∈ I → g y ∈ K → (f x = f y ↔ g x = g y)) :
    rk G (X ∪ Y) ≤ I.card + (P.card - I.card) + (P.card - K.card) := by
  let A := X.filter (fun v => f v ∉ I)
  let D := Y.filter (fun v => g v ∉ K)
  let E := X \ (A ∪ D)
  let F := Y \ (A ∪ D)
  have ca : rk G A ≤ P.card - I.card := by
    rw [← card_sdiff_of_subset a]
    exact P83.cost (f := f) ⟨fun x h =>
      mem_sdiff.mpr ⟨p.1 _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun _ t _ u => p.2 _ (mem_filter.mp t).1 _ (mem_filter.mp u).1⟩
  have cd : rk G D ≤ P.card - K.card := by
    rw [← card_sdiff_of_subset b]
    exact P83.cost (f := g) ⟨fun x h =>
      mem_sdiff.mpr ⟨q.1 _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun _ t _ u => q.2 _ (mem_filter.mp t).1 _ (mem_filter.mp u).1⟩
  have ue : Paint G E f I := by
    refine ⟨fun x h => ?_,(restrictPaint p (show E ⊆ X from sdiff_subset)).2⟩
    exact of_not_not fun n => (mem_sdiff.mp h).2
      (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp h).1,n⟩))
  have vf : Paint G F g K := by
    refine ⟨fun x h => ?_,(restrictPaint q (show F ⊆ Y from sdiff_subset)).2⟩
    exact of_not_not fun n => (mem_sdiff.mp h).2
      (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp h).1,n⟩))
  have pat : pattern (E ∩ F) f = pattern (E ∩ F) g := by
    apply patternIff.mpr
    have sub : E ∩ F ⊆ X ∩ Y := inter_subset_inter sdiff_subset sdiff_subset
    intro x hx y hy
    exact compat x (sub hx) (ue.1 _ (mem_inter.mp hx).1) (vf.1 _ (mem_inter.mp hx).2)
      y (sub hy) (ue.1 _ (mem_inter.mp hy).1) (vf.1 _ (mem_inter.mp hy).2)
  have h := shared ue vf pat c (by
    intro x hx y hy
    apply sep x _ y _
    · simp only [E,F,mem_sdiff] at hx; simp only [mem_sdiff]; tauto
    · simp only [E,F,mem_sdiff] at hy; simp only [mem_sdiff]; tauto)
  have big := P83.cover (G := G) (show X ∪ Y ⊆ (E ∪ F) ∪ A ∪ D by
    intro x hx; simp only [E,F,mem_sdiff,mem_union] at *; tauto)
  have mid := runion G (E ∪ F) A
  omega

theorem partialObstruction (big : rk G (X ∪ Y) = 8) (n : ¬ Split G (X ∪ Y) 6 3)
    (left : 3 ≤ rk G (X \ Y)) (right : 3 ≤ rk G (Y \ X))
    (sep : Separated G X Y) (size : P.card = 5) :
    (∃ f, Paint G X f P) ∧ (∃ g, Paint G Y g P) ∧
    ∀ f g, Paint G X f P → Paint G Y g P → ∀ I ⊆ P, I.card = 3 →
      ∀ K ⊆ P, K.card = 3 →
      ∃ x ∈ X ∩ Y, f x ∈ I ∧ g x ∈ K ∧
      ∃ y ∈ X ∩ Y, f y ∈ I ∧ g y ∈ K ∧ ¬ (f x = f y ↔ g x = g y) := by
  have ox := lowOutside G n (show Y \ X ⊆ X ∪ Y from sdiff_subset.trans subset_union_right) right
  have oy := lowOutside G n (show X \ Y ⊆ X ∪ Y from sdiff_subset.trans subset_union_left) left
  rw [show (X ∪ Y) \ (Y \ X) = X by ext; simp only [mem_sdiff,mem_union];tauto] at ox
  rw [show (X ∪ Y) \ (X \ Y) = Y by ext; simp only [mem_sdiff,mem_union];tauto] at oy
  refine ⟨paletteExists (by omega),paletteExists (by omega),?_⟩
  intro f g p q I a i K b j
  by_contra! no
  have z := windowBound p q sep a b (j.trans i.symm) no
  omega

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

/-- Universal implication and conditional converse. -/
theorem matrixCell (big : rk G W = 8) (s : Z ⊆ W) :
    (rk G (W \ Z) ≤ 5 → 3 ≤ rk G Z) ∧
    (¬ Split G W 6 3 → 3 ≤ rk G Z → rk G (W \ Z) ≤ 5) := by
  constructor
  · have a := runion G (W \ Z) Z
    rw [sdiff_union_of_subset s] at a
    omega
  · exact fun n r => Nat.le_of_lt_succ (lowOutside G n s r)

/-- A rectangle cover indexed by the colour partitions of B.
No separation is needed in the forward direction. -/
theorem rectangle (r : X ∩ Y = B) (sep : Separated G X Y) :
    rk G (X ∪ Y) ≤ P.card ↔
    ∃ π, (∃ f, Paint G X f P ∧ pattern B f = π) ∧
         (∃ g, Paint G Y g P ∧ pattern B g = π) := by
  constructor
  · intro a
    obtain ⟨h,p⟩ := paletteExists a
    exact ⟨_,⟨h,restrictPaint p subset_union_left,rfl⟩,⟨h,restrictPaint p subset_union_right,rfl⟩⟩
  rintro ⟨π,⟨f,p,v⟩,g,q,u⟩
  exact shared p q (by rw [r,v,u]) rfl sep

/-- A zero entry bars this pair of boundary patterns. -/
theorem crossZero (big : rk G W = 8) (sz : P.card = 5)
    (p : Paint G X f P) (q : Paint G Y g P) (sep : Separated G X Y)
    (b : rk G (W \ (X ∪ Y)) ≤ 2) :
    pattern (X ∩ Y) f ≠ pattern (X ∩ Y) g := by
  intro e
  have r := shared p q e rfl sep
  have h := P83.cover (G := G) (show W ⊆ (X ∪ Y) ∪ (W \ (X ∪ Y)) by
    intro x t; simp only [mem_union,mem_sdiff];tauto)
  omega

/-- A fooling set with either crossed orientation allowed.
The same upper bound applies to any subfamily. -/
theorem rectangleCount {ι : Type} [DecidableEq ι] {s : Finset ι}
    {L' R' : ι → Finset V} {Ω : Finset (Finset (V × V))}
    (big : rk G W = 8) (sz : P.card = 5) (n : ¬ Split G W 6 3)
    (sub : ∀ i ∈ s, L' i ∪ R' i ⊆ W)
    (pos : ∀ i ∈ s, 3 ≤ rk G (W \ (L' i ∪ R' i)))
    (bd : ∀ i ∈ s, ∀ j ∈ s, L' i ∩ R' j = B)
    (sep : ∀ i ∈ s, ∀ j ∈ s, Separated G (L' i) (R' j))
    (neg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      rk G (W \ (L' i ∪ R' j)) ≤ 2 ∨ rk G (W \ (L' j ∪ R' i)) ≤ 2)
    (lim : ∀ i ∈ s, ∀ f, Paint G (L' i ∪ R' i) f P → pattern B f ∈ Ω) :
    s.card ≤ Ω.card := by
  have havePaint (i : ↥s) : ∃ f, Paint G (L' i ∪ R' i) f P := by
    have a := lowOutside G n sdiff_subset (pos i i.property)
    rw [Finset.sdiff_sdiff_eq_self (sub i i.property)] at a
    exact paletteExists (by omega)
  choose f' pf using havePaint
  let u (i : ↥s) := pattern B (f' i)
  have diff (i j : ↥s) (e : rk G (W \ (L' i ∪ R' j)) ≤ 2) : u i ≠ u j := by
    have d := crossZero big sz (restrictPaint (pf i) subset_union_left)
      (restrictPaint (pf j) subset_union_right) (sep _ i.property _ j.property) e
    rw [bd _ i.property _ j.property] at d
    exact d
  have inj : Function.Injective u := by
    intro i j h
    by_contra k
    rcases neg _ i.property _ j.property (fun v => k (Subtype.ext v)) with r|r
    · exact diff i j r h
    exact diff j i r h.symm
  have h : univ.image u ⊆ Ω := by
    intro a e
    obtain ⟨v,_,rfl⟩ := mem_image.mp e
    exact lim v v.property _ (pf v)
  have j := card_le_card h
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at j
  exact j

/-- Move both disagreements and an arbitrary vertex cover of all remaining
conflicts into the missing part. No hypothesis of separation or NS. -/
theorem charged (big : rk G W = 8) (sz : P.card = 5) (p : Paint G X f P)
    (q : Paint G Y g P) (eq : ∀ v ∈ X ∩ Y, v ∉ D → f v = g v)
    (cc : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, G.Adj x y → f x = g y → x ∈ D ∨ y ∈ D) :
    3 ≤ rk G ((W \ (X ∪ Y)) ∪ D) := by
  have e (v) (i : v ∈ X \ D) (j : v ∈ Y \ D) : f v = g v :=
    eq v (mem_inter.mpr ⟨(mem_sdiff.mp i).1,(mem_sdiff.mp j).1⟩) (mem_sdiff.mp i).2
  have c : ∀ x ∈ (X \ D) \ (Y \ D), ∀ y ∈ (Y \ D) \ (X \ D), G.Adj x y → f x ≠ g y := by
    intro x i y j a t
    simp only [mem_sdiff] at i j
    have r := cc x (mem_sdiff.mpr (by tauto)) y (mem_sdiff.mpr (by tauto)) a t
    tauto
  obtain ⟨_,h⟩ := joinPaint (restrictPaint p sdiff_subset) (restrictPaint q sdiff_subset) e c
  have a := P83.cost h
  have u := P83.cover (G := G)
    (show W ⊆ (X \ D) ∪ (Y \ D) ∪ ((W \ (X ∪ Y)) ∪ D) by
      intro x t;simp only [mem_union,mem_sdiff];tauto)
  omega

theorem projected (big : rk G W = 8) (sz : P.card = 5)
    (p : Paint G X f P) (q : Paint G Y g P) (sep : Separated G X Y)
    (h : rk G ((W \ (X ∪ Y)) ∪ D) ≤ 2) :
    pattern ((X ∩ Y) \ D) f ≠ pattern ((X ∩ Y) \ D) g := by
  intro a
  obtain ⟨u,v,t⟩ := rename p q (sdiff_subset.trans inter_subset_left)
    (sdiff_subset.trans inter_subset_right) a rfl
  have hi := charged big sz p v (fun x i j => (t x (mem_sdiff.mpr ⟨i,j⟩)).symm)
    (fun _ i _ j e => False.elim (sep _ i _ j e))
  omega

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem factorSize (s : X ⊆ B) (h : pattern B f = pattern B g) :
    (X.image f).card ≤ (X.image g).card := by
  have k (i : ↥(X.image f)) : ∃ v ∈ X, f v = i.val := mem_image.mp i.property
  choose t ht eq using k
  let a (i : ↥(X.image f)) := g (t i)
  have inj : Function.Injective a := by
    intro i j e
    have u := (patternIff.mp h _ (s (ht i)) _ (s (ht j))).mpr e
    exact Subtype.ext ((eq i).symm.trans (u.trans (eq j)))
  have l : univ.image a ⊆ X.image g := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (ht v)
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_coe] using card_le_card l

omit [Fintype V] [DecidableEq V] in
theorem saturatedIff {x : V} (h : x ∈ R) :
    x ∈ sig G U R f ↔ U.image f ⊆ (nb G U x).image f := by
  rw [sigMem]
  constructor
  · intro k c hc
    obtain ⟨y,t,e,a⟩ := k.2 _ hc
    exact mem_image.mpr ⟨_,(nbMem G).mpr ⟨t,e⟩,a⟩
  · intro k
    refine ⟨h,fun i hi => ?_⟩
    obtain ⟨y,t,a⟩ := mem_image.mp (k hi)
    exact ⟨y,((nbMem G).mp t).1,((nbMem G).mp t).2,a⟩

omit [Fintype V] in
theorem traceMono (bound : ∀ x ∈ T, nb G U x ⊆ B)
    (sz : (U.image g).card ≤ (U.image f).card) (h : pattern B f = pattern B g) :
    sig G U R f ∩ T ⊆ sig G U R g ∩ T := by
  intro x e
  obtain ⟨m,t⟩ := mem_inter.mp e
  have xr := ((sigMem G).mp m).1
  have sm := (saturatedIff xr).mp m
  have sub : nb G U x ⊆ U := fun _ z => ((nbMem G).mp z).1
  have a := eq_of_subset_of_card_le (image_mono g sub)
    (sz.trans ((card_le_card sm).trans (factorSize (bound x t) h)))
  exact mem_inter.mpr ⟨(saturatedIff xr).mpr a.ge,t⟩

omit [Fintype V] in
theorem traceCount {ι : Type} [DecidableEq ι] (s : Finset ι)
    (O : ι → Finset V) (c : ι → V → ℕ) (bound : ∀ x ∈ T, nb G U x ⊆ B)
    (sz : ∀ i ∈ s, (U.image (c i)).card = 5)
    (eq : ∀ i ∈ s, sig G U R (c i) = O i)
    (distinct : ∀ i ∈ s, ∀ j ∈ s, O i ∩ T = O j ∩ T → i = j) :
    (s.image (fun i => pattern B (c i))).card = s.card := by
  apply card_image_iff.mpr
  intro i hi j hj h
  apply distinct i hi j hj
  rw [← eq i hi,← eq j hj]
  exact Subset.antisymm
    (traceMono bound ((sz j hj).trans (sz i hi).symm).le h)
    (traceMono bound ((sz i hi).trans (sz j hj).symm).le (Eq.symm h))

/-- The common exterior of a private obstruction may be used before
choosing either of two distinct shortest cycles. -/
theorem privateDistinguish (t : Setting G W F A) (n : ¬ Split G W 6 3)
    (s : D ⊆ A) (d : Bad G F D) {z : V} (j : z ∈ D)
    (b : P83.Side G (F ∪ D.erase z) S)
    {x y u v : V} {p : G.Walk x y} {q : G.Walk u v}
    (r : P83.Shortest G (F ∪ D.erase z) z p) (l : P83.Shortest G (F ∪ D.erase z) z q)
    (m : Paint G (W \ insert z p.support.toFinset) f P)
    (k : Paint G (W \ insert z q.support.toFinset) g P) (sz : P.card = 5)
    (bound : ∀ w ∈ T, nb G (W \ (F ∪ D)) w ⊆ B)
    (diff : insert z p.support.toFinset ∩ T ≠ insert z q.support.toFinset ∩ T) :
    pattern B f ≠ pattern B g := by
  intro e
  have c := privateScene t n s d j
  have sub {a b' : V} {w : G.Walk a b'} (h : P83.Shortest G (F ∪ D.erase z) z w) :
      W \ (F ∪ D) ⊆ W \ insert z w.support.toFinset := by
    intro i hi
    apply mem_sdiff.mpr
    refine ⟨(mem_sdiff.mp hi).1,fun h' => (mem_sdiff.mp hi).2 ?_⟩
    rcases mem_insert.mp h' with hz|hw
    · exact mem_union_right _ (hz.symm ▸ j)
    exact (union_subset_union (Subset.refl F) (erase_subset z D))
      (h.1.2.2.2.2 _ (List.mem_toFinset.mp hw))
  have eq := (palette c.tight (restrictPaint m (sub r)) sz).trans
    (palette c.tight (restrictPaint k (sub l)) sz).symm
  apply diff
  rw [← privateExact t n s d j b r m sz,← privateExact t n s d j b l k sz]
  exact Subset.antisymm (traceMono bound (congrArg card eq).ge e)
    (traceMono bound (congrArg card eq).le e.symm)

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

/-- Deleting at most two columns leaves a partial matching. -/
def Thin (A B C : Finset ℕ) : Prop :=
  ∃ x y : ℕ, (A \ {x,y}).card ≤ 1 ∧ (B \ {x,y}).card ≤ 1 ∧
    (C \ {x,y}).card ≤ 1 ∧ Disjoint (A \ {x,y}) (B \ {x,y}) ∧
    Disjoint (A \ {x,y}) (C \ {x,y}) ∧ Disjoint (B \ {x,y}) (C \ {x,y})

theorem padOne (s : P.card ≤ 1) : ∃ a : ℕ, P ⊆ {a} := by
  rcases P.eq_empty_or_nonempty with h|⟨v,t⟩
  · exact ⟨0,h ▸ empty_subset _⟩
  exact ⟨v,fun x m => mem_singleton.mpr (card_le_one.mp s x m v t)⟩

theorem padTwo (s : P.card ≤ 2) : ∃ a b : ℕ, P ⊆ {a,b} := by
  rcases P.eq_empty_or_nonempty with h|⟨v,t⟩
  · subst P; exact ⟨0,0,empty_subset _⟩
  obtain ⟨w,r⟩ := padOne (P := P.erase v) (by rw [card_erase_of_mem t]; omega)
  exact ⟨v,w,by intro x i; by_cases k : x = v
                · exact mem_insert.mpr (.inl k)
                · exact mem_insert_of_mem (r (mem_erase.mpr ⟨k,i⟩))⟩

theorem stripOne {A B C : Finset ℕ} {t : ℕ}
    (a : (A.erase t).card ≤ 1) (b : (B.erase t).card ≤ 1) (c : (C.erase t).card ≤ 1) :
    Thin A B C := by
  obtain ⟨x,hx⟩ := padOne a
  obtain ⟨y,hy⟩ := padOne b
  obtain ⟨z,hz⟩ := padOne c
  refine ⟨t,if x = y then x else z,?_⟩
  simp only [card_le_one,disjoint_left,mem_sdiff,mem_insert,mem_singleton]
  simp only [subset_iff,mem_erase,mem_singleton] at hx hy hz
  split <;> grind

theorem small122 {A B C : Finset ℕ} (a : A.card ≤ 1)
    (b : B.card ≤ 2) (c : C.card ≤ 2) : Thin A B C := by
  by_cases h : Disjoint B C
  · obtain ⟨u,t⟩ := padOne a
    obtain ⟨v,w,p⟩ := padTwo b
    obtain ⟨x,y,q⟩ := padTwo c
    refine ⟨if w = u then w else v,if y = u then y else x,?_⟩
    simp only [card_le_one,disjoint_left,mem_sdiff,mem_insert,mem_singleton]
    simp only [subset_iff,mem_insert,mem_singleton,disjoint_left] at t p q h
    grind
  obtain ⟨t,r,l⟩ := not_disjoint_iff.mp h
  exact stripOne (t := t) ((card_le_card (erase_subset _ A)).trans a)
    (by rw [card_erase_of_mem r]; omega) (by rw [card_erase_of_mem l]; omega)

theorem small013 {A B C : Finset ℕ} (a : A.card = 0)
    (b : B.card ≤ 1) (c : C.card ≤ 3) : Thin A B C := by
  have z := card_eq_zero.mp a
  subst A
  by_cases h : C.card ≤ 2
  · exact small122 (by simp) (by omega) h
  obtain ⟨x,y,w,xy,xw,yw,d⟩ := card_eq_three.mp (show C.card = 3 by omega)
  obtain ⟨i,t⟩ := padOne b
  subst C
  refine ⟨x,if w = i then w else y,?_⟩
  simp only [card_le_one,disjoint_left,mem_sdiff,mem_insert,mem_singleton,notMem_empty]
  simp only [subset_iff,mem_singleton] at t
  grind

theorem thinSame (a : P.card = 2) : Thin P P P := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp a
  exact ⟨x,y,by simp⟩

/-- Two distinct incident pairs force the third pair of their triangle
if these three rows fail. -/
theorem lastPair {t x y : ℕ} {C : Finset ℕ} (d : x ≠ y)
    (k : C.card = 2) (no : ¬ Thin {t,x} {t,y} C) : C = {x,y} := by
  apply eq_of_subset_of_card_le _ (card_le_two.trans k.ge)
  intro z hz
  by_contra e
  obtain ⟨w,r⟩ := padOne (P := C.erase z) (by rw [card_erase_of_mem hz,k])
  apply no
  refine ⟨t,w,?_⟩
  simp only [card_le_one,mem_sdiff,mem_insert,mem_singleton,disjoint_left]
  simp only [subset_iff,mem_erase,mem_singleton] at r
  simp only [mem_insert,mem_singleton] at e
  grind

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

def SparseTriple (P : Finset ℕ) (a : ℕ → Finset ℕ) : Prop :=
  ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Thin (a i) (a j) (a k)

theorem twoShape {t : ℕ} (h : t ∈ I) (p : I.card = 2) :
    ∃ a, I = {t,a} := by
  obtain ⟨a,s⟩ := card_eq_one.mp (show (I.erase t).card = 1 by rw [card_erase_of_mem h,p])
  exact ⟨a,by rw [← s,insert_erase h]⟩

theorem threeMore (p : P.card = 5) (x y : ℕ) :
    ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      i ≠ x ∧ i ≠ y ∧ j ≠ x ∧ j ≠ y ∧ k ≠ x ∧ k ≠ y := by
  have c := card_sdiff_add_card_inter P {x,y}
  have b := (card_le_card (inter_subset_right (s₁ := P) (s₂ := {x,y}))).trans card_le_two
  obtain ⟨i,u,j,v,k,w,r⟩ := two_lt_card.mp (show 2 < (P \ {x,y}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton] at u v w
  exact ⟨i,u.1,j,v.1,k,w.1,by tauto⟩

theorem pairPacking {a : ℕ → Finset ℕ} (p : P.card = 5)
    (s : ∀ i ∈ P, a i ⊆ P) (h : ∀ i ∈ P, (a i).card = 2) : SparseTriple P a := by
  by_contra n
  have no (i) (hi : i ∈ P) (j) (hj : j ∈ P) (k) (hk : k ∈ P)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ¬ Thin (a i) (a j) (a k) :=
    fun t => n ⟨i,hi,j,hj,k,hk,ij,ik,jk,t⟩
  have rigid (x) (hx : x ∈ P) (y) (hy : y ∈ P) (d : a x ≠ a y) :
      Disjoint (a x) (a y) := by
    by_contra r
    obtain ⟨v,m,l⟩ := not_disjoint_iff.mp r
    obtain ⟨u,hu⟩ := twoShape m (h x hx)
    obtain ⟨w,hw⟩ := twoShape l (h y hy)
    have e : u ≠ w := fun g => d (by rw [hu,hw,g])
    have same (b) (hb : b ∈ P) (bx : b ≠ x) (by' : b ≠ y) : a b = {u,w} := by
      apply lastPair (t := v) e (h b hb)
      rw [← hu,← hw]
      exact no x hx y hy b hb (fun f => d (congrArg a f)) bx.symm by'.symm
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk,ix,iy,jx,jy,kx,ky⟩ := threeMore p x y
    apply no i hi j hj k hk ij ik jk
    rw [same i hi ix iy,same j hj jx jy,same k hk kx ky]
    exact thinSame (by simp [e])
  have limit : (P.image a).card ≤ 2 := by
    by_contra! d
    obtain ⟨i,u,j,v,k,w,ij,ik,jk⟩ := two_lt_card.mp d
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    obtain ⟨y,hy,rfl⟩ := mem_image.mp v
    obtain ⟨z,hz,rfl⟩ := mem_image.mp w
    have b := card_le_card (union_subset (union_subset (s _ hx) (s _ hy)) (s _ hz))
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨rigid _ hx _ hz ik,rigid _ hy _ hz jk⟩),
      card_union_of_disjoint (rigid _ hx _ hy ij),h _ hx,h _ hy,h _ hz] at b
    omega
  have pad : ∃ x y : Finset ℕ, P.image a ⊆ {x,y} := by
      by_cases r : (P.image a).card = 2
      · obtain ⟨x,y,_,d⟩ := card_eq_two.mp r
        exact ⟨x,y,d.le⟩
      obtain ⟨i,t⟩ := card_pos.mp (show 0 < P.card by omega)
      exact ⟨a i,a i,fun z u => mem_insert.mpr (.inl
        (card_le_one.mp (by omega) z u _ (mem_image_of_mem a t)))⟩
  obtain ⟨x,y,f⟩ := pad
  have lim (b : Finset ℕ) : (P.filter (fun z => a z = b)).card ≤ 2 := by
    by_contra! ht
    obtain ⟨i,u,j,v,k,w,ij,ik,jk⟩ := two_lt_card.mp ht
    simp only [mem_filter] at u v w
    apply no i u.1 j v.1 k w.1 ij ik jk
    rw [u.2,v.2,w.2,← u.2]
    exact thinSame (h i u.1)
  have sub : P ⊆ (P.filter fun z => a z = x) ∪ P.filter fun z => a z = y := by
    intro z hz
    have hz' := f (mem_image_of_mem a hz)
    simp only [mem_insert,mem_singleton] at hz'
    simp only [mem_union,mem_filter]; tauto
  have b := (card_le_card sub).trans (card_union_le _ _)
  have u := lim x
  have v := lim y
  omega

theorem tenCells {a : ℕ → Finset ℕ} (p : P.card = 5)
    (s : ∀ i ∈ P, a i ⊆ P) (low : ∑ i ∈ P, (a i).card ≤ 10) : SparseTriple P a := by
  let b i := (a i).card
  obtain ⟨x,hx,u⟩ := exists_min_image P b (card_pos.mp (by omega))
  have e := card_erase_of_mem hx
  obtain ⟨y,hy,v⟩ := exists_min_image (P.erase x) b (card_pos.mp (by omega))
  have d := card_erase_of_mem hy
  obtain ⟨z,hz,w⟩ := exists_min_image ((P.erase x).erase y) b (card_pos.mp (by omega))
  have t := sum_le_sum (s := (P.erase x).erase y) (f := fun _ => b z) (g := b) w
  rw [sum_const_nat (m := b z) (fun _ _ => rfl),d,e,p] at t
  have t₁ := sum_erase_add P b hx
  have t₂ := sum_erase_add (P.erase x) b hy
  change ∑ i ∈ P, b i ≤ 10 at low
  have xy := u y (mem_of_mem_erase hy)
  have yz := v z (mem_of_mem_erase hz)
  by_cases r : 2 ≤ b x
  · apply pairPacking p s
    intro i hi
    have m := sum_le_sum (s := P.erase i) (f := fun _ => b x) (g := b)
      (fun j hj => u j (mem_of_mem_erase hj))
    rw [sum_const_nat (m := b x) (fun _ _ => rfl),card_erase_of_mem hi,p] at m
    have c := sum_erase_add P b hi
    have ih := u i hi
    change b i = 2
    omega
  · simp only [mem_erase] at hy hz
    refine ⟨x,hx,y,hy.2,z,hz.2.2,hy.1.symm,hz.2.1.symm,hz.1.symm,?_⟩
    by_cases q : b z ≤ 2
    · exact small122 (by change b x ≤ 1;omega) (yz.trans q) q
    · apply small013
      · change b x = 0; omega
      · change b y ≤ 1; omega
      · change b z ≤ 3; omega

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}

/-- A restriction of the observed pairs becomes a matching. -/
theorem thinRows {a : ℕ → Finset ℕ} (p : P.card = 5) (thin : SparseTriple P a) :
    ∃ I ⊆ P, I.card = 3 ∧ ∃ K ⊆ P, K.card = 3 ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ a i, ∀ y ∈ a j, x ∈ K → y ∈ K → (i = j ↔ x = y) := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,x,y,m⟩ := thin
  have c := card_sdiff_add_card_inter P {x,y}
  have b := (card_le_card (inter_subset_right (s₁ := P) (s₂ := {x,y}))).trans card_le_two
  obtain ⟨K,k,t⟩ := exists_subset_card_eq (show 3 ≤ (P \ {x,y}).card by omega)
  refine ⟨{u,v,w},by intro z hz; simp only [mem_insert,mem_singleton] at hz;grind,by simp [uv,uw,vw],K,k.trans sdiff_subset,t,?_⟩
  intro i hi j hj z hz r hr zk rk'
  have zt := (mem_sdiff.mp (k zk)).2
  have rt := (mem_sdiff.mp (k rk')).2
  simp only [mem_insert,mem_singleton] at hi hj
  simp only [card_le_one,disjoint_left,mem_sdiff] at m
  grind

/-- Ordered colour pairs on a vertex separator. -/
def cells (B : Finset V) (f g : V → ℕ) := B.image (fun x => (f x,g x))

/-- Eleven *different* pairs are needed, even if the boundary is larger. -/
theorem elevenCells (big : rk G (X ∪ Y) = 8) (sep : Separated G X Y)
    (sz : P.card = 5) (p : Paint G X f P) (q : Paint G Y g P) :
    11 ≤ (cells (X ∩ Y) f g).card := by
  let M := cells (X ∩ Y) f g
  let r i := M.filter fun c => c.1 = i
  let a i := (r i).image Prod.snd
  have hp (v) (h : v ∈ M) : v.1 ∈ P ∧ v.2 ∈ P := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨p.1 _ (mem_inter.mp hx).1,q.1 _ (mem_inter.mp hx).2⟩
  have sub (i) (_ : i ∈ P) : a i ⊆ P := by
    intro j k
    obtain ⟨t,v,rfl⟩ := mem_image.mp k
    exact (hp t (mem_filter.mp v).1).2
  by_contra! low
  have s : ∑ i ∈ P, (a i).card ≤ 10 := by
    have b := sum_le_sum (s := P) (f := fun i => (a i).card) (g := fun i => (r i).card)
      (fun _ _ => card_image_le)
    have w := sum_card_fiberwise_eq_card_filter M P Prod.fst
    have e : M.filter (fun i => i.1 ∈ P) = M := filter_true_of_mem fun v h => (hp v h).1
    rw [e] at w
    exact (b.trans w.le).trans (Nat.le_of_lt_succ low)
  obtain ⟨I,u,t,K,v,b,h⟩ := thinRows sz (tenCells sz sub s)
  have seen (x) (hx : x ∈ X ∩ Y) : g x ∈ a (f x) :=
    mem_image.mpr ⟨(f x,g x),mem_filter.mpr ⟨mem_image_of_mem (fun y => (f y,g y)) hx,rfl⟩,rfl⟩
  have w := windowBound p q sep u v (b.trans t.symm)
    (fun x hx i j y hy k l => h _ i _ k _ (seen x hx) _ (seen y hy) j l)
  omega

theorem separatorEleven (big : rk G (X ∪ Y) = 8) (n : ¬ Split G (X ∪ Y) 6 3)
    (left : 3 ≤ rk G (X \ Y)) (right : 3 ≤ rk G (Y \ X)) (sep : Separated G X Y) :
    11 ≤ (X ∩ Y).card := by
  have sz := card_range 5
  obtain ⟨⟨f,p⟩,⟨g,q⟩,_⟩ := partialObstruction big n left right sep sz
  exact (elevenCells big sep sz p q).trans card_image_le

/-- If deleting at most ten vertices leaves two anti-complete
non-bipartite sides, the (6,3) split exists. -/
theorem smallSeparator (big : rk G (X ∪ Y) = 8)
    (left : 3 ≤ rk G (X \ Y)) (right : 3 ≤ rk G (Y \ X))
    (sep : Separated G X Y) (small : (X ∩ Y).card ≤ 10) :
    Split G (X ∪ Y) 6 3 := by
  by_contra n
  exact (Nat.not_lt_of_ge (separatorEleven big n left right sep)) (Nat.lt_succ_of_le small)

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}


/-- Only three colours need to be matched. Cross edges are allowed.
The right colouring is understood to have already been relabelled. -/
theorem mixedWindow (p : Paint G X f P) (q : Paint G Y g P)
    (a : I ⊆ P)
    (compat : ∀ x ∈ X ∩ Y, f x ∈ I → g x ∈ I → f x = g x)
    (clean : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, G.Adj x y → f x ∈ I → g y ∈ I → f x ≠ g y) :
    rk G (X ∪ Y) ≤ I.card + (P.card - I.card) + (P.card - I.card) := by
  let A := X.filter (fun v => f v ∉ I)
  let D := Y.filter (fun v => g v ∉ I)
  let E := X \ (A ∪ D)
  let F := Y \ (A ∪ D)
  have ca : rk G A ≤ P.card - I.card := by
    rw [← card_sdiff_of_subset a]
    exact P83.cost (f := f) ⟨fun x h =>
      mem_sdiff.mpr ⟨p.1 _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun _ t _ u => p.2 _ (mem_filter.mp t).1 _ (mem_filter.mp u).1⟩
  have cd : rk G D ≤ P.card - I.card := by
    rw [← card_sdiff_of_subset a]
    exact P83.cost (f := g) ⟨fun x h =>
      mem_sdiff.mpr ⟨q.1 _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun _ t _ u => q.2 _ (mem_filter.mp t).1 _ (mem_filter.mp u).1⟩
  have ue : Paint G E f I := by
    refine ⟨fun x h => ?_,(restrictPaint p (show E ⊆ X from sdiff_subset)).2⟩
    exact of_not_not fun n => (mem_sdiff.mp h).2
      (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp h).1,n⟩))
  have vf : Paint G F g I := by
    refine ⟨fun x h => ?_,(restrictPaint q (show F ⊆ Y from sdiff_subset)).2⟩
    exact of_not_not fun n => (mem_sdiff.mp h).2
      (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp h).1,n⟩))
  obtain ⟨h,ph⟩ := joinPaint ue vf (by
    intro x hx hy
    exact compat _ (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)
      (ue.1 x hx) (vf.1 x hy)) (by
    intro x hx y hy gxy
    refine clean x ?_ y ?_ gxy (ue.1 x (mem_sdiff.mp hx).1) (vf.1 y (mem_sdiff.mp hy).1)
    · simp only [E,F,mem_sdiff] at hx; simp only [mem_sdiff]; tauto
    · simp only [E,F,mem_sdiff] at hy; simp only [mem_sdiff]; tauto)
  have small := P83.cost ph
  have big := P83.cover (G := G) (show X ∪ Y ⊆ (E ∪ F) ∪ A ∪ D by
    intro x hx; simp only [E,F,mem_sdiff,mem_union] at *; tauto)
  have mid := runion G (E ∪ F) A
  omega


theorem redOrBlue (big : rk G (X ∪ Y) = 8) (size : P.card = 5)
    (p : Paint G X f P) (q : Paint G Y g P) (a : I ⊆ P) (c : I.card = 3) :
    (∃ x ∈ X ∩ Y, f x ∈ I ∧ g x ∈ I ∧ f x ≠ g x) ∨
    ∃ x ∈ X \ Y, ∃ y ∈ Y \ X, G.Adj x y ∧ f x ∈ I ∧ g y ∈ I ∧ f x = g y := by
  by_contra! no
  have h := mixedWindow p q a no.1 no.2
  omega

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}


variable {z : V}

theorem fiveNeighbours (c : Critical G H 6) {x : V} (hx : x ∈ H) :
    5 ≤ (nb G H x).card := by
  have l : rk G (H \ {x}) < 6 := by simpa only [sdiff_singleton_eq_erase] using c.2 x hx
  have h := Escape.faceDegree G (a := 6) (b := 1) (by rw [c.1]) (by decide)
    (singleton_subset_iff.mpr hx) (by simp) (by simp) l
  refine h.trans (card_le_card ?_)
  intro y hy
  obtain ⟨s,q⟩ := (commonMem G).mp hy
  exact (nbMem G).mpr ⟨(mem_sdiff.mp s).1,(q x (mem_singleton_self _)).symm⟩

/-- A peeling certificate that starts from U after deletion of z. -/
def Peels (G : SimpleGraph V) (U D T : Finset V) : Prop :=
  ∀ Q ⊆ T, Q.Nonempty → ∃ x ∈ Q, (nb G ((U ∪ D) \ (T \ Q)) x).card < 5

theorem peelLoss (a : Scene G W U R z) (s : P83.Side G R S)
    (n : ¬ Split G W 6 3) (d : D ⊆ nb G R z) (cov : Covers G R z D)
    (least : ∀ J ⊆ W, 6 ≤ rk G J → U.card + 1 ≤ J.card)
    (t : T ⊆ U) (del : Peels G U D T) : T.card + 1 ≤ D.card := by
  obtain ⟨H,h,c⟩ := criticalExists ((coverRank a s n d).mp cov)
  have r : D ⊆ R := fun _ e => ((nbMem G).mp (d e)).1
  have j := loss a r least h c.1.ge
  suffices m : T ⊆ U \ H by have := card_le_card m; omega
  intro v hv
  refine mem_sdiff.mpr ⟨t hv,fun e => ?_⟩
  obtain ⟨x,u,b⟩ := del (T ∩ H) inter_subset_left ⟨v,mem_inter.mpr ⟨hv,e⟩⟩
  refine (not_lt_of_ge ((fiveNeighbours c (mem_inter.mp u).2).trans (card_le_card ?_))) b
  intro y m
  obtain ⟨yh,p⟩ := (nbMem G).mp m
  exact (nbMem G).mpr ⟨mem_sdiff.mpr ⟨h yh,fun i =>
    (mem_sdiff.mp i).2 (mem_inter.mpr ⟨(mem_sdiff.mp i).1,yh⟩)⟩,p⟩

/-- Each member has degree at most five in the old core and a neighbour
already removed (possibly z itself). Some new vertex must touch T. -/
theorem coverContact (a : Scene G W U R z) (s : P83.Side G R S)
    (n : ¬ Split G W 6 3) (d : D ⊆ nb G R z) (cov : Covers G R z D)
    (least : ∀ J ⊆ W, 6 ≤ rk G J → U.card + 1 ≤ J.card)
    (t : T ⊆ U) (large : D.card ≤ T.card)
    (deg : ∀ x ∈ T, (nb G (insert z U) x).card ≤ 5)
    (o : V → ℕ) (prev : ∀ x ∈ T, G.Adj x z ∨ ∃ y ∈ T, G.Adj x y ∧ o y < o x) :
    ∃ x ∈ T, ∃ y ∈ D, G.Adj x y := by
  by_contra! no
  suffices del : Peels G U D T by have := peelLoss a s n d cov least t del; omega
  intro Q q ne
  obtain ⟨x,u,b⟩ := exists_min_image Q o ne
  refine ⟨x,u,lt_of_lt_of_le (card_lt_card ?_) (deg x (q u))⟩
  constructor
  · intro y m
    obtain ⟨p,e⟩ := (nbMem G).mp m
    exact (nbMem G).mpr ⟨mem_insert_of_mem ((mem_union.mp (mem_sdiff.mp p).1).resolve_right
      (fun j => no x (q u) y j e)),e⟩
  · intro h
    rcases prev x (q u) with g|⟨y,l,v,k⟩
    · have i := ((nbMem G).mp (h ((nbMem G).mpr ⟨mem_insert_self _ _,g⟩))).1
      exact (mem_union.mp (mem_sdiff.mp i).1).elim a.outU (fun j => no x (q u) z j g)
    · have i := ((nbMem G).mp (h ((nbMem G).mpr ⟨mem_insert_of_mem (t l),v⟩))).1
      exact (mem_sdiff.mp i).2 (mem_sdiff.mpr ⟨l,fun w => (not_lt_of_ge (b y w)) k⟩)

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}


/-- All classes of the left colouring meet the boundary if the right
exclusive side is 3-colourable. -/
theorem allBoundary (big : rk G (X ∪ Y) = 8) (sz : P.card = 5)
    (sep : Separated G X Y) (p : Paint G X f P) (r : rk G (Y \ X) ≤ 3) :
    (X ∩ Y).image f = P := by
  refine Subset.antisymm (fun i h => ?_) (fun i h => ?_)
  · obtain ⟨x,t,rfl⟩ := mem_image.mp h
    exact p.1 _ (mem_inter.mp t).1
  · by_contra no
    obtain ⟨g,q,l⟩ := (color_minimum G (Y \ X)).1
    change ((Y \ X).image g).card = rk G (Y \ X) at l
    have y := P83.cover (G := G) (show X ∪ Y ⊆ X ∪ (Y \ X) by
      intro x j;simp only [mem_union,mem_sdiff] at *;tauto)
    have x := P83.cost p
    obtain ⟨j,m⟩ := card_pos.mp (show 0 < ((Y \ X).image g).card by omega)
    let A := (Y \ X).filter fun v => g v = j
    have b : Stable G A := by
      intro u e v t uv
      exact q u (mem_filter.mp e).1 v (mem_filter.mp t).1 uv
        ((mem_filter.mp e).2.trans (mem_filter.mp t).2.symm)
    have a : Paint G A (fun _ => i) P := ⟨fun _ _ => h,fun _ e _ t u => (b _ e _ t u).elim⟩
    have d : A ⊆ Y \ X := filter_subset _ _
    have s := charged (D := ∅) big sz p a (by
      intro v k
      exact ((mem_sdiff.mp (d (mem_inter.mp k).2)).2 (mem_inter.mp k).1).elim) (by
      intro v k w t e eq
      have u := (mem_sdiff.mp k).1
      have b' : v ∈ Y := by
        by_contra bad
        exact sep v (mem_sdiff.mpr ⟨u,bad⟩) w (d (mem_sdiff.mp t).1) e
      exact (no (mem_image.mpr ⟨v,mem_inter.mpr ⟨u,b'⟩,eq⟩)).elim)
    rw [union_empty] at s
    have t : Paint G ((X ∪ Y) \ (X ∪ A)) g (((Y \ X).image g).erase j) := by
      have sub : (X ∪ Y) \ (X ∪ A) ⊆ Y \ X := by
        intro v e;simp only [mem_union,mem_sdiff] at *;tauto
      refine ⟨fun v e => mem_erase.mpr ⟨?_,mem_image_of_mem _ (sub e)⟩,
        fun _ e _ t => q _ (sub e) _ (sub t)⟩
      exact fun eq => (mem_sdiff.mp e).2 (mem_union_right _ (mem_filter.mpr ⟨sub e,eq⟩))
    have k := P83.cost t
    rw [card_erase_of_mem m] at k
    omega

theorem boundaryPin (big : rk G (X ∪ Y) = 8) (sz : P.card = 5)
    (sep : Separated G X Y) (p : Paint G X f P) {v : V} (vY : v ∈ Y \ X)
    (small : rk G ((Y \ X).erase v) ≤ 2) {i : ℕ} (t : i ∈ P) :
    ∃ x ∈ X ∩ Y, G.Adj x v ∧ f x = i := by
  by_contra! no
  have a : Paint G {v} (fun _ => i) P :=
    ⟨fun _ _ => t,by simp only [mem_singleton]; rintro _ rfl _ rfl h; exact (h.ne rfl).elim⟩
  have s := charged (D := ∅) big sz p a (by
    intro x k
    rw [mem_inter,mem_singleton] at k
    exact ((mem_sdiff.mp vY).2 (k.2 ▸ k.1)).elim) (by
    intro x k y l e eq
    obtain rfl := mem_singleton.mp (mem_sdiff.mp l).1
    have u := (mem_sdiff.mp k).1
    by_cases b : x ∈ Y
    · exact (no x (mem_inter.mpr ⟨u,b⟩) e eq).elim
    exact (sep x (mem_sdiff.mpr ⟨u,b⟩) _ vY e).elim)
  rw [union_empty,show (X ∪ Y) \ (X ∪ {v}) = (Y \ X).erase v by
    ext;simp only [mem_union,mem_sdiff,mem_singleton,mem_erase];tauto] at s
  omega

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}


/-- Every cover by rows and columns whose selected colours leave
bipartite remainders on both sides has cost at least six. -/
theorem lineCover (big : rk G (X ∪ Y) = 8) (sep : Separated G X Y)
    (p : Paint G X f P) (q : Paint G Y g P)
    (hit : ∀ x ∈ X ∩ Y, f x ∈ I ∨ g x ∈ K)
    (l : rk G ((X \ Y).filter fun x => f x ∉ I) ≤ 2)
    (r : rk G ((Y \ X).filter fun x => g x ∉ K) ≤ 2) :
    6 ≤ I.card + K.card := by
  let A := X.filter fun x => f x ∈ I
  let D := Y.filter fun x => g x ∈ K
  let C := (X \ Y).filter fun x => f x ∉ I
  let F := (Y \ X).filter fun x => g x ∉ K
  have a : Paint G A f I := ⟨fun _ h => (mem_filter.mp h).2,(restrictPaint p (filter_subset _ _)).2⟩
  have d : Paint G D g K := ⟨fun _ h => (mem_filter.mp h).2,(restrictPaint q (filter_subset _ _)).2⟩
  obtain ⟨u,h⟩ := paletteExists (P := range 2) (X := C) (G := G) (by simpa using l)
  obtain ⟨v,k⟩ := paletteExists (P := range 2) (X := F) (G := G) (by simpa using r)
  have e : C ∩ F = ∅ := by
    ext;simp only [C,F,mem_inter,mem_filter,mem_sdiff,notMem_empty];tauto
  have b := shared h k (by rw [e];simp [pattern]) rfl (fun _ i _ j =>
    sep _ (mem_filter.mp (mem_sdiff.mp i).1).1 _ (mem_filter.mp (mem_sdiff.mp j).1).1)
  rw [card_range] at b
  have t := P83.cover (G := G) (show X ∪ Y ⊆ (A ∪ D) ∪ (C ∪ F) by
    intro x hx
    have w := hit x
    simp only [A,D,C,F,mem_union,mem_inter,mem_sdiff,mem_filter] at w hx ⊢
    tauto)
  have y := runion G A D
  have i := P83.cost a
  have j := P83.cost d
  omega

/-- In particular, a critical exclusive side only needs one active line. -/
theorem activeCover (big : rk G (X ∪ Y) = 8) (sep : Separated G X Y)
    (p : Paint G X f P) (q : Paint G Y g P)
    (l : Critical G (X \ Y) 3) (r : Critical G (Y \ X) 3)
    (hit : ∀ x ∈ X ∩ Y, f x ∈ I ∨ g x ∈ K)
    {x y : V} (u : x ∈ X \ Y) (v : y ∈ Y \ X) (i : f x ∈ I) (j : g y ∈ K) :
    6 ≤ I.card + K.card := by
  apply lineCover big sep p q hit
  · refine (rmono G ?_).trans (Nat.le_of_lt_succ (l.2 _ u))
    intro z h
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp h).2 (e.symm ▸ i),(mem_filter.mp h).1⟩
  · refine (rmono G ?_).trans (Nat.le_of_lt_succ (r.2 _ v))
    intro z h
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp h).2 (e.symm ▸ j),(mem_filter.mp h).1⟩

end E628.P87



namespace E628.P87
open Finset Block P83 P84 P85 P86 Matched Partners
  OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U D F A B L R J X Y Z T Q S C H : Finset V}
  {P I K : Finset ℕ} {f g : V → ℕ}


open P84
variable {z v u : V}

noncomputable def active (G : SimpleGraph V) (H T : Finset V) : Finset V := by
  classical
  exact H.filter fun x => 3 ≤ rk G (insert x T)

omit [Fintype V] in
theorem activeMem : z ∈ active G H T ↔ z ∈ H ∧ 3 ≤ rk G (insert z T) := by
  classical
  simp [active]

/-- If a connected set T in the bipartite remainder forms an odd
cycle with z, all five exterior colours occur on neighbours of z in
the core which form an odd cycle with the very same T. -/
theorem activePalette (big : rk G W = 8) (hw : H ⊆ W) (r : rk G (W \ H) ≤ 2)
    (t : T ⊆ W \ H) (b : v ∈ T) (con : ∀ x ∈ T, Inside G T v x)
    (zH : z ∈ H) (p : Paint G (W \ insert z T) f P) (size : P.card = 5) :
    (nb G (active G H T) z).image f = P := by
  have nz : z ∉ T := fun i => (mem_sdiff.mp (t i)).2 zH
  have e : (insert z T).erase z = T := erase_insert nz
  have s : rk G T ≤ 2 := (rmono G t).trans r
  have bal : 6 + 3 = rk G W + 1 := by omega
  have hit (i : ℕ) (h : i ∈ P) : ∃ x ∈ nb G (active G H T) z, f x = i := by
    obtain ⟨x,a,j,k,_,l⟩ := pinnedOne bal (mem_insert_self z T) p (by omega) h
      (v := v) (by rw [e];exact b) (by rw [e];exact con) (by rw [e];exact s)
    rw [e] at l
    have xh : x ∈ H := by
      by_contra y
      have d := rmono G (insert_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,y⟩) t)
      omega
    exact ⟨x,(nbMem G).mpr ⟨activeMem.mpr ⟨xh,l⟩,j⟩,k⟩
  apply Subset.antisymm
  · intro i h
    obtain ⟨x,a,rfl⟩ := mem_image.mp h
    obtain ⟨j,k⟩ := (nbMem G).mp a
    have xh := (activeMem.mp j).1
    have xw : x ∈ W := hw xh
    exact p.1 x (mem_sdiff.mpr ⟨xw,fun m => (mem_insert.mp m).elim k.ne.symm
      (fun i => (mem_sdiff.mp (t i)).2 xh)⟩)
  exact fun _ h => mem_image.mpr (hit _ h)

theorem activeDegree (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (hw : H ⊆ W) (r : rk G (W \ H) ≤ 2)
    (t : T ⊆ W \ H) (b : v ∈ T) (con : ∀ x ∈ T, Inside G T v x)
    (a : z ∈ active G H T) : 5 ≤ (nb G (active G H T) z).card := by
  obtain ⟨h,k⟩ := activeMem.mp a
  have y := lowOutside G n (insert_subset (hw h) (t.trans sdiff_subset)) k
  obtain ⟨f,p⟩ := paletteExists (P := range 5) (G := G) (X := W \ insert z T)
    (by rw [card_range];omega)
  have j := card_image_le (s := nb G (active G H T) z) (f := f)
  rwa [activePalette big hw r t b con h p (card_range _),card_range] at j

theorem lowTransfer (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (hw : H ⊆ W) (r : rk G (W \ H) ≤ 2)
    (t : T ⊆ W \ H) (b : v ∈ T) (con : ∀ x ∈ T, Inside G T v x)
    (zH : z ∈ H) (uH : u ∈ H) (e : G.Adj z u)
    (deg : (nb G H z).card ≤ 5) (q : 3 ≤ rk G (insert z T)) :
    3 ≤ rk G (insert u T) := by
  have j := activeDegree big n hw r t b con (activeMem.mpr ⟨zH,q⟩)
  have h : nb G (active G H T) z = nb G H z := by
    apply eq_of_subset_of_card_le _ (deg.trans j)
    intro y hy
    obtain ⟨l,i⟩ := (nbMem G).mp hy
    exact (nbMem G).mpr ⟨(activeMem.mp l).1,i⟩
  have i : u ∈ nb G (active G H T) z := h.symm ▸ (nbMem G).mpr ⟨uH,e⟩
  exact (activeMem.mp ((nbMem G).mp i).1).2

/-- Adjacent low vertices have the same family of connected witnesses,
with no choice of colouring in the statement. -/
theorem lowAgree (big : rk G W = 8) (n : ¬ Split G W 6 3)
    (hw : H ⊆ W) (r : rk G (W \ H) ≤ 2)
    (zH : z ∈ H) (uH : u ∈ H) (e : G.Adj z u)
    (dz : (nb G H z).card ≤ 5) (du : (nb G H u).card ≤ 5)
    (t : T ⊆ W \ H) (b : v ∈ T) (con : ∀ x ∈ T, Inside G T v x) :
    3 ≤ rk G (insert z T) ↔ 3 ≤ rk G (insert u T) :=
  ⟨lowTransfer big n hw r t b con zH uH e dz, lowTransfer big n hw r t b con uH zH e.symm du⟩

theorem activeSplit (big : rk G W = 8) (hw : H ⊆ W) (r : rk G (W \ H) ≤ 2)
    (t : T ⊆ W \ H) (b : v ∈ T) (con : ∀ x ∈ T, Inside G T v x)
    (a : z ∈ active G H T) (s : (nb G (active G H T) z).card < 5) :
    6 ≤ rk G (W \ insert z T) ∧ Split G W 6 3 := by
  have u := (activeMem.mp a)
  have h : 6 ≤ rk G (W \ insert z T) := by
    by_contra! low
    obtain ⟨f,p⟩ := paletteExists (P := range 5) (G := G) (X := W \ insert z T)
      (by rw [card_range];omega)
    have j := card_image_le (s := nb G (active G H T) z) (f := f)
    rw [activePalette big hw r t b con u.1 p (card_range _),card_range] at j
    omega
  refine ⟨h,_,sdiff_subset,h,?_⟩
  rw [Finset.sdiff_sdiff_eq_self (insert_subset (hw u.1) (t.trans sdiff_subset))]
  exact u.2

end E628.P87

