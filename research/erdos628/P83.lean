/-
Erdős 628, P83. Conditional results for the Tihany problem.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
For the public research branch. The last section proves a new sufficient
condition, not the existence of an improving exchange in every graph.
Build with Lean 4.33.1 and the project's Mathlib. Requires the accepted
R2 file by @aptimass. The first modules below are earlier project results
(PR #299239, P1–P3, REV82 and MI07). Main new results are in E628.P83.
The extraction of MI07 was inspired by @yooeonwoo #54388.
-/
import OMAReductions.R_Erdos628_erdos_628_R2
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Paths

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
def LeastCore (W B : Finset V) (b : ℕ) :=
  B ⊆ W ∧ b ≤ rk G B ∧ ∀ D ⊆ W, b ≤ rk G D → B.card ≤ D.card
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

theorem lock {a c : V} (ha : ¬ R a) (hc : ¬ R c) (ne : a ≠ c)
    (ac : ¬ G.Adj a c)
    (other : ∀ x y, ¬ R x → x ≠ a → x ≠ c → ¬ R y → y ≠ a → y ≠ c → ¬ G.Adj x y)
    (high : ¬ ∃ g : V → Option C, ∀ x y, G.Adj x y → g x ≠ g y)
    (f : V → C) (hf : Good G R f) (i j : C)
    (mi : Miss G R a f i) (mj : Miss G R c f j) : False := by
  classical
  let g (x : V) : Option C :=
    if R x then some (f x) else if x = a then some i else if x = c then some j else none
  apply high
  refine ⟨g,fun x y e => ?_⟩
  unfold g
  have yx := e.symm
  have ca := mt SimpleGraph.Adj.symm ac
  split_ifs <;> subst_vars <;> simp_all only [Ne.symm ne, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, ne_eq, not_true_eq_false] <;>
    first | exact e.ne rfl | solve_by_elim [hf,mi,mj,other,Ne.symm] |
      grind [Good, Miss, SimpleGraph.Adj.ne]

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

theorem crossed {a c : V} (ha : ¬ R a) (hc : ¬ R c) (ne : a ≠ c)
    (ac : ¬ G.Adj a c)
    (other : ∀ x y, ¬ R x → x ≠ a → x ≠ c → ¬ R y → y ≠ a → y ≠ c → ¬ G.Adj x y)
    (high : ¬ ∃ g : V → Option C, ∀ x y, G.Adj x y → g x ≠ g y)
    {f : V → C} (hf : Good G R f) {i j k l : C}
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (u : Break G R a f i j) (v : Break G R c f k l) : False := by
  classical
  obtain ⟨g,hg,mi,p⟩ := flip G R hf u
  have keep (x : V) : (f x = k ↔ g x = k) ∧ (f x = l ↔ g x = l) := by
    have := p x
    grind
  have v' : Break G R c g k l := by
    unfold Break at *
    simpa only [← (keep _).1,← (keep _).2] using v
  obtain ⟨h,hh,mk,q⟩ := flip G R hg v'
  apply lock G R ha hc ne ac other high h hh i k _ mk
  intro x rx ex
  have := mi x rx ex
  have := q x
  grind
/-- After the first switch, all pairs avoiding the newly missing color must
link the opposite vertex. The second switch can reuse the first partner. -/
theorem ordered {a c : V} (ha : ¬ R a) (hc : ¬ R c) (ne : a ≠ c)
    (ac : ¬ G.Adj a c)
    (other : ∀ x y, ¬ R x → x ≠ a → x ≠ c → ¬ R y → y ≠ a → y ≠ c → ¬ G.Adj x y)
    (high : ¬ ∃ g : V → Option C, ∀ x y, G.Adj x y → g x ≠ g y)
    {g : V → C} (hg : Good G R g) {i k l : C}
    (miss : Miss G R a g i) (ik : i ≠ k) (il : i ≠ l) :
    ¬ Break G R c g k l := by
  classical
  intro v
  obtain ⟨h,hh,mk,q⟩ := flip G R hg v
  apply lock G R ha hc ne ac other high h hh i k _ mk
  intro x rx ex
  have := miss x rx ex
  have := q x
  grind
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
theorem zinter (J' : Finset ℕ) :
    Z W X Y f g K J ∩ Z W X Y f g K J' = Z W X Y f g K (J ∩ J') ∧
    D W X Y f g K J ∩ D W X Y f g K J' = D W X Y f g K (J ∩ J') := by
  constructor <;> ext x <;> simp only [mem_inter,zmem,dmem,mem_sdiff] <;> grind

omit [Fintype V] in
theorem zzero : Z W X Y f g K ∅ = D W X Y f g K ∅ := by
  ext x
  simp only [zmem,dmem,sdiff_empty]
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

omit [Fintype V] in
theorem dswap : D W Y X g f K J = D W X Y f g K J := by
  ext z; simp only [dmem]; tauto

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


/-! P83. Lifting MI07 to the correct induced graph with a restricted palette.
Adapted from the project mining module by Rafael Jerônimo with Codex,
itself inspired by @yooeonwoo (#54388). -/
namespace E628.P83
open Finset Block Partners Matched Mine628
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W X Y H L A S : Finset V} {f g : V → ℕ} {P B K J : Finset ℕ}
  {i j k l : ℕ} {x y : V}

omit [Fintype V] [DecidableEq V] in
theorem orderedCost (_asub : A ⊆ S) (ys : y ∈ S) (xs : x ∈ S)
    (ya : y ∉ A) (xa : x ∉ A) (ne : y ≠ x) (na : ¬ G.Adj y x)
    (other : ∀ u ∈ S, u ∉ A → u ≠ y → u ≠ x →
      ∀ v ∈ S, v ∉ A → v ≠ y → v ≠ x → ¬ G.Adj u v)
    (high : P.card + 1 < rk G S) (hf : Paint G A f P)
    (mi : Miss G (· ∈ A) y f i) (ip : i ∈ P) (kp : k ∈ P) (lp : l ∈ P)
    (ik : i ≠ k) (il : i ≠ l) : ¬ Break G (· ∈ A) x f k l := by
  classical
  let R := fun u : ↥(S : Set V) => u.val ∈ A
  let T := G.induce (S : Set V)
  let p : ↥P := ⟨i,ip⟩
  let q : ↥P := ⟨k,kp⟩
  let r : ↥P := ⟨l,lp⟩
  let F (u : ↥(S : Set V)) : ↥P := if h : u.val ∈ A then ⟨f u.val,hf.1 _ h⟩ else p
  let a : ↥(S : Set V) := ⟨y,ys⟩
  let c : ↥(S : Set V) := ⟨x,xs⟩
  have legal (u) (h : R u) : (F u).val = f u.val := by simp [F,show u.val ∈ A from h]
  have good : Good T R F := by
    intro u v hu hv e z
    exact hf.2 _ hu _ hv (SimpleGraph.induce_adj.mp e)
      ((legal u hu).symm.trans ((congrArg Subtype.val z).trans (legal v hv)))
  have miss : Miss T R a F p := by
    intro u h e z
    exact mi _ h (SimpleGraph.induce_adj.mp e) ((legal u h).symm.trans (congrArg Subtype.val z))
  have bound : ¬ ∃ d : ↥(S : Set V) → Option ↥P, ∀ u v, T.Adj u v → d u ≠ d v := by
    rintro ⟨d,hd⟩
    let col : T.Coloring (Option ↥P) := SimpleGraph.Coloring.mk d (fun {u v} => hd u v)
    apply high.not_ge
    exact ENat.toNat_le_of_le_natCast (by simpa [T] using col.colorable.chromaticNumber_le)
  have rem : ∀ u v, ¬ R u → u ≠ a → u ≠ c → ¬ R v → v ≠ a → v ≠ c → ¬ T.Adj u v :=
    fun u v h ua uc h' va vc e => other u.val u.property h (fun h₁ => ua (Subtype.ext h₁))
      (fun h₁ => uc (Subtype.ext h₁)) v.val v.property h' (fun h₁ => va (Subtype.ext h₁))
      (fun h₁ => vc (Subtype.ext h₁)) (SimpleGraph.induce_adj.mp e)
  have lock := ordered T R (a := a) (c := c) ya xa
    (fun z => ne (congrArg Subtype.val z)) (fun e => na (SimpleGraph.induce_adj.mp e))
    rem bound good (k := q) (l := r) miss (fun z => ik (congrArg Subtype.val z))
    (fun z => il (congrArg Subtype.val z))
  rintro ⟨U,cl,left,right⟩
  apply lock
  have tr (u) (h : R u) (z : F u = q ∨ F u = r) : f u.val = k ∨ f u.val = l :=
    z.imp (fun e => (legal u h).symm.trans (congrArg Subtype.val e))
      (fun e => (legal u h).symm.trans (congrArg Subtype.val e))
  exact ⟨fun u => U u.val,fun u v h h' e s t =>
    cl _ _ h h' (SimpleGraph.induce_adj.mp e) (tr u h s) (tr v h' t),
    fun u h e s => left _ h (SimpleGraph.induce_adj.mp e)
      ((legal u h).symm.trans (congrArg Subtype.val s)),
    fun u h e s => right _ h (SimpleGraph.induce_adj.mp e)
      ((legal u h).symm.trans (congrArg Subtype.val s))⟩

namespace Frame
variable (t : Frame G W X Y f g P B)
include t
omit [Fintype V] in
theorem ends (_jk : J ⊆ K) {u : V} (hu : u ∈ Z W X Y f g K J)
    (n : u ∉ D W X Y f g K J) : u ∈ X ∧ g u ∈ J ∨ u ∈ Y ∧ f u ∈ J := by
  have d : u ∈ X → u ∉ Y := fun h => disjoint_left.mp t.dis h
  rw [zmem] at hu
  rw [dmem] at n
  simp only [mem_sdiff] at *
  grind

omit [Fintype V] in
theorem slicePaint : Paint G (D W X Y f g K J) f (P \ (K \ J)) := by
  have m : D W X Y f g K J ⊆ W \ X := fun _ u =>
    mem_sdiff.mpr ⟨(dmem.mp u).1,(dmem.mp u).2.1⟩
  exact ⟨fun x u => mem_sdiff.mpr ⟨t.hf.1 x (m u),(dmem.mp u).2.2.2.1⟩,
    fun x u y v => t.hf.2 _ (m u) _ (m v)⟩

omit [Fintype V] in
theorem missing (hy : y ∈ Y) (fy : f y = i) : Miss G (· ∈ D W X Y f g K J) y f i := by
  intro u h e z
  exact t.hf.2 _ (mem_sdiff.mpr ⟨t.yw hy,disjoint_left.mp t.dis.symm hy⟩)
    _ (mem_sdiff.mpr ⟨(dmem.mp h).1,(dmem.mp h).2.1⟩) e (fy.trans z.symm)

omit [Fintype V] in
theorem pairEnd (hx : x ∈ X) (gx : g x = i) (ik : i ∈ K) (ij : i ∈ J) :
    x ∈ Z W X Y f g K J ∧ x ∉ D W X Y f g K J := by
  have y := disjoint_left.mp t.dis hx
  simp [zmem,dmem,hx,gx,t.xw hx,y,ik,ij]

theorem pairLock (kb : K ⊆ B) (jk : J ⊆ K) (two : J.card = 2)
    (ij : i ∈ J) (hx : x ∈ X) (gx : g x = i) (hy : y ∈ Y) (fy : f y = i)
    (kp : k ∈ P \ (K \ J)) (lp : l ∈ P \ (K \ J))
    (ik : i ≠ k) (il : i ≠ l) :
    ¬ Break G (· ∈ D W X Y f g K J) x f k l := by
  have m := t.pairEnd hx gx (jk ij) ij
  have n := t.swap.pairEnd hy fy (jk ij) ij
  rw [zswap,dswap] at n
  have cl : ∀ u ∈ Z W X Y f g K J, u ∉ D W X Y f g K J → u ≠ y → u ≠ x →
      ∀ v ∈ Z W X Y f g K J, v ∉ D W X Y f g K J → v ≠ y → v ≠ x → ¬ G.Adj u v := by
    let c := fun u => if u ∈ X then g u else f u
    have info (u) (h : u ∈ Z W X Y f g K J) (e : u ∉ D W X Y f g K J)
        (uy : u ≠ y) (ux : u ≠ x) : c u ∈ J.erase i := by
      rcases t.ends jk h e with ⟨q,r⟩|⟨q,r⟩
      · unfold c; rw [if_pos q]
        apply mem_erase.mpr
        exact ⟨fun eq => t.hg.2 _ (mem_sdiff.mpr ⟨t.xw q,disjoint_left.mp t.dis q⟩) _
          (mem_sdiff.mpr ⟨t.xw hx,disjoint_left.mp t.dis hx⟩) (t.cx q hx ux) (eq.trans gx.symm),r⟩
      · unfold c; rw [if_neg (disjoint_left.mp t.dis.symm q)]
        apply mem_erase.mpr
        exact ⟨fun eq => t.hf.2 _ (mem_sdiff.mpr ⟨t.yw q,disjoint_left.mp t.dis.symm q⟩) _
          (mem_sdiff.mpr ⟨t.yw hy,disjoint_left.mp t.dis.symm hy⟩) (t.cy q hy uy) (eq.trans fy.symm),r⟩
    intro u hu eu uy ux v hv ev vy vx e
    have s := card_erase_add_one ij
    have ce : c u = c v := (card_le_one.mp (show (J.erase i).card ≤ 1 by omega))
      _ (info u hu eu uy ux) _ (info v hv ev vy vx)
    unfold c at ce
    rcases t.ends jk hu eu with ⟨a,_⟩|⟨a,_⟩ <;> rcases t.ends jk hv ev with ⟨b,_⟩|⟨b,_⟩
    · rw [if_pos a,if_pos b] at ce
      exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw a,disjoint_left.mp t.dis a⟩) _
        (mem_sdiff.mpr ⟨t.xw b,disjoint_left.mp t.dis b⟩) e ce
    · rw [if_pos a,if_neg (disjoint_left.mp t.dis.symm b)] at ce
      exact t.cross _ a _ b e ce
    · rw [if_neg (disjoint_left.mp t.dis.symm a),if_pos b] at ce
      exact t.cross _ b _ a e.symm ce.symm
    · rw [if_neg (disjoint_left.mp t.dis.symm a),if_neg (disjoint_left.mp t.dis.symm b)] at ce
      exact t.hf.2 _ (mem_sdiff.mpr ⟨t.yw a,disjoint_left.mp t.dis.symm a⟩) _
        (mem_sdiff.mpr ⟨t.yw b,disjoint_left.mp t.dis.symm b⟩) e ce
  have high := (t.ranks kb jk).2
  have p₁ := card_sdiff_add_card_eq_card ((sdiff_subset (s := K) (t := J)).trans (kb.trans t.bp))
  have p₂ := card_sdiff_add_card_eq_card (kb.trans t.bp)
  have p₃ := card_sdiff_add_card_eq_card jk
  have ne : y ≠ x := fun eq => disjoint_left.mp t.dis hx (eq ▸ hy)
  have na : ¬ G.Adj y x := fun e => t.cross _ hx _ hy e.symm (gx.trans fy.symm)
  apply orderedCost _ n.1 m.1 n.2 m.2 ne na cl _ t.slicePaint (t.missing hy fy)
    (mem_sdiff.mpr ⟨t.bp (kb (jk ij)),fun h => (mem_sdiff.mp h).2 ij⟩) kp lp ik il
  · intro u h
    obtain ⟨w,d,e,r,s⟩ := dmem.mp h
    exact zmem.mpr ⟨w,fun _ => r,fun _ => s,.inl ⟨d,e⟩⟩
  · omega
end Frame
end E628.P83

/-! P83. A minimum trace need only be inclusion minimal.
The small part may contain an entire block removed from the large part. -/
namespace E628.P83
open Finset Block Partners Matched Mine628 OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W U C O A K H S : Finset V} {a b : ℕ} {w : V} {f g : V → ℕ} {P : Finset ℕ}

def Minimal (G : SimpleGraph V) (U C O : Finset V) (b : ℕ) :=
  O ⊆ U ∧ b ≤ rk G O ∧ ∀ Q ⊆ U, b ≤ rk G Q → Q ∩ C ⊆ O ∩ C → O ∩ C ⊆ Q ∩ C

theorem traceExists (r : b ≤ rk G U) (C : Finset V) :
    ∃ O ⊆ U, Critical G O b ∧ Minimal G U C O b ∧
      ∀ Q ⊆ U, b ≤ rk G Q → (O ∩ C).card ≤ (Q ∩ C).card := by
  classical
  let F := U.powerset.filter fun D => b ≤ rk G D
  have m : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl U),r⟩
  obtain ⟨D,h,least⟩ := exists_min_image F (fun S => (S ∩ C).card) ⟨U,m⟩
  obtain ⟨j,l⟩ := mem_filter.mp h
  obtain ⟨O,s,c⟩ := criticalExists l
  have ou := s.trans (mem_powerset.mp j)
  have bound (Q) (q : Q ⊆ U) (u : b ≤ rk G Q) : (O ∩ C).card ≤ (Q ∩ C).card :=
    (card_le_card (inter_subset_inter s (Subset.refl C))).trans
      (least Q (mem_filter.mpr ⟨mem_powerset.mpr q,u⟩))
  exact ⟨O,ou,c,⟨ou,c.1.ge,fun Q q u sub =>
    (eq_of_subset_of_card_le sub (bound Q q u)).ge⟩,bound⟩

/-- All colourings of the base have a blocked set supporting a b-core. -/
theorem supported (bal : a+b = rk G W + 1) (_uw : U ⊆ W) (cu : C ⊆ U)
    (st : Stable G C) (hf : Proper G (W \ U) f) (size : ((W \ U).image f).card < a) :
    b ≤ rk G ((U \ C) ∪ sig G (W \ U) C f) := by
  have dis : Disjoint (W \ U) C := disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (cu m)
  have h := absorb G hf st dis
  have l := cover (G := G) (show W ⊆ ((W \ U) ∪ (C \ sig G (W \ U) C f)) ∪
      ((U \ C) ∪ sig G (W \ U) C f) by
    intro v hv; simp only [mem_union,mem_sdiff]; grind)
  omega

theorem quota (bal : a+b = rk G W + 1) (uw : U ⊆ W) (cu : C ⊆ U)
    (st : Stable G C) (hf : Proper G (W \ U) f) (size : ((W \ U).image f).card < a)
    (bound : ∀ Q ⊆ U, b ≤ rk G Q → (O ∩ C).card ≤ (Q ∩ C).card) :
    (O ∩ C).card ≤ (sig G (W \ U) C f).card := by
  have s : sig G (W \ U) C f ⊆ C := fun _ h => ((sigMem G).mp h).1
  exact (bound _ (union_subset sdiff_subset (s.trans cu)) (supported bal uw cu st hf size)).trans
    (card_le_card (by intro x hx; simp only [mem_inter,mem_union,mem_sdiff] at hx; tauto))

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

theorem baseColors (bal : a+b = rk G W + 1) (ru : rk G U = b)
    (s : W \ U ⊆ A) (hf : Paint G A f P) (size : P.card+1 = a) :
    (W \ U).image f = P := by
  have lo := cover (G := G) (show W ⊆ (W \ U) ∪ U by
    intro z hz; simp only [mem_union,mem_sdiff]; tauto)
  have le : rk G (W \ U) ≤ ((W \ U).image f).card :=
    (color_minimum G _).2 ⟨f,fun _ h _ j => hf.2 _ (s h) _ (s j),rfl⟩
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact hf.1 _ (s hv)

/-- Exact signatures *in the base*, for every painting of the enlarged side. -/
theorem exactTrace (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W) (cu : C ⊆ U)
    (st : Stable G C) (m : Minimal G U C O b)
    (hf : Proper G (work W U C O) f) (size : ((work W U C O).image f).card < a) :
    sig G (W \ U) C f = O ∩ C := by
  have s : W \ U ⊆ work W U C O := subset_union_left
  have small := lt_of_le_of_lt (card_le_card (image_mono f s)) size
  have pr : Proper G (W \ U) f := fun _ h _ k => hf _ (s h) _ (s k)
  have sub : sig G (W \ U) C f ⊆ O ∩ C := by
    intro z hz
    obtain ⟨c,h⟩ := (sigMem G).mp hz
    refine mem_inter.mpr ⟨?_,c⟩
    by_contra n
    have zA : z ∈ work W U C O := mem_union_right _ (mem_sdiff.mpr ⟨c,n⟩)
    have used : f z ∈ (W \ U).image f := by
      by_contra nz
      have lo := cover (G := G) (show W ⊆ (W \ U) ∪ U by
        intro v hv; simp only [mem_union,mem_sdiff]; tauto)
      have w : ((W \ U).image f).card + 1 ≤ ((work W U C O).image f).card := by
        rw [← card_insert_of_notMem nz]
        exact card_le_card (insert_subset (mem_image_of_mem _ zA) (image_mono f s))
      have le : rk G (W \ U) ≤ ((W \ U).image f).card := (color_minimum G _).2 ⟨f,pr,rfl⟩
      omega
    obtain ⟨y,hy,e,eq⟩ := h _ used
    exact hf _ zA _ (s hy) e eq.symm
  have l := supported bal uw cu st pr small
  have r := m.2.2 _ (union_subset sdiff_subset ((sub.trans inter_subset_right).trans cu)) l
    (by intro v hv; simp only [mem_inter,mem_union,mem_sdiff] at hv; grind)
  exact Subset.antisymm sub fun v hv => (mem_union.mp (mem_inter.mp (r hv)).1).resolve_left
    (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hv).2)

omit [Fintype V] [DecidableEq V] in
theorem boundCard {T : Finset V} (hp : Paint G T f P) : (T.image f).card ≤ P.card := by
  apply card_le_card
  intro i h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact hp.1 _ hx

omit [Fintype V] in
omit [DecidableEq V] in
theorem shrink {T : Finset V} (hf : Paint G T f P) (s : A ⊆ T) : Paint G A f P :=
  ⟨fun _ h => hf.1 _ (s h),fun _ h _ k => hf.2 _ (s h) _ (s k)⟩

/-- The *same* outside colouring works on every minimum side simultaneously. -/
theorem simultaneous (bal : a+b = rk G W + 1) (ru : rk G U = b)
    (uw : U ⊆ W) (ou : O ⊆ U) (ro : b ≤ rk G O) (ns : ¬ Split G W a b) :
    ∃ f, Proper G (W \ O) f ∧ ((W \ O).image f).card < a ∧
      ∀ C ⊆ U, Stable G C → Minimal G U C O b → sig G (W \ U) C f = O ∩ C := by
  obtain ⟨g,hg,sz⟩ := (color_minimum G (W \ O)).1
  have low := lowOutside G ns (ou.trans uw) ro
  have u : ((W \ O).image g).card < a := sz ▸ low
  refine ⟨g,hg,u,fun C cu st m => ?_⟩
  have s : work W U C O ⊆ W \ O := by
    intro v hv; simp only [work,mem_sdiff,mem_union] at *; grind
  exact exactTrace ru bal uw cu st m (f := g) (fun _ k _ l => hg _ (s k) _ (s l))
    (lt_of_le_of_lt (card_le_card (image_mono g s)) u)

theorem sees (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hf : Paint G (work W U C O) f P) (size : P.card+1 = a) :
    P ⊆ (nb G (W \ U) w).image f := by
  have h := exactTrace ru bal uw cu st m hf.2 (by have := boundCard hf; omega)
  have p := baseColors bal ru (A := work W U C O) subset_union_left hf size
  intro i hi
  have t : w ∈ sig G (W \ U) C f := h.symm ▸ wo
  obtain ⟨z,hz,e,r⟩ := ((sigMem G).mp t).2 i (p.symm ▸ hi)
  exact mem_image.mpr ⟨z,(nbMem G).mpr ⟨hz,e⟩,r⟩

/-- The requested move S = C minus O succeeds at any deficient vertex. -/
theorem deficient (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (few : (nb G (W \ U) w).card + 1 < a) :
    a ≤ rk G (work W U C O) ∧ b ≤ rk G (W \ work W U C O) := by
  have s := (pieces uw cu m wo).2.1
  constructor
  · by_contra! h
    obtain ⟨g,hg,eq⟩ := (color_minimum G (work W U C O)).1
    let P := (work W U C O).image g
    have hp : Paint G (work W U C O) g P := ⟨fun _ r => mem_image_of_mem _ r,hg⟩
    have pe : P.card = rk G (work W U C O) := eq
    have l := cover (G := G) (show W ⊆ work W U C O ∪ U by
      intro v hv; simp only [work,mem_union,mem_sdiff]; tauto)
    have z := (card_le_card (sees ru bal uw cu st m wo hp (by omega))).trans card_image_le
    omega
  · exact m.2.1.trans (rmono G (by
      intro v hv
      exact mem_sdiff.mpr ⟨uw (m.1 hv),fun j => (mem_sdiff.mp (s j)).2 hv⟩))

/-- The components are in the enlarged domain. Both endpoints are in W minus U. -/
theorem traceLock {i j : ℕ} (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hf : Paint G (work W U C O) f P) (size : P.card+1 = a) (ip : i ∈ P) (jp : j ∈ P) :
    ¬ Break G (· ∈ work W U C O) w f i j := by
  intro bad
  obtain ⟨h,good,miss,law⟩ := flip G (· ∈ work W U C O)
    (f := f) (fun x y hx hy => hf.2 _ hx _ hy) bad
  have ok : Paint G (work W U C O) h P := by
    refine ⟨fun x hx => ?_,fun x hx y hy => good x y hx hy⟩
    rcases law x with e|⟨_,e|e⟩
    · rw [e]; exact hf.1 _ hx
    · rw [e]; exact ip
    · rw [e]; exact jp
  obtain ⟨z,hz,e⟩ := mem_image.mp (sees ru bal uw cu st m wo ok size ip)
  obtain ⟨u,l⟩ := (nbMem G).mp hz
  exact miss z (mem_union_left _ u) l e

/-- For *each* colouring of the opposite remainder, there are a-1
distinct neighbours in the base which see every opposite colour. -/
theorem twoSided (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hf : Paint G (work W U C O) f P) (size : P.card+1 = a)
    (hg : Proper G (rest U C O w) g) (sg : ((rest U C O w).image g).card < b) :
    P ⊆ ((nb G (W \ U) w ∩ sig G (rest U C O w) W g).image f) := by
  let L := rest U C O w
  have e : W \ insert w L = work W U C O := (pieces uw cu m wo).1
  have p : Proper G (W \ insert w L) f := e.symm ▸ hf.2
  have n : ((W \ insert w L).image f).card < a := by rw [e]; have := boundCard hf; omega
  have u := baseColors bal ru (A := work W U C O) subset_union_left hf size
  intro i hi
  have h : i ∈ (W \ insert w L).image f := by
    rw [e]; exact image_mono f (show W \ U ⊆ work W U C O from subset_union_left) (u.symm ▸ hi)
  obtain ⟨z,hz,adj,j⟩ := forcedColors G bal p n hg sg h
  obtain ⟨l,t⟩ := (sigMem G).mp hz
  obtain ⟨zw,out⟩ := mem_sdiff.mp l
  have zwk : z ∈ work W U C O := by
    rw [← e]
    exact mem_sdiff.mpr ⟨zw,by simp [out,adj.ne.symm,L]⟩
  have zku := (mem_union.mp zwk).resolve_right
    (fun q => st w (mem_inter.mp wo).2 z (mem_sdiff.mp q).1 adj)
  exact mem_image.mpr ⟨z,mem_inter.mpr ⟨(nbMem G).mpr ⟨zku,adj⟩,(sigMem G).mpr ⟨zw,t⟩⟩,j⟩

theorem dualMove (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hg : Proper G (rest U C O w) g) (sg : ((rest U C O w).image g).card < b)
    (few : (nb G (W \ U) w ∩ sig G (rest U C O w) W g).card + 1 < a) :
    a ≤ rk G (work W U C O) ∧ b ≤ rk G (W \ work W U C O) := by
  have s := (pieces uw cu m wo).2.1
  constructor
  · by_contra! h
    obtain ⟨f,hf,eq⟩ := (color_minimum G (work W U C O)).1
    let Q := (work W U C O).image f
    have hp : Paint G (work W U C O) f Q := ⟨fun _ r => mem_image_of_mem _ r,hf⟩
    have pe : Q.card = rk G (work W U C O) := eq
    have l := cover (G := G) (show W ⊆ work W U C O ∪ U by
      intro v hv; simp only [work,mem_union,mem_sdiff]; tauto)
    have z := (card_le_card (twoSided ru bal uw cu st m wo hp (by omega) hg sg)).trans card_image_le
    omega
  · exact m.2.1.trans (rmono G (by
      intro v hv
      exact mem_sdiff.mpr ⟨uw (m.1 hv),fun j => (mem_sdiff.mp (s j)).2 hv⟩))

/-- In the equality case every neighbour separately restores b on the opposite
remainder. This is stronger than occupying different colours in the base. -/
theorem exactDegree (ru : rk G U = b) (bal : a+b = rk G W + 1) (uw : U ⊆ W)
    (cu : C ⊆ U) (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hf : Paint G (work W U C O) f P) (size : P.card+1 = a)
    (eq : (nb G (W \ U) w).card + 1 = a) :
    Set.InjOn f (↑(nb G (W \ U) w)) ∧
      ∀ z ∈ nb G (W \ U) w, b ≤ rk G (insert z (rest U C O w)) := by
  have all := sees ru bal uw cu st m wo hf size
  have u := card_le_card all
  have e := card_image_le (s := nb G (W \ U) w) (f := f)
  have inj : Set.InjOn f (↑(nb G (W \ U) w)) := card_image_iff.mp (by omega)
  refine ⟨inj,fun z hz => ?_⟩
  by_contra! h
  let L := rest U C O w
  obtain ⟨g,hg,r⟩ := (color_minimum G (insert z L)).1
  have small : ((insert z L).image g).card < b := r ▸ h
  have l : L ⊆ insert z L := subset_insert _ _
  have good : Proper G L g := fun _ x _ y => hg _ (l x) _ (l y)
  have low := lt_of_le_of_lt (card_le_card (image_mono g l)) small
  have t := twoSided ru bal uw cu st m wo hf size good low
  have p := card_le_card t
  have j : nb G (W \ U) w ∩ sig G L W g = nb G (W \ U) w :=
    eq_of_subset_of_card_le inter_subset_left (by
      have k := p.trans card_image_le
      exact le_trans (by omega : (nb G (W \ U) w).card ≤ P.card) k)
  have mem := (mem_inter.mp (show z ∈ nb G (W \ U) w ∩ sig G L W g from j.symm ▸ hz)).2
  have ub : ((insert z L).image g).card ≤ (L.image g).card := by
    have rl := cover (G := G) (show W ⊆ work W U C O ∪ insert w L by
      intro v hv
      by_cases p : v ∈ insert w L
      · exact mem_union_right _ p
      exact mem_union_left _ ((pieces uw cu m wo).1 ▸ mem_sdiff.mpr ⟨hv,p⟩))
    have sl := cost hf
    have bd := runion G {w} L
    rw [singleton_union] at bd
    have sw := OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G (rk G) (color_minimum G) {w}
    rw [card_singleton] at sw
    have cl : rk G L ≤ (L.image g).card := (color_minimum G L).2 ⟨g,good,rfl⟩
    omega
  have used : g z ∈ L.image g := by
    by_contra n
    rw [image_insert,card_insert_of_notMem n] at ub
    omega
  obtain ⟨x,hx,adj,c⟩ := ((sigMem G).mp mem).2 _ used
  exact hg _ (mem_insert_self _ _) _ (l hx) adj c.symm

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

/-! P83. The paths for two spare colours can be made local.
This does not assert that paths using another terminal label are local. -/
namespace E628.P83
open Finset Block Partners Matched Mine628
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {W X Y H R : Finset V} {f g : V → ℕ} {P B K : Finset ℕ}
  {x u : V} {i k l : ℕ}

def arm (W X Y : Finset V) (f g : V → ℕ) (K : Finset ℕ) (i : ℕ) :=
  (D W X Y f g K {i}).filter fun v => f v ∉ K

omit [Fintype V] in
theorem armInfo (h : u ∈ arm W X Y f g K i) :
    u ∈ D W X Y f g K ∅ ∨ g u = i := by
  obtain ⟨d,n⟩ := mem_filter.mp h
  simp only [dmem,mem_sdiff,mem_singleton,notMem_empty] at *
  grind
namespace Frame
variable (t : Frame G W X Y f g P B)
include t
omit [Fintype V] in
theorem armPaint : Paint G (arm W X Y f g K i) f (P \ K) := by
  have d : arm W X Y f g K i ⊆ D W X Y f g K {i} := filter_subset _ _
  have p := shrink t.slicePaint d
  exact ⟨fun v h => mem_sdiff.mpr ⟨(mem_sdiff.mp (p.1 v h)).1,(mem_filter.mp h).2⟩,p.2⟩

omit [Fintype V] in
theorem tip (hx : x ∈ X) (gx : g x = i) (hu : u ∈ arm W X Y f g K i)
    (e : G.Adj x u) : u ∈ D W X Y f g K ∅ := by
  refine (armInfo hu).resolve_right (fun q => ?_)
  obtain ⟨w,_,ny,_⟩ := dmem.mp (mem_filter.mp hu).1
  exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw hx,disjoint_left.mp t.dis hx⟩)
    _ (mem_sdiff.mpr ⟨w,ny⟩) e (gx.trans q.symm)

theorem armHigh (kb : K ⊆ B) (ik : i ∈ K) (hx : x ∈ X) (gx : g x = i) :
    (P \ K).card < rk G (insert x (arm W X Y f g K i)) := by
  have jk := singleton_subset_iff.mpr ik
  have h := (t.ranks kb jk).2
  rw [card_singleton] at h
  have s : Z W X Y f g K {i} ⊆ insert x (arm W X Y f g K i) ∪ strip W X f {i} := by
    intro u hu
    by_cases d : u ∈ D W X Y f g K {i}
    · obtain ⟨w,n,_,v,_⟩ := dmem.mp d
      by_cases c : f u ∈ K
      · have m : f u ∈ ({i} : Finset ℕ) := by
          by_contra z; exact v (mem_sdiff.mpr ⟨c,z⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨w,n⟩,m⟩)
      exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨d,c⟩))
    rcases t.ends jk hu d with ⟨a,b⟩|⟨a,b⟩
    · have eq : u = x := by
        by_contra n
        exact t.hg.2 _ (mem_sdiff.mpr ⟨t.xw a,disjoint_left.mp t.dis a⟩)
          _ (mem_sdiff.mpr ⟨t.xw hx,disjoint_left.mp t.dis hx⟩)
          (t.cx a hx n) ((mem_singleton.mp b).trans gx.symm)
      exact mem_union_left _ (mem_insert.mpr (.inl eq))
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨t.yw a,disjoint_left.mp t.dis.symm a⟩,b⟩)
  have l := (cover (G := G) s).trans (Nat.add_le_add_left (stripCost t.hf _) _)
  rw [card_singleton] at l
  omega

theorem commonLink (kb : K ⊆ B) (ik : i ∈ K) (hx : x ∈ X) (gx : g x = i)
    (pk : k ∈ P \ K) (pl : l ∈ P \ K) (ne : k ≠ l) :
    ∃ u v, G.Adj x u ∧ G.Adj x v ∧ u ∈ D W X Y f g K ∅ ∧ v ∈ D W X Y f g K ∅ ∧
      f u = k ∧ f v = l ∧ ∃ p : G.Walk u v, Route G (arm W X Y f g K i) x p ∧
        ∀ z ∈ p.support, (f z = k ∨ f z = l) ∧ (z ∈ D W X Y f g K ∅ ∨ g z = i) := by
  have cut := noCut t.armPaint pk pl (t.armHigh kb ik hx gx)
  obtain ⟨u,v,a,b,c,d,p,j,o,s⟩ := linkedPath t.armPaint.2 ne cut
  exact ⟨u,v,a,b,t.tip hx gx (s _ p.start_mem_support).1 a,
    t.tip hx gx (s _ p.end_mem_support).1 b,c,d,p,⟨a,b,j,o,fun _ h => (s _ h).1⟩,
    fun _ h => ⟨(s _ h).2,armInfo (s _ h).1⟩⟩

/-- For b=3, either an odd path rooted at the terminal survives in R,
or an internal vertex in H uses the opposite terminal colour. -/
theorem bridge (kb : K ⊆ B) (ik : i ∈ K) (hx : x ∈ X) (gx : g x = i)
    (pk : k ∈ P \ K) (pl : l ∈ P \ K) (ne : k ≠ l)
    (hw : H ⊆ W \ D W X Y f g K ∅) (br : rk G (W \ H) ≤ 2) :
    (x ∈ H ∧ ∃ u v, ∃ p : G.Walk u v, Route G (W \ H) x p ∧
      Route G (arm W X Y f g K i) x p) ∨
    ∃ z ∈ H, z ∈ arm W X Y f g K i ∧ g z = i ∧ (f z = k ∨ f z = l) ∧ ¬ G.Adj x z := by
  obtain ⟨u,v,_,_,_,_,_,_,p,r,h⟩ := t.commonLink kb ik hx gx pk pl ne
  by_cases exit : ∃ z ∈ p.support, z ∈ H
  · obtain ⟨z,j,m⟩ := exit
    have a := r.2.2.2.2 z j
    have s := (mem_sdiff.mp (hw m)).2
    exact .inr ⟨z,m,a,(h z j).2.resolve_left s,(h z j).1,fun e => s (t.tip hx gx a e)⟩
  have sub : ∀ z ∈ p.support, z ∈ W \ H := fun z j =>
    mem_sdiff.mpr ⟨(dmem.mp (mem_filter.mp (r.2.2.2.2 _ j)).1).1,fun m => exit ⟨z,j,m⟩⟩
  have xh : x ∈ H := by
    by_contra o
    have z : insert x p.support.toFinset ⊆ W \ H :=
      insert_subset (mem_sdiff.mpr ⟨t.xw hx,o⟩) (fun _ j => sub _ (List.mem_toFinset.mp j))
    exact absurd ((routeHigh r).trans ((rmono G z).trans br)) (by decide)
  exact .inl ⟨xh,u,v,p,⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,sub⟩,r⟩
end Frame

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

omit [Fintype V] in
theorem budget {n t : ℕ} (pk : Packing G N L b n)
    (lower : ∀ I ⊆ N, Stable G I → b ≤ rk G (L ∪ I) → t ≤ I.card) :
    n * t ≤ N.card := by
  obtain ⟨I,s,F,good,dis⟩ := pk
  have sub : I.biUnion F ⊆ N := by
    intro x hx
    obtain ⟨i,h,z⟩ := mem_biUnion.mp hx
    exact (good i h).1 z
  have l := card_le_card sub
  rw [card_biUnion (show (↑I : Set ℕ).PairwiseDisjoint F from
    fun _ h _ k ne => dis _ h _ k ne)] at l
  apply le_trans _ l
  rw [← s,← Nat.nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i h =>
    lower _ (good i h).1 (good i h).2.1 (good i h).2.2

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

/-- There are disjoint stable blocks consisting entirely of vertices locked
in the original painting. No simultaneous choice of the refits is needed. -/
theorem frozenPacking (bal : a+b = rk G W + 1) (uw : U ⊆ W) (cu : C ⊆ U)
    (st : Stable G C) (m : Minimal G U C O b) (wo : w ∈ O ∩ C)
    (hf : Paint G (work W U C O) f P) (size : P.card+1 = a) :
    Packing G (tight G (work W U C O) f P (nb G (W \ U) w)) (rest U C O w) b (a-1) := by
  let A := work W U C O
  let N := tight G A f P (nb G (W \ U) w)
  let F (i : ℕ) := N.filter fun z => f z = i
  let L := rest U C O w
  have d := pieces uw cu m wo
  have ns : N ⊆ A := fun _ h => mem_union_left _ ((nbMem G).mp (tightMem.mp h).1).1
  refine ⟨P,by omega,F,?_,?_⟩
  · intro i hi
    have sub : F i ⊆ N := filter_subset _ _
    have ind : Stable G (F i) := by
      intro x h y k e
      exact hf.2 _ (ns (sub h)) _ (ns (sub k)) e
        ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
    refine ⟨sub,ind,?_⟩
    obtain ⟨g,hg,law⟩ := refit hf hi
    have missing (z) (h : z ∈ A \ F i) (e : G.Adj w z) : g z ≠ i := by
      intro j
      obtain ⟨p,q⟩ := mem_sdiff.mp h
      have u := (mem_union.mp p).resolve_right (fun h' =>
        st _ (mem_inter.mp wo).2 _ (mem_sdiff.mp h').1 e)
      obtain ⟨j',r⟩ := law z p j
      exact q (mem_filter.mpr ⟨tightMem.mpr ⟨(nbMem G).mpr ⟨u,e⟩,r⟩,j'⟩)
    have val : rk G (insert w (A \ F i)) ≤ P.card := by
      apply cost (f := fun x => if x = w then i else g x)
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

end E628.P83

#print axioms E628.P83.outsideFace
#print axioms E628.P83.nonedgeHall
#print axioms E628.P83.exterior
#print axioms E628.P83.frameExists
#print axioms E628.P83.zmem
#print axioms E628.P83.dmem
#print axioms E628.P83.zinter
#print axioms E628.P83.zzero
#print axioms E628.P83.layer
#print axioms E628.P83.cost
#print axioms E628.P83.stripCost
#print axioms E628.P83.cover
#print axioms E628.P83.criticalExists
#print axioms E628.P83.Frame.boxCosts
#print axioms E628.P83.Frame.oldCost
#print axioms E628.P83.Frame.ranks
#print axioms E628.P83.Frame.core
#print axioms E628.P83.Frame.commonCore
#print axioms E628.P83.Frame.swap
#print axioms E628.P83.Frame.term
#print axioms E628.P83.zswap
#print axioms E628.P83.dswap
#print axioms E628.P83.three
#print axioms E628.P83.orderedCost
#print axioms E628.P83.Frame.ends
#print axioms E628.P83.Frame.slicePaint
#print axioms E628.P83.Frame.missing
#print axioms E628.P83.Frame.pairEnd
#print axioms E628.P83.Frame.pairLock
#print axioms E628.P83.traceExists
#print axioms E628.P83.supported
#print axioms E628.P83.quota
#print axioms E628.P83.ceiling
#print axioms E628.P83.pieces
#print axioms E628.P83.baseColors
#print axioms E628.P83.exactTrace
#print axioms E628.P83.boundCard
#print axioms E628.P83.shrink
#print axioms E628.P83.simultaneous
#print axioms E628.P83.sees
#print axioms E628.P83.deficient
#print axioms E628.P83.traceLock
#print axioms E628.P83.twoSided
#print axioms E628.P83.dualMove
#print axioms E628.P83.exactDegree
#print axioms E628.P83.prepare
#print axioms E628.P83.stableBatch
#print axioms E628.P83.parityTwo
#print axioms E628.P83.linkedPath
#print axioms E628.P83.noCut
#print axioms E628.P83.switchSide
#print axioms E628.P83.routeOfHigh
#print axioms E628.P83.routeHigh
#print axioms E628.P83.countSide
#print axioms E628.P83.half
#print axioms E628.P83.shortestExists
#print axioms E628.P83.minSides
#print axioms E628.P83.armInfo
#print axioms E628.P83.Frame.armPaint
#print axioms E628.P83.Frame.tip
#print axioms E628.P83.Frame.armHigh
#print axioms E628.P83.Frame.commonLink
#print axioms E628.P83.Frame.bridge
#print axioms E628.P83.pack
#print axioms E628.P83.packMove
#print axioms E628.P83.budget
#print axioms E628.P83.tightMem
#print axioms E628.P83.refit
#print axioms E628.P83.frozenPacking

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
Uniform failure of that packing condition is open.
-/
