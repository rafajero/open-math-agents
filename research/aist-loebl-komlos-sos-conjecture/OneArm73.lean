import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Permutation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic
/-!
# A simultaneous arm from an arbitrary anchor on a five-high rail, LKS-73
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Theorem one73 holds in a hypothetical minimum counterexample, k at least 16.
The four links may all be rematched. No change of the ordered highs.
This is a partial result. Credit to @PhantasticUniverse for deletion,
the LKS_H2 project for the degree notation, and Mathlib for Hall.
The maximal tight-set argument uses the Entrance lemmas (DR35).
-/
namespace LKS_H2
open SimpleGraph
def degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborFinset v ∩ X).card
lemma degIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
lemma degIn_union_of_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (v : Fin n) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  unfold degIn
  rw [Finset.inter_union_distrib_left]
  refine Finset.card_union_of_disjoint ?_
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY
end LKS_H2
open SimpleGraph Finset LKS_H2
namespace LKS.Nine
variable {n : ℕ}
theorem splitDegree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (i : Fin n) : degIn G H i + degIn G Hᶜ i = G.degree i := by
  rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
end LKS.Nine
namespace LKS.Minimal
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
def high (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : Finset (Fin n) :=
  univ.filter fun x => k ≤ G.degree x
variable [DecidableRel G.Adj]
end LKS.Minimal

/-!
# LKS-12. Low-vertex expansion in a smallest median counterexample

@rafajero with Codex. The deletion argument adapts @PhantasticUniverse's
Lemma 5 in `blw_step` (the R1.H2 proof). Reindexing uses the induced-graph
degree and copy lemmas from Mathlib.
-/

open SimpleGraph Finset LKS_H2

namespace LKS.Minimal

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- A host with the median-degree property that omits the fixed graph. -/
def IsCounterexample (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  0 < n ∧ n ≤ 2*(high G k).card ∧ ¬ Nonempty (T.Copy G)

/-- The fixed graph has a median counterexample of a given positive order. -/
def BadOrder (T : SimpleGraph (Fin (k+1))) (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj), @IsCounterexample n k T G dec

/-- A median counterexample of smallest positive order for the fixed graph. -/
def IsMinimal (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  IsCounterexample T G ∧ ∀ m < n, ¬ BadOrder T m

/-- Existence of a smallest counterexample, with order at most that of
the given counterexample. -/
theorem exists_minimal [DecidableRel G.Adj] (fail : IsCounterexample T G) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (dec : DecidableRel J.Adj),
      m ≤ n ∧ @IsMinimal m k T J dec := by
  classical
  have existsBad : ∃ m, BadOrder T m := ⟨n,G,inferInstance,fail⟩
  obtain ⟨J,dec,failJ⟩ := Nat.find_spec existsBad
  exact ⟨Nat.find existsBad,J,dec,Nat.find_min' existsBad ⟨G,inferInstance,fail⟩,
    failJ,fun _ hm => Nat.find_min existsBad hm⟩

/-- Reindex a nonempty induced subgraph on a finset. Its retained high
vertices certify the median hypothesis if all their neighbors are retained. -/
theorem restrict_failure [DecidableRel G.Adj] (R K : Finset (Fin n))
    (nonempty : R.Nonempty) (sub : K ⊆ R)
    (keep : ∀ x ∈ K, G.neighborFinset x ⊆ R)
    (large : ∀ x ∈ K, k ≤ G.degree x) (median : R.card ≤ 2*K.card)
    (fail : ¬ Nonempty (T.Copy G)) :
    BadOrder T R.card := by
  classical
  let G₀ := G.induce (R : Set (Fin n))
  let e : (R : Type) ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let J := G₀.comap e.symm
  let iso : J ≃g G₀ := SimpleGraph.Iso.comap e.symm G₀
  let embed : (K : Type) ↪ Fin R.card :=
    ⟨fun x => e ⟨x.val,sub x.property⟩,fun x y eq =>
      Subtype.ext (congrArg (fun v : (R : Type) => v.val) (e.injective eq))⟩
  let kept := K.attach.map embed
  have kept_card : kept.card = K.card := by simp [kept]
  have retained (x : (K : Type)) : J.degree (embed x) = G.degree x.val := by
    let v : (R : Type) := ⟨x.val,sub x.property⟩
    have keeps : G.neighborSet v ⊆ (R : Set (Fin n)) := fun u hu =>
      keep x.val x.property ((G.mem_neighborFinset _ _).mpr hu)
    have eq := iso.degree_eq (e v)
    change G₀.degree (e.symm (e v)) = J.degree (e v) at eq
    rw [e.symm_apply_apply] at eq
    have preserve : G₀.degree v = G.degree v.val := by
      have h := SimpleGraph.degree_induce_of_neighborSet_subset
        (G := G) (s := (R : Set (Fin n))) (v := v) keeps
      unfold SimpleGraph.degree at h ⊢
      convert h using 2
      ext a
      simp only [SimpleGraph.mem_neighborFinset]
      rfl
    exact eq.symm.trans preserve
  have highCount : K.card ≤ (high J k).card := by
    rw [← kept_card]
    apply card_le_card
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [retained]; exact large x.val x.property⟩
  let mapBack := (SimpleGraph.Copy.induce G (R : Set (Fin n))).comp iso.toCopy
  exact ⟨J,inferInstance,card_pos.mpr nonempty,median.trans (Nat.mul_le_mul_left _ highCount),
    fun ⟨copy⟩ => fail ⟨mapBack.comp copy⟩⟩

variable [DecidableRel G.Adj]

/-- The high vertices adjacent to at least one vertex of a given set. -/
noncomputable def highNeighbors (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (high G k).filter fun h => ∃ a ∈ A, G.Adj a h


end LKS.Minimal
open SimpleGraph Finset LKS_H2
open LKS.Minimal (high highNeighbors IsMinimal restrict_failure)

namespace LKS.Closed

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}

/-- The high vertices touched by a deleted set, including its own highs. -/
noncomputable def highClosure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  (A ∩ high G k) ∪ highNeighbors G k A

/-- The deletion count includes any high vertices in the deleted set and
the full slack in the median inequality. -/
theorem deletion_bound (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (proper : A ≠ univ) :
    A.card + 2 * (high G k).card < n + 2 * (highClosure G k A).card := by
  classical
  let H := high G k
  let S := highClosure G k A
  let R : Finset (Fin n) := univ \ A
  let K := H \ S
  have Ssub : S ⊆ H := union_subset inter_subset_right (filter_subset _ _)
  have Rne : R.Nonempty := sdiff_nonempty.mpr (fun all =>
    proper (Subset.antisymm (subset_univ A) all))
  have Ksub : K ⊆ R := by
    intro x hx
    obtain ⟨xh, xs⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun xa =>
      xs (mem_union_left _ (mem_inter.mpr ⟨xa, xh⟩))⟩
  have nbr (x : Fin n) (hx : x ∈ K) : G.neighborFinset x ⊆ R := by
    intro y hy
    obtain ⟨xh, xs⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun ya => xs (mem_union_right _
      (mem_filter.mpr ⟨xh, y, ya, ((G.mem_neighborFinset _ _).mp hy).symm⟩))⟩
  have rCard : R.card + A.card = n := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ A)
  have kCard : K.card + S.card = H.card := card_sdiff_add_card_eq_card Ssub
  have pos := card_pos.mpr nonempty
  have small : R.card < n := by omega
  by_contra! deficit
  change n + 2 * S.card ≤ A.card + 2 * H.card at deficit
  have median : R.card ≤ 2 * K.card := by omega
  exact minimal.2 R.card small
    (restrict_failure R K Rne Ksub nbr
      (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2) median minimal.1.2.2)

/-- For a nonempty low set, all the loss of high vertices comes from its
neighbors. The slack permits reserving that many additional Hall slots. -/
theorem low_expansion_with_slack (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (low : A ⊆ (high G k)ᶜ) :
    A.card + (2 * (high G k).card - n) < 2 * (highNeighbors G k A).card := by
  classical
  have host : 0 < n := minimal.1.1
  have median : n ≤ 2 * (high G k).card := minimal.1.2.1
  have highNe : (high G k).Nonempty := card_pos.mp (by omega)
  obtain ⟨v, vh⟩ := highNe
  have proper : A ≠ univ := fun eq => (mem_compl.mp (low (eq.symm ▸ mem_univ v))) vh
  have dis : Disjoint A (high G k) := disjoint_left.mpr
    (fun _ yA yH => (mem_compl.mp (low yA)) yH)
  have del := deletion_bound minimal A nonempty proper
  rw [highClosure, disjoint_iff_inter_eq_empty.mp dis, empty_union] at del
  omega


end LKS.Closed
open Finset
namespace Entrance

variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

def Hall (L : I → Finset V) := ∀ U : Finset I, U.card ≤ (U.biUnion L).card

def Tight (L : I → Finset V) (U : Finset I) := (U.biUnion L).card = U.card

def Avoid (L : I → Finset V) (b : V) :=
  ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ f i ≠ b

omit [Fintype I] in
theorem joinTight {L : I → Finset V} (h : Hall L) {U W : Finset I}
    (u : Tight L U) (w : Tight L W) : Tight L (U ∪ W) := by
  have sub : (U ∩ W).biUnion L ⊆ U.biUnion L ∩ W.biUnion L :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  have ha := (h (U ∩ W)).trans (card_le_card sub)
  have hb := h (U ∪ W)
  have hc := card_union_add_card_inter U W
  have hd := card_union_add_card_inter (U.biUnion L) (W.biUnion L)
  unfold Tight at *
  rw [union_biUnion] at hb ⊢
  omega

theorem largest {L : I → Finset V} (h : Hall L) :
    ∃ M, Tight L M ∧ ∀ U, Tight L U → U ⊆ M := by
  classical
  let K := univ.filter (Tight L)
  have he : ∅ ∈ K := by simp [K, Tight]
  obtain ⟨M, hm, top⟩ := exists_max_image K card ⟨_, he⟩
  have ht := (mem_filter.mp hm).2
  refine ⟨M, ht, fun U hu => ?_⟩
  have e : M = M ∪ U := eq_of_subset_of_card_le subset_union_left
    (top _ (mem_filter.mpr ⟨mem_univ _, joinTight h ht hu⟩))
  exact union_eq_left.mp e.symm

omit [DecidableEq I] in
theorem avoidIff {L : I → Finset V} (h : Hall L) (b : V) :
    Avoid L b ↔ ∀ U, Tight L U → b ∉ U.biUnion L := by
  have eq (U : Finset I) :
      U.biUnion (fun i => (L i).erase b) = (U.biUnion L).erase b := by
    ext x
    simp only [mem_biUnion, mem_erase]
    constructor
    · rintro ⟨i, hi, hne, hx⟩
      exact ⟨hne, i, hi, hx⟩
    · rintro ⟨hne, i, hi, hx⟩
      exact ⟨i, hi, hne, hx⟩
  have step : Avoid L b ↔ ∀ U : Finset I, U.card ≤ ((U.biUnion L).erase b).card := by
    simp_rw [← eq]
    rw [all_card_le_biUnion_card_iff_existsInjective']
    simp only [Avoid, mem_erase, and_comm]
  rw [step]
  constructor
  · intro k U hu hb
    have := k U
    have := card_erase_add_one hb
    unfold Tight at hu
    omega
  · intro k U
    by_cases hb : b ∈ U.biUnion L
    · have hn : (U.biUnion L).card ≠ U.card := fun e => k U e hb
      have := card_erase_add_one hb
      have := h U
      omega
    · rw [erase_eq_of_notMem hb]
      exact h U
end Entrance
namespace LKS.Spider
variable {n : ℕ}
def zone62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (i : Fin n) := G.neighborFinset i ∩ H
def Offer57 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x i w : Fin n) : Prop :=
  G.Adj x i ∧ i ∉ S ∧ w ∈ H ∧ w ∉ S ∧ (i=w ∨ (i ∉ H ∧ G.Adj i w))
end LKS.Spider
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {Q H S X Y B C W Z A : Finset (Fin n)} {x y z u v w : Fin n}
open scoped Classical

theorem zone69 : z ∈ zone62 G A y ↔ G.Adj y z ∧ z ∈ A := by simp [zone62]
theorem grp69 (D : Finset (Fin n)) (a : x ∈ D) (s : zone62 G H x ⊆ D) :
 degIn G H x + 1 ≤ D.card := by
 have e : x ∉ zone62 G H x := fun m => (zone69.mp m).1.ne rfl
 exact (card_insert_of_notMem e) ▸ card_le_card (insert_subset a s)
theorem minHigh70 (mi : IsMinimal T G) (eq : H=high G k) : k < 2*H.card := by
 have a := mi.1.1
 have b := mi.1.2.1
 rw [←eq] at b
 obtain ⟨v,m⟩ := card_pos.mp (show 0<H.card by omega)
 have t := (mem_filter.mp (eq ▸ m : v ∈ high G k)).2
 have l := G.degree_lt_card_verts v
 rw [Fintype.card_fin] at l
 omega
noncomputable def shut70 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H S : Finset (Fin n)) :=
 S.filter fun x => zone62 G H x ⊆ S
noncomputable def trap70 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H S : Finset (Fin n)) :=
 Hᶜ.filter fun x => zone62 G H x ⊆ S

theorem joint70 (mi : IsMinimal T G) (eq : H = high G k) (sh : S ⊆ H)
 (sm : S.card < H.card) (ne : (shut70 G H S).Nonempty) :
 2*H.card-n+(shut70 G H S).card+(trap70 G H S).card+1 ≤ 2*S.card := by
 classical
 subst H
 let H := high G k
 let D := shut70 G H S
 let F := trap70 G H S
 have dh : D ⊆ H := (filter_subset _ _).trans sh
 have fl : F ⊆ Hᶜ := filter_subset _ _
 have sub : Closed.highClosure G k (D ∪ F) ⊆ S := by
   intro v m
   rcases mem_union.mp m with a|a
   · obtain ⟨b,h⟩ := mem_inter.mp a
     exact (mem_filter.mp ((mem_union.mp b).resolve_right (fun u => mem_compl.mp (fl u) h))).1
   obtain ⟨h,u,t,e⟩ := mem_filter.mp a
   have z : v ∈ zone62 G H u := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,h⟩
   rcases mem_union.mp t with f|f
   · exact (mem_filter.mp f).2 z
   exact (mem_filter.mp f).2 z
 have pr : D ∪ F ≠ univ := by
   intro u
   apply (not_le.mpr sm)
   apply card_le_card
   intro i m
   have p : i ∈ D ∪ F := u.symm ▸ mem_univ i
   exact (mem_filter.mp ((mem_union.mp p).resolve_right (fun f => mem_compl.mp (fl f) m))).1
 have t := Closed.deletion_bound mi (D ∪ F) (ne.mono subset_union_left) pr
 rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b => mem_compl.mp (fl b) (dh a))] at t
 have b := card_le_card sub
 have l := mi.1.2.1
 unfold D F H at *
 omega
end LKS.Spider
namespace LKS.Spider
def Pack69 {n : ℕ} {α : Type*} (G : SimpleGraph (Fin n)) (H B : Finset (Fin n)) (r : α → Fin n) :=
 ∃ f g, Function.Injective f ∧ Function.Injective g ∧ ∀ i, Offer57 G H B (r i) (f i) (g i)

end LKS.Spider
namespace LKS.Spider
variable {n : ℕ}
variable {α ι : Type} [Fintype ι]
def Joint70 (G : SimpleGraph (Fin n)) (H Q : Finset (Fin n))
 (r : α → Fin n) (L : ι → Finset (Fin n)) :=
 ∃ b, Function.Injective b ∧ (∀ i, b i ∈ L i) ∧ Pack69 G H (Q ∪ univ.image b) r
end LKS.Spider
open SimpleGraph Finset LKS_H2 LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H A I X Y B C : Finset (Fin n)} {x y z u v w : Fin n}
def near67 (i : Fin 4) (j : Fin 5) := j=i.castSucc ∨ j=i.succ
structure Rail69 (G : SimpleGraph (Fin n)) (H A : Finset (Fin n)) where
 a : Fin 5 → Fin n
 c : Fin 4 → Fin n
 ai : Function.Injective a
 ci : Function.Injective c
 ah : ∀ i, a i ∈ A
 cl : ∀ i, c i ∉ H
 ed : ∀ i j, near67 i j → G.Adj (c i) (a j)

variable (P : Rail69 G H A)
def Rail69.q := univ.image P.a
def Rail69.b := univ.image P.c
open scoped Classical
section
omit [DecidableRel G.Adj]
theorem Rail69.mem (j : Fin 5) : P.a j ∈ P.q := mem_image_of_mem _ (mem_univ _)
theorem Rail69.used (j : Fin 4) : P.c j ∈ P.b := mem_image_of_mem _ (mem_univ _)
theorem Rail69.sub : P.q ⊆ A := by
 rintro _ m
 obtain ⟨i,_,rfl⟩ := mem_image.mp m
 exact P.ah i
theorem Rail69.sz : P.q.card=5 ∧ P.b.card=4 := by
 simp [Rail69.q,Rail69.b,card_image_of_injective _ P.ai,card_image_of_injective _ P.ci]
end
end LKS.Spider
namespace LKS.Spider
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {H A : Finset (Fin n)}
variable (P : Rail69 G H A) {x y v : Fin n}

noncomputable def links71 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (a : Fin 5 → Fin n) := by
 classical
 exact fun i : Fin 4 => Hᶜ.filter fun u => ∀ j, near67 i j → G.Adj u (a j)

theorem link71 (i) : P.c i ∈ links71 G H P.a i :=
 mem_filter.mpr ⟨mem_compl.mpr (P.cl i),P.ed i⟩

theorem low71 (i : Fin 4) : links71 G H P.a i ⊆ Hᶜ := filter_subset _ _
end LKS.Spider
/- No optimality, banned set or live assumption on the starting rail.
   Every anchor has at least one payable arm after rematching links. -/
open SimpleGraph Finset Function LKS_H2 LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H A : Finset (Fin n)}
open scoped Classical

omit [DecidableRel G.Adj] in
theorem into73 {a : Fin 5 → Fin n} {l : Fin 4} {y : Fin n}
    (hy : y ∈ Hᶜ ∧ ∀ j, near67 l j → G.Adj y (a j)) : y ∈ links71 G H a l := mem_filter.mpr hy

theorem one73 (mi : IsMinimal T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Rail69 G H A) (ha : A ⊆ H) (i : Fin 5) :
    Joint70 G H P.q (fun _ : Unit => P.a i) (links71 G H P.a) := by
  classical
  let L := links71 G H P.a
  let x := P.a i
  have qh := P.sub.trans ha
  have xm : x ∈ P.q := P.mem i
  have hal : Entrance.Hall L :=
    (all_card_le_biUnion_card_iff_existsInjective' L).mpr ⟨P.c,P.ci,link71 P⟩
  have lo (l) : L l ⊆ Hᶜ := low71 P l
  have mk (u v) (off : Offer57 G H P.q x u v) (av : Entrance.Avoid L u) :
      Joint70 G H P.q (fun _ : Unit => P.a i) L := by
    obtain ⟨b,bi,bl⟩ := av
    obtain ⟨g,uo,vh,vo,s⟩ := off
    refine ⟨b,bi,fun l => (bl l).1,fun _ => u,fun _ => v,
      fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨g,?_,vh,?_,s⟩⟩
    · intro m
      obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left uo)
      exact (bl l).2 e
    · intro m
      obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left vo)
      exact mem_compl.mp (lo l (bl l).1) vh
  by_contra bad
  have closed : zone62 G H x ⊆ P.q := by
    intro v t
    obtain ⟨adj,h⟩ := zone69.mp t
    by_contra o
    apply bad
    exact mk v v ⟨adj,o,h,o,Or.inl rfl⟩ ⟨P.c,P.ci,fun l =>
      ⟨link71 P l,fun e => P.cl l (e.symm ▸ h)⟩⟩
  obtain ⟨M,t,top⟩ := Entrance.largest hal
  let F := zone62 G Hᶜ x \ M.biUnion L
  have lock : F ⊆ trap70 G H P.q := by
    intro y m
    obtain ⟨z,o⟩ := mem_sdiff.mp m
    obtain ⟨xy,l⟩ := zone69.mp z
    refine mem_filter.mpr ⟨l,fun v a => ?_⟩
    obtain ⟨yv,h⟩ := zone69.mp a
    by_contra w
    have av := (Entrance.avoidIff hal y).mpr (fun U t' g =>
      o (biUnion_subset_biUnion_of_subset_left _ (top U t') g))
    exact bad (mk y v ⟨xy,fun m' => mem_compl.mp l (qh m'),h,w,Or.inr ⟨mem_compl.mp l,yv⟩⟩ av)
  have sz := P.sz.1
  have highx := (mem_filter.mp (eq ▸ qh xm : x ∈ high G k)).2
  have split := Nine.splitDegree G H x
  have q := grp69 _ xm closed
  have d : degIn G Hᶜ x = (zone62 G Hᶜ x).card := rfl
  have r := card_sdiff_add_card_inter (zone62 G Hᶜ x) (M.biUnion L)
  have b := card_le_card (show zone62 G Hᶜ x ∩ M.biUnion L ⊆ M.biUnion L from inter_subset_right)
  have shut : x ∈ shut70 G H P.q := mem_filter.mpr ⟨xm,closed⟩
  have z := minHigh70 mi eq
  have pay := joint70 mi eq qh (by omega) ⟨x,shut⟩
  have pos := card_pos.mpr (show (shut70 G H P.q).Nonempty from ⟨x,shut⟩)
  have bound := card_le_card lock
  have mc : M.card ≤ 4 := by simpa using card_le_univ M
  unfold Entrance.Tight at t
  change F.card + _ = _ at r
  have fc : 8 ≤ F.card := by omega
  have full : M = univ := eq_univ_of_card M (by simp;omega)
  have inc : ∀ j : Fin 5, ∃ l : Fin 4, near67 l j := by unfold near67; decide
  obtain ⟨l,li⟩ := inc i
  obtain ⟨j,lj⟩ : ∃ j, near67 l j ∧ j ≠ i := by
    revert li
    exact (by unfold near67; decide : ∀ u v, near67 u v → ∃ w, near67 u w ∧ w ≠ v) l i
  have low : F ⊆ (high G k)ᶜ := by rw [←eq]; exact lock.trans (filter_subset _ _)
  have small : highNeighbors G k F ⊆ P.q.erase (P.a j) := by
    intro v m
    obtain ⟨h,y,a,e⟩ := mem_filter.mp m
    have z' : v ∈ zone62 G H y := zone69.mpr ⟨e,eq.symm ▸ h⟩
    refine mem_erase.mpr ⟨?_,(mem_filter.mp (lock a)).2 z'⟩
    rintro rfl
    obtain ⟨yx,yl⟩ := zone69.mp (mem_sdiff.mp a).1
    apply (mem_sdiff.mp a).2
    refine mem_biUnion.mpr ⟨l,full.symm ▸ mem_univ _,into73 ⟨yl,?_⟩⟩
    intro w nw
    have ww : w = i ∨ w = j :=
      (by unfold near67; decide : ∀ u v s t, near67 u v → near67 u s → s ≠ v → near67 u t →
        t = v ∨ t = s) l i j w li lj.1 lj.2 nw
    rcases ww with rfl|rfl
    · exact yx.symm
    exact e
  have last := Closed.low_expansion_with_slack mi F (card_pos.mp (by omega)) low
  have w := card_le_card small
  rw [card_erase_of_mem (P.mem j)] at w
  omega
end LKS.Spider
