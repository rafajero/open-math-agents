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
# Reserving arms on four high vertices, LKS-72
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Local structural results in a hypothetical minimum counterexample.
The final theorem fourJoint72 gives a simultaneous matching for three
different owners when one complete link joins two owners.
The full Loebl–Komlós–Sós conjecture remains outside this result.
The deletion argument follows @PhantasticUniverse. Earlier work includes
the LKS_H2 degree notation of the project and the Hall lemmas of Mathlib.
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

/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   One obstruction for every candidate entrance after a base change.
   The added columns can depend on the row, but not on the candidate. -/
open Finset
namespace Entrance

variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

def Hall (L : I → Finset V) := ∀ U : Finset I, U.card ≤ (U.biUnion L).card

def Tight (L : I → Finset V) (U : Finset I) := (U.biUnion L).card = U.card

def Avoid (L : I → Finset V) (b : V) :=
  ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ f i ≠ b

end Entrance
namespace LKS.Spider
variable {n : ℕ}
def zone62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (i : Fin n) := G.neighborFinset i ∩ H
def Offer57 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x i w : Fin n) : Prop :=
  G.Adj x i ∧ i ∉ S ∧ w ∈ H ∧ w ∉ S ∧ (i=w ∨ (i ∉ H ∧ G.Adj i w))
end LKS.Spider
open SimpleGraph Finset LKS_H2 LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H A I X Y B C : Finset (Fin n)} {x y z u v w : Fin n}
section Transit
variable {α β γ : Type*}
def Transit69 (F : α → Finset β) (W : β → Finset γ) :=
 ∃ (f : α → β) (g : α → γ), Function.Injective f ∧ Function.Injective g ∧
  ∀ i, f i ∈ F i ∧ g i ∈ W (f i)

theorem transit69 [Fintype α] [Fintype β] (F : α → Finset β) (W : β → Finset γ) :
 Transit69 F W ↔ ∀ (D : Finset α) (C : Finset β) (Z : Finset γ),
    (∀ i ∈ D, ∀ j ∈ F i, ∀ v ∈ W j, j ∈ C ∨ v ∈ Z) → D.card ≤ C.card + Z.card := by
 classical
 constructor
 · rintro ⟨f,g,fi,gi,mem⟩ D C Z h
   have a : ((D.filter fun i => f i ∈ C).image f) ⊆ C := by
     intro j m;obtain ⟨i,b,rfl⟩ := mem_image.mp m;exact (mem_filter.mp b).2
   have b : ((D.filter fun i => f i ∉ C).image g) ⊆ Z := by
     intro v m
     obtain ⟨i,b,rfl⟩ := mem_image.mp m
     obtain ⟨d,s⟩ := mem_filter.mp b
     exact (h i d _ (mem i).1 _ (mem i).2).resolve_left s
   have r := Nat.add_le_add (card_le_card a) (card_le_card b)
   rwa [card_image_of_injective _ fi,card_image_of_injective _ gi,card_filter_add_card_filter_not] at r
 intro h
 let L : α ⊕ β → Finset (β ⊕ γ) := Sum.elim (fun i => (F i).disjSum ∅)
    (fun j => ({j} : Finset β).disjSum (W j))
 have hall (K : Finset (α ⊕ β)) : K.card ≤ (K.biUnion L).card := by
   let R := K.biUnion L
   have bs : K.toRight ⊆ R.toLeft := by
     intro j m
     exact mem_toLeft.mpr (mem_biUnion.mpr ⟨.inr j,mem_toRight.mp m,
       inl_mem_disjSum.mpr (mem_singleton_self _)⟩)
   have z := h K.toLeft (R.toLeft \ K.toRight) R.toRight (by
     intro i im j jm v vm
     by_cases b : j ∈ K.toRight
     · exact .inr (mem_toRight.mpr (mem_biUnion.mpr ⟨.inr j,mem_toRight.mp b,
         inr_mem_disjSum.mpr vm⟩))
     exact .inl (mem_sdiff.mpr ⟨mem_toLeft.mpr (mem_biUnion.mpr
       ⟨.inl i,mem_toLeft.mp im,inl_mem_disjSum.mpr jm⟩),b⟩))
   have e := card_sdiff_add_card_eq_card bs
   rw [←card_toLeft_add_card_toRight,←card_toLeft_add_card_toRight (u:=K.biUnion L)]
   change _ ≤ R.toLeft.card + R.toRight.card
   omega
 obtain ⟨k,ki,km⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
 have pick (i) : ∃ j ∈ F i, k (.inl i)=.inl j := by
   have b := km (.inl i)
   change k (.inl i) ∈ (F i).disjSum (∅ : Finset γ) at b
   rcases mem_disjSum.mp b with ⟨j,m,e⟩|⟨v,m,_⟩
   · exact ⟨j,m,e.symm⟩
   exact (notMem_empty _ m).elim
 choose f fm fe using pick
 have send (i) : ∃ v ∈ W (f i), k (.inr (f i))=.inr v := by
   have b := km (.inr (f i))
   change k (.inr (f i)) ∈ ({f i} : Finset β).disjSum (W (f i)) at b
   rcases mem_disjSum.mp b with ⟨j,m,e⟩|⟨v,m,e⟩
   · rw [mem_singleton.mp m] at e
     exact nomatch ki ((fe i).trans e)
   exact ⟨v,m,e.symm⟩
 choose g gm ge using send
 have fi : Function.Injective f := fun i j e =>
    Sum.inl.inj (ki ((fe i).trans ((congrArg Sum.inl e).trans (fe j).symm)))
 exact ⟨f,g,fi,fun i j e => fi (Sum.inr.inj (ki ((ge i).trans
    ((congrArg Sum.inr e).trans (ge j).symm)))),fun i => ⟨fm i,gm i⟩⟩
end Transit

def Pack69 {α : Type*} (G : SimpleGraph (Fin n)) (H B : Finset (Fin n)) (r : α → Fin n) :=
 ∃ f g, Function.Injective f ∧ Function.Injective g ∧ ∀ i, Offer57 G H B (r i) (f i) (g i)

omit [DecidableRel G.Adj] in
theorem pack69 {α : Type*} [Fintype α] (r : α → Fin n) :
 Pack69 G H B r ↔ ∀ (D : Finset α) (C Z : Finset (Fin n)),
    (∀ i ∈ D, ∀ j v, Offer57 G H B (r i) j v → j ∈ C ∨ v ∈ Z) →
     D.card ≤ C.card + Z.card := by
 classical
 let F := fun i => univ.filter fun j => G.Adj (r i) j ∧ j ∉ B
 let W := fun j => univ.filter fun v => v ∈ H ∧ v ∉ B ∧ (j=v ∨ (j ∉ H ∧ G.Adj j v))
 have e (i j v) : j ∈ F i ∧ v ∈ W j ↔ Offer57 G H B (r i) j v := by
   simp [F,W,Offer57,and_assoc]
 rw [show Pack69 G H B r ↔ Transit69 F W by simp only [Transit69,Pack69,e],transit69]
 constructor
 · intro h D C Z k
   exact h D C Z (fun i m j a v b => k i m j v ((e i j v).mp ⟨a,b⟩))
 intro h D C Z k
 apply h D C Z
 intro i m j v p
 obtain ⟨a,b⟩ := (e i j v).mpr p
 exact k i m j a v b
end LKS.Spider
open SimpleGraph Finset LKS_H2 LKS.Minimal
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
open SimpleGraph Finset LKS_H2 LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H A I X Y B C : Finset (Fin n)} {x y z u v w : Fin n}
open scoped Classical
variable {α : Type*} [Fintype α] {U : Finset (Fin (k+1))} {p : Fin (k+1) → Fin (k+1)}
def Shortage69 (G : SimpleGraph (Fin n)) (H B : Finset (Fin n)) (r : α → Fin n)
 (D : Finset α) (C Z : Finset (Fin n)) :=
 C ⊆ Hᶜ ∧ Z ⊆ H ∧ C.card + Z.card < D.card ∧
 (∀ i ∈ D, ∀ j v, Offer57 G H B (r i) j v → j ∈ C ∨ v ∈ Z)

omit [DecidableRel G.Adj] in
theorem shortage69 (r : α → Fin n) :
 ¬Pack69 G H B r ↔ ∃ D C Z, Shortage69 G H B r D C Z := by
 rw [pack69]
 constructor
 · intro h
   push Not at h
   obtain ⟨D,C,Z,f,t⟩ := h
   refine ⟨D,C \ H,(C ∩ H) ∪ (Z ∩ H),fun _ a => mem_compl.mpr (mem_sdiff.mp a).2,
    union_subset inter_subset_right inter_subset_right,?_,?_⟩
   · have := card_union_le (C ∩ H) (Z ∩ H)
     have a := card_le_card (show Z ∩ H ⊆ Z from inter_subset_left)
     have b := card_sdiff_add_card_inter C H
     omega
   intro i m j v o
   rcases f i m j v o with a|b
   · rcases o.2.2.2.2 with e|⟨l,_⟩
     · subst j;exact .inr (mem_union_left _ (mem_inter.mpr ⟨a,o.2.2.1⟩))
     exact .inl (mem_sdiff.mpr ⟨a,l⟩)
   exact .inr (mem_union_right _ (mem_inter.mpr ⟨b,o.2.2.1⟩))
 rintro ⟨D,C,Z,_,_,lt,h⟩ g
 exact lt.not_ge (g D C Z h)

omit [Fintype α] in
theorem shortageRow69 {r : α → Fin n} {D : Finset α} {Z : Finset (Fin n)}
 (h : Shortage69 G H B r D C Z) {i : α} (m : i ∈ D) :
 zone62 G H (r i) ⊆ (B ∩ H) ∪ Z ∧
 ∀ y ∈ zone62 G Hᶜ (r i) \ (B ∪ C), zone62 G H y ⊆ (B ∩ H) ∪ Z := by
 obtain ⟨cl,_,_,q⟩ := h
 constructor
 · intro y a
   obtain ⟨g,yh⟩ := zone69.mp a
   by_cases t : y ∈ B
   · exact mem_union_left _ (mem_inter.mpr ⟨t,yh⟩)
   exact mem_union_right _ ((q i m y y ⟨g,t,yh,t,.inl rfl⟩).resolve_left
     (fun l => mem_compl.mp (cl l) yh))
 intro y a z b
 obtain ⟨g,l⟩ := zone69.mp (mem_sdiff.mp a).1
 obtain ⟨e,zh⟩ := zone69.mp b
 by_cases t : z ∈ B
 · exact mem_union_left _ (mem_inter.mpr ⟨t,zh⟩)
 have nt := (mem_sdiff.mp a).2
 exact mem_union_right _ ((q i m y z ⟨g,fun j => nt (mem_union_left _ j),zh,t,
   .inr ⟨mem_compl.mp l,e⟩⟩).resolve_left (fun c => nt (mem_union_right _ c)))
end LKS.Spider
namespace LKS.Spider
variable {n : ℕ}
variable {α ι : Type} [Fintype ι]
def Joint70 (G : SimpleGraph (Fin n)) (H Q : Finset (Fin n))
 (r : α → Fin n) (L : ι → Finset (Fin n)) :=
 ∃ b, Function.Injective b ∧ (∀ i, b i ∈ L i) ∧ Pack69 G H (Q ∪ univ.image b) r
end LKS.Spider

/- Reserve before completing the core. Uses joint70 for arbitrary
   occupied sets, not only images of the nine-vertex spine. -/
open SimpleGraph Finset LKS_H2 LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H B C Z : Finset (Fin n)}
variable {α : Type} [Fintype α] {D : Finset α} {r : α → Fin n}
omit [Fintype α] in
theorem debit72 (mi : IsMinimal T G) (eq : H = high G k)
    (s : Shortage69 G H B r D C Z) (own : ∀ i, r i ∈ B ∩ H)
    (room : (B ∩ H).card + Z.card < H.card) :
    k + (2*H.card-n) + (D.image r).card + 2 ≤
    3*(B ∩ H).card + (B ∩ Hᶜ).card + C.card + 3*Z.card := by
  let S := (B ∩ H) ∪ Z
  have sh : S ⊆ H := union_subset inter_subset_right s.2.1
  have sc : S.card ≤ (B ∩ H).card + Z.card := card_union_le _ _
  have all : D.image r ⊆ shut70 G H S := by
    intro x m
    obtain ⟨i,t,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_union_left _ (own i),(shortageRow69 s t).1⟩
  obtain ⟨i,t⟩ := card_pos.mp (show 0 < D.card by have := s.2.2.1;omega)
  have dj := all (mem_image_of_mem _ t)
  have pay := joint70 mi eq sh (sc.trans_lt room) ⟨_,dj⟩
  have d := card_le_card all
  have q := grp69 _ (mem_filter.mp dj).1 (mem_filter.mp dj).2
  have u : zone62 G Hᶜ (r i) ⊆ trap70 G H S ∪ ((B ∩ Hᶜ) ∪ C) := by
    intro y a
    by_cases b : y ∈ B ∪ C
    · exact mem_union_right _ (mem_union.mpr ((mem_union.mp b).imp_left
        (fun h => mem_inter.mpr ⟨h,(zone69.mp a).2⟩)))
    exact mem_union_left _ (mem_filter.mpr ⟨(zone69.mp a).2,
      (shortageRow69 s t).2 _ (mem_sdiff.mpr ⟨a,b⟩)⟩)
  have l : degIn G Hᶜ (r i) ≤ (trap70 G H S).card + ((B ∩ Hᶜ).card + C.card) :=
    (card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have a := Nine.splitDegree G H (r i)
  have b := (mem_filter.mp (eq ▸ (mem_inter.mp (own i)).2 : r i ∈ high G k)).2
  omega

theorem reserve72 (mi : IsMinimal T G) (eq : H = high G k)
    (own : ∀ i, r i ∈ B ∩ H)
    (room : (B ∩ H).card + Fintype.card α ≤ H.card)
    (budget : 3*((B ∩ H).card + Fintype.card α) + (B ∩ Hᶜ).card <
        k + (2*H.card-n) + 6) : Pack69 G H B r := by
  by_contra bad
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp bad
  have t := s.2.2.1
  have d := card_le_univ D
  have p := card_pos.mpr ((card_pos.mp (show 0 < D.card by omega)).image r)
  have := debit72 mi eq s own (by omega)
  omega

theorem threeBefore72 (mi : IsMinimal T G) (eq : H = high G k) (hk : 16 ≤ k)
    (own : ∀ i, r i ∈ B ∩ H) (three : Fintype.card α ≤ 3)
    (bh : (B ∩ H).card ≤ 3) (bl : (B ∩ Hᶜ).card ≤ 3) :
    Pack69 G H B r := by
  have := minHigh70 mi eq
  exact reserve72 mi eq own (by omega) (by omega)

theorem twoBefore72 (mi : IsMinimal T G) (eq : H = high G k) (hk : 16 ≤ k)
    (own : ∀ i, r i ∈ B ∩ H) (two : Fintype.card α ≤ 2)
    (bh : (B ∩ H).card ≤ 4) (bl : (B ∩ Hᶜ).card ≤ 3) :
    Pack69 G H B r := by
  have := minHigh70 mi eq
  exact reserve72 mi eq own (by omega) (by omega)

theorem residual72 (mi : IsMinimal T G) (eq : H = high G k) (hk : 16 ≤ k)
    (own : ∀ i, r i ∈ B ∩ H) (three : Fintype.card α ≤ 3)
    (bh : (B ∩ H).card ≤ 4) (bl : (B ∩ Hᶜ).card ≤ 3)
    (s : Shortage69 G H B r D C Z) :
    D = univ ∧ D.card = 3 ∧
    ((C.card = 1 ∧ Z.card = 1 ∧ (D.image r).card = 1 ∧ 2*H.card = n) ∨
     (C.card = 0 ∧ Z.card = 2 ∧ (D.image r).card + (2*H.card-n) ≤ 3)) := by
  have := minHigh70 mi eq
  have t := s.2.2.1
  have d := card_le_univ D
  have p := card_pos.mpr ((card_pos.mp (show 0 < D.card by omega)).image r)
  have u := debit72 mi eq s own (by omega)
  have med := mi.1.2.1
  rw [←eq] at med
  refine ⟨eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];omega),by omega,?_⟩
  omega
end LKS.Spider
open SimpleGraph Finset Function LKS_H2 LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H B Q : Finset (Fin n)}
variable {r : Fin 3 → Fin n}
theorem rigidFour72 (mi : IsMinimal T G) (eq : H = high G k) (hk : 16 ≤ k)
    (own : ∀ i, r i ∈ B ∩ H) (ri : Injective r)
    (bh : (B ∩ H).card ≤ 4) (bl : (B ∩ Hᶜ).card ≤ 3)
    (bad : ¬ Pack69 G H B r) :
    let F := trap70 G H (insert (r 0) (zone62 G H (r 0)))
    F.card = 8 ∧ ∀ i, F = zone62 G Hᶜ (r i) \ B := by
  classical
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp bad
  obtain ⟨e,dc,u⟩ := residual72 mi eq hk own (by simp) bh bl s
  subst D
  rw [card_image_of_injective _ ri] at u
  obtain ⟨cz,zz,_⟩ := u.resolve_left (by omega)
  have ce := card_eq_zero.mp cz
  subst C
  let S := (B ∩ H) ∪ Z
  have sc : S.card ≤ 6 := by
    have a : S.card ≤ (B ∩ H).card + Z.card := card_union_le _ _
    omega
  have lock (i) := shortageRow69 s (mem_univ i)
  have sh : S ⊆ H := union_subset inter_subset_right s.2.1
  have all : univ.image r ⊆ shut70 G H S := by
    intro x t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact mem_filter.mpr ⟨mem_union_left _ (own i),(lock i).1⟩
  have z := card_le_card all
  rw [card_image_of_injective _ ri] at z
  have pay := joint70 mi eq sh (by have := minHigh70 mi eq;omega)
    ⟨_,all (mem_image_of_mem _ (mem_univ 0))⟩
  have fc : (trap70 G H S).card ≤ 8 := by omega
  have step (i : Fin 3) : S = insert (r i) (zone62 G H (r i)) ∧
      (trap70 G H S).card = 8 ∧ trap70 G H S = zone62 G Hᶜ (r i) \ B := by
    have sub : zone62 G Hᶜ (r i) \ B ⊆ trap70 G H S := by
      intro y a
      exact mem_filter.mpr ⟨(zone69.mp (mem_sdiff.mp a).1).2,
        (lock i).2 y (by simpa using a)⟩
    have rm : r i ∈ S := mem_union_left _ (own i)
    have q := grp69 _ rm (lock i).1
    have b := (mem_filter.mp (eq ▸ (mem_inter.mp (own i)).2 : r i ∈ high G k)).2
    have a := Nine.splitDegree G H (r i)
    have l := card_sdiff_add_card_inter (zone62 G Hᶜ (r i)) B
    have w := card_le_card (show zone62 G Hᶜ (r i) ∩ B ⊆ B ∩ Hᶜ from
      fun _ t => mem_inter.mpr ⟨(mem_inter.mp t).2,(zone69.mp (mem_inter.mp t).1).2⟩)
    have c := card_le_card sub
    have v : degIn G Hᶜ (r i) = (zone62 G Hᶜ (r i)).card := rfl
    refine ⟨(eq_of_subset_of_card_le (insert_subset rm (lock i).1) ?_).symm,
      by omega,(eq_of_subset_of_card_le sub (by omega)).symm⟩
    rw [card_insert_of_notMem (show r i ∉ zone62 G H (r i) from
      fun m => (zone69.mp m).1.ne rfl)]
    have : degIn G H (r i) = (zone62 G H (r i)).card := rfl
    omega
  dsimp only
  rw [←(step 0).1]
  exact ⟨(step 0).2.1,fun i => (step i).2.2⟩

theorem fourJoint72 (mi : IsMinimal T G) (eq : H = high G k) (hk : 16 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card ≤ 4) (own : ∀ i, r i ∈ Q) (ri : Injective r)
    (L : Fin 3 → Finset (Fin n)) (low : ∀ i, L i ⊆ Hᶜ) (hal : Entrance.Hall L)
    (j u v : Fin 3) (full : ∀ y ∈ Hᶜ, G.Adj (r u) y → G.Adj (r v) y → y ∈ L j) :
    Joint70 G H Q r L := by
  classical
  by_contra bad
  let F := trap70 G H (insert (r 0) (zone62 G H (r 0)))
  have rigid (b : Fin 3 → Fin n) (bi : Injective b) (bl : ∀ i, b i ∈ L i) :
      F.card = 8 ∧ ∀ i, F = zone62 G Hᶜ (r i) \ (Q ∪ univ.image b) := by
    have lo : univ.image b ⊆ Hᶜ := by
      intro y a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact low _ (bl i)
    apply rigidFour72 mi eq hk (fun i => mem_inter.mpr ⟨mem_union_left _ (own i),qh (own i)⟩) ri
    · apply le_trans _ qc
      apply card_le_card
      intro y a
      obtain ⟨t,g⟩ := mem_inter.mp a
      exact (mem_union.mp t).resolve_right fun c => mem_compl.mp (lo c) g
    · have c : (univ.image b).card = 3 := by simp [card_image_of_injective _ bi]
      apply le_trans _ c.le
      apply card_le_card
      intro y a
      obtain ⟨t,g⟩ := mem_inter.mp a
      exact (mem_union.mp t).resolve_left fun q => mem_compl.mp g (qh q)
    exact fun h => bad ⟨b,bi,bl,h⟩
  obtain ⟨b,bi,bl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hal
  obtain ⟨sz,p⟩ := rigid b bi bl
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < F.card by omega)
  have g i := mem_sdiff.mp ((p i) ▸ m : y ∈ zone62 G Hᶜ (r i) \ (Q ∪ univ.image b))
  have z : y ∈ L j := full y (zone69.mp (g u).1).2 (zone69.mp (g u).1).1 (zone69.mp (g v).1).1
  have fresh (i) : y ≠ b i := fun e => (g u).2 (mem_union_right _
    (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  let f := Function.update b j y
  have fi : Injective f := by
    intro i l e
    by_cases a : i = j <;> by_cases d : l = j
    · exact a.trans d.symm
    · simp [f,a,d] at e
      exact (fresh _ e).elim
    · simp [f,a,d] at e
      exact (fresh _ e.symm).elim
    · exact bi (by simpa [f,a,d] using e)
  have fl (i) : f i ∈ L i := by
    by_cases a : i = j
    · simpa [f,a] using z
    simpa [f,a] using bl i
  have new := (rigid f fi fl).2 u
  rw [new] at m
  exact (mem_sdiff.mp m).2 (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,by simp [f]⟩))
end LKS.Spider
