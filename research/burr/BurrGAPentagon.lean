import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/- Embedding oriented trees through a tournament and a directed pentagon.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Lean 4.33.1.
This partial result uses the tournament statement explicitly as
[Fact TournamentInput] where needed (Sumner, Burr R3.H1, #299317).
No chromatic-number or pruning hypothesis is needed in Zeta.bothNine.

Let T have k vertices and fix a direction by orienting a chosen leaf
edge toward its leaf (reverse both digraphs if necessary). Let U be
a tournament on at least 2k-5 vertices, joined to a directed pentagon.
Write d for the sum over U of the smaller of the two contact counts
with the pentagon and z for the number with no out-neighbor on it.
If d+z <= 9, T embeds. The theorem allows extra vertices and chords.

Predicates from the Burr statement by @LAPRAI. The proof uses our
prunedTree from R3 (#287158) and our earlier Hall and forest lemmas.
The one-leaf pruning approach in Fan, Lu and Chen (arXiv:2609.18175)
is discussed in R3. The tournament result is an input, not re-proved
here. See #286846 and #299317 for the contributions to that result. -/
namespace BurrGA
open Finset SimpleGraph
open scoped Classical
def IsOrientedTree {W : Type} (T : Digraph W) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (SimpleGraph.fromRel T.Adj).IsTree

/-- `D` contains `T` as a subdigraph. -/
def ContainsSubdigraph {V W : Type} (D : Digraph V) (T : Digraph W) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ a b, T.Adj a b → D.Adj (f a) (f b)

def TournamentInput : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (R : Fin (2*k-2) → Fin (2*k-2) → Prop),
    (∀ i, ¬R i i) → (∀ i j, i ≠ j → R i j ∨ R j i) →
    (∀ i j, R i j → ¬R j i) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      ∃ f, Function.Injective f ∧ ∀ a b, T.Adj a b → R (f a) (f b)

variable {V I : Type} {k : ℕ} {T : Digraph (Fin k)} {D : Digraph V}
def Tour (R : V → V → Prop) (H : Finset V) : Prop :=
  (∀ u ∈ H, ∀ v ∈ H, R u v → ¬R v u) ∧
  (∀ u ∈ H, ∀ v ∈ H, u ≠ v → R u v ∨ R v u)

theorem place [keyTour : Fact TournamentInput] {H : Finset V} {R : V → V → Prop} (hk : 2 ≤ k)
    (ht : IsOrientedTree T) (sz : H.card = 2*k-2) (tr : Tour R H) :
    ∃ f : Fin k → V, Function.Injective f ∧ (∀ i, f i ∈ H) ∧
      ∀ i j, T.Adj i j → R (f i) (f j) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥H = 2*k-2 by simpa)).symm
  let v : Fin (2*k-2) → V := fun i => e i
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have hv (i) : v i ∈ H := (e i).property
  obtain ⟨g,gi,ge⟩ := keyTour.out k hk (fun i j => R (v i) (v j))
    (fun i e => tr.1 _ (hv i) _ (hv i) e e)
    (fun i j ne => tr.2 _ (hv i) _ (hv j) (inj.ne ne))
    (fun i j => tr.1 _ (hv i) _ (hv j)) T ht
  exact ⟨v ∘ g,inj.comp gi,fun _ => hv _,ge⟩

theorem prunedTree {W : Type} (G : SimpleGraph W) (ht : G.IsTree) (L : Set W)
    (leaf : ∀ z ∈ L, ∃ p ∉ L, ∀ u, G.Adj z u ↔ u = p) :
    (G.induce Lᶜ).IsTree := by
  classical
  have ret (z : W) : ∃ w : ↥(Lᶜ : Set W), (z ∉ L → w.val = z) ∧
      (z ∈ L → ∀ u, G.Adj z u → u = w.val) := by
    by_cases h : z ∈ L
    · obtain ⟨p,hp,e⟩ := leaf z h
      exact ⟨⟨p,hp⟩,fun hn => (hn h).elim,fun _ u hzu => (e u).mp hzu⟩
    exact ⟨⟨z,h⟩,fun _ => rfl,fun hz => (h hz).elim⟩
  choose r hr hr' using ret
  let J := G.induce Lᶜ
  have edge (u v : W) (e : G.Adj u v) : J.Reachable (r u) (r v) := by
    by_cases hu : u ∈ L
    · have hv := hr' u hu v e
      have h : v ∉ L := hv.symm ▸ (r u).property
      rw [show r v = r u from Subtype.ext ((hr v h).trans hv)]
    by_cases hv : v ∈ L
    · rw [show r u = r v from Subtype.ext ((hr u hu).trans (hr' v hv u e.symm))]
    apply Adj.reachable
    change G.Adj (r u).val (r v).val
    rwa [hr u hu,hr v hv]
  have chain {u v : W} (p : G.Walk u v) : J.Reachable (r u) (r v) := by
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (edge _ _ h).trans ih
  obtain ⟨z⟩ := ht.connected.nonempty
  let : Nonempty ↥(Lᶜ : Set W) := ⟨r z⟩
  refine ⟨⟨?_⟩,ht.isAcyclic.induce _⟩
  intro u v
  obtain ⟨w⟩ := ht.connected.preconnected u.val v.val
  have h := chain w
  rwa [show r u.val = u from Subtype.ext (hr _ u.property),
    show r v.val = v from Subtype.ext (hr _ v.property)] at h


end BurrGA
namespace BurrP1
open BurrGA
open SimpleGraph Finset
open scoped Classical

variable {k : ℕ} {V : Type} [Fintype V]
  (D : Digraph V) (T : Digraph (Fin k)) (L : Set (Fin k)) (f : Fin k → V)

/-- Images unused by the core and compatible with every incident arc.
Only vertices outside L have their images prescribed. -/
noncomputable def free (z : ↥L) : Finset V :=
  univ.filter fun y => y ∉ f '' Lᶜ ∧
    ∀ u ∉ L, (T.Adj z.val u → D.Adj y (f u)) ∧ (T.Adj u z.val → D.Adj (f u) y)

/-- This equivalence even permits independent sets in place of leaves. -/
theorem extend_iff_hall (indep : ∀ i ∈ L, ∀ j ∈ L, ¬ T.Adj i j)
    (fi : Set.InjOn f Lᶜ)
    (fe : ∀ i ∉ L, ∀ j ∉ L, T.Adj i j → D.Adj (f i) (f j)) :
    (∃ g : Fin k → V, Function.Injective g ∧
      (∀ a b, T.Adj a b → D.Adj (g a) (g b)) ∧ (∀ i ∉ L, g i = f i)) ↔
    ∀ s : Finset ↥L, s.card ≤ (s.biUnion (free D T L f)).card := by
  classical
  rw [all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨g,gi,ge,eq⟩
    refine ⟨fun z => g z.val,gi.comp Subtype.val_injective,fun z => ?_⟩
    refine mem_filter.mpr ⟨mem_univ _,?_,fun u hu => ?_⟩
    · rintro ⟨i,hi,h⟩
      exact hi (gi ((eq i hi).trans h) ▸ z.property)
    · rw [← eq u hu]
      exact ⟨ge _ _,ge _ _⟩
  · rintro ⟨a,ai,ha⟩
    let g (i : Fin k) := if h : i ∈ L then a ⟨i,h⟩ else f i
    have out (i) (h : i ∉ L) : g i = f i := dif_neg h
    have ins (i) (h : i ∈ L) : g i = a ⟨i,h⟩ := dif_pos h
    have diff (i j) (hi : i ∈ L) (hj : j ∉ L) : g i ≠ g j := by
      rw [ins i hi,out j hj]
      exact fun h => (mem_filter.mp (ha ⟨i,hi⟩)).2.1 ⟨j,hj,h.symm⟩
    refine ⟨g,?_,?_,out⟩
    · intro i j e
      by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
      · rw [ins i hi, ins j hj] at e
        exact congrArg Subtype.val (ai e)
      · exact (diff i j hi hj e).elim
      · exact (diff j i hj hi e.symm).elim
      · rw [out i hi,out j hj] at e
        exact fi hi hj e
    · intro i j e
      by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
      · exact (indep i hi j hj e).elim
      · rw [ins i hi,out j hj]
        exact ((mem_filter.mp (ha ⟨i,hi⟩)).2.2 j hj).1 e
      · rw [out i hi,ins j hj]
        exact ((mem_filter.mp (ha ⟨j,hj⟩)).2.2 i hi).2 e
      · rw [out i hi,out j hj]
        exact fe i hi j hj e

omit [Fintype V] in
/-- A smallest deficient family is tight by one. Deleting any one member
leaves exactly the same union, so no available image is private to a leaf. -/
theorem tight_defect {I : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (t : I → Finset V) (bad : ¬ ∀ s : Finset I, s.card ≤ (s.biUnion t).card) :
    ∃ s : Finset I, s.Nonempty ∧ (s.biUnion t).card + 1 = s.card ∧
      ∀ i ∈ s, (s.erase i).biUnion t = s.biUnion t := by
  classical
  push Not at bad
  let d := univ.filter fun s : Finset I => (s.biUnion t).card < s.card
  obtain ⟨s,hs,small⟩ := d.exists_min_image Finset.card (by
    obtain ⟨s,hs⟩ := bad
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
  have lt := (mem_filter.mp hs).2
  have ne := card_pos.mp (Nat.zero_lt_of_lt lt)
  have erase (i) (hi : i ∈ s) : (s.erase i).card ≤ ((s.erase i).biUnion t).card := by
    by_contra! no
    exact (not_le_of_gt (card_erase_lt_of_mem hi)) (small _ (mem_filter.mpr ⟨mem_univ _,no⟩))
  have sub (i) : (s.erase i).biUnion t ⊆ s.biUnion t := by
    intro v hv
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,hv⟩
  refine ⟨s,ne,?_,?_⟩
  · obtain ⟨i,hi⟩ := ne
    have h := (erase i hi).trans (card_le_card (sub i))
    rw [card_erase_of_mem hi] at h
    omega
  · intro i hi
    apply eq_of_subset_of_card_le (sub i)
    have h := erase i hi
    rw [card_erase_of_mem hi] at h
    omega

theorem defect_at_core (ht : IsOrientedTree T)
    (leaf : ∀ z ∈ L, ∃ p ∉ L, ∀ u, (fromRel T.Adj).Adj z u ↔ u = p)
    (fi : Set.InjOn f Lᶜ)
    (fe : ∀ i ∉ L, ∀ j ∉ L, T.Adj i j → D.Adj (f i) (f j))
    (bad : ¬ ContainsSubdigraph D T) :
    ∃ s : Finset ↥L, s.Nonempty ∧ (s.biUnion (free D T L f)).card + 1 = s.card ∧
      ∀ i ∈ s, (s.erase i).biUnion (free D T L f) = s.biUnion (free D T L f) := by
  classical
  apply tight_defect
  have indep (i) (hi : i ∈ L) (j) (hj : j ∈ L) (e : T.Adj i j) : False := by
    obtain ⟨p,hp,eq⟩ := leaf i hi
    have jpeq := (eq j).mp ((fromRel_adj _ _ _).mpr
      ⟨by rintro rfl; exact ht.1 _ _ e e,Or.inl e⟩)
    exact hp (jpeq ▸ hj)
  intro all
  obtain ⟨g,gi,ge,_⟩ := (extend_iff_hall D T L f indep fi fe).mpr all
  exact bad ⟨g,gi,ge⟩

end BurrP1
namespace BurrP1
open BurrGA

open SimpleGraph Finset
open scoped Classical

theorem complete_forest {m : ℕ} (pos : 0 < m) (U : Digraph (Fin m))
    (ori : ∀ i j, U.Adj i j → ¬ U.Adj j i) (ac : (fromRel U.Adj).IsAcyclic) :
    ∃ F : Digraph (Fin m), IsOrientedTree F ∧ ∀ i j, U.Adj i j → F.Adj i j := by
  have : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  obtain ⟨G,sub,_,tree⟩ := (connected_top (V := Fin m)).exists_isTree_le_of_le_of_isAcyclic
    (show fromRel U.Adj ≤ ⊤ from le_top) ac
  let F : Digraph (Fin m) := ⟨fun i j => G.Adj i j ∧
    (U.Adj i j ∨ (¬ U.Adj j i ∧ i < j))⟩
  have keep (i j) (e : U.Adj i j) : F.Adj i j :=
    ⟨sub ((fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact ori _ _ e e,Or.inl e⟩),Or.inl e⟩
  refine ⟨F,⟨?_,?_⟩,keep⟩
  · rintro i j ⟨_,e|e⟩ ⟨_,d|d⟩
    · exact ori _ _ e d
    · exact d.1 e
    · exact e.1 d
    · exact lt_asymm e.2 d.2
  · suffices fromRel F.Adj = G by rwa [this]
    ext i j
    rw [fromRel_adj]
    constructor
    · rintro ⟨_,e|e⟩
      · exact e.1
      · exact e.1.symm
    · intro h
      refine ⟨h.ne,?_⟩
      by_cases e : U.Adj i j
      · exact Or.inl (keep i j e)
      by_cases d : U.Adj j i
      · exact Or.inr (keep j i d)
      rcases lt_or_gt_of_ne h.ne with a|a
      · exact Or.inl ⟨h,Or.inr ⟨d,a⟩⟩
      · exact Or.inr ⟨h.symm,Or.inr ⟨e,a⟩⟩

variable {V : Type} (D : Digraph V)

def universalAt (A : Set V) (m : ℕ) : Prop :=
  ∀ U : Digraph (Fin m), IsOrientedTree U →
    ∃ g : Fin m → V, Function.Injective g ∧ (∀ i, g i ∈ A) ∧
      ∀ i j, U.Adj i j → D.Adj (g i) (g j)

theorem forest_part {k m : ℕ} (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (S : Set (Fin k)) (size : S.ncard = m) (pos : 0 < m)
    (A : Set V) (ua : universalAt D A m) :
    ∃ g : ↥S → V, Function.Injective g ∧ (∀ i, g i ∈ A) ∧
      ∀ i j : ↥S, T.Adj i.val j.val → D.Adj (g i) (g j) := by
  classical
  have sz : Fintype.card ↥S = m := by rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let e := (Fintype.equivFinOfCardEq sz).symm
  let U : Digraph (Fin m) := ⟨fun i j => T.Adj (e i).val (e j).val⟩
  have iso : (fromRel U.Adj) ≃g (fromRel T.Adj).induce S := by
    refine ⟨e,?_⟩
    intro i j
    rw [induce_adj,fromRel_adj,fromRel_adj]
    exact and_congr (not_congr (Subtype.ext_iff.symm.trans e.injective.eq_iff)) Iff.rfl
  obtain ⟨F,tr,keep⟩ := complete_forest pos U (fun i j => ht.1 _ _)
    (iso.isAcyclic_iff.mpr (ht.2.isAcyclic.induce _))
  obtain ⟨g,gi,ga,ge⟩ := ua F tr
  refine ⟨fun i => g (e.symm i),gi.comp e.symm.injective,fun _ => ga _,?_⟩
  intro i j arc
  apply ge
  apply keep
  change T.Adj (e (e.symm i)).val (e (e.symm j)).val
  simpa only [Equiv.apply_symm_apply] using arc

theorem universal_one (A : Set V) (ha : A.Nonempty) : universalAt D A 1 := by
  obtain ⟨x,hx⟩ := ha
  intro U ht
  refine ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _,fun _ => hx,?_⟩
  intro i j arc
  obtain rfl := Subsingleton.elim i j
  exact (ht.1 _ _ arc arc).elim

end BurrP1
namespace BurrGA.Alfa
open Finset SimpleGraph
open scoped Classical
variable {V I : Type} {k : ℕ} {T : Digraph (Fin k)} {D : Digraph V} {U : Finset V}

def cyc (x y : Fin 3) := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
def lin (x y : Fin 3) := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

theorem shifts {L : Type} (ht : IsOrientedTree T)
    (f : Fin k → L ⊕ Fin 3) (fi : Function.Injective f) :
    ∃ r : Fin 3, ∀ i j, T.Adj i j → ∀ x y, f i = .inr x → f j = .inr y → cyc x y →
      lin (x+r) (y+r) := by
  by_contra! h
  have hit (r x y : Fin 3) (cut : ∀ u v, cyc u v → ¬ lin (u+r) (v+r) → u = x ∧ v = y) :
      ∃ i j, f i = .inr x ∧ f j = .inr y ∧ (fromRel T.Adj).Adj i j := by
    obtain ⟨i,j,ij,u,v,iu,jv,c,n⟩ := h r
    obtain ⟨rfl,rfl⟩ := cut u v c n
    exact ⟨i,j,iu,jv,(fromRel_adj _ _ _).mpr
      ⟨by rintro rfl; exact ht.1 _ _ ij ij,Or.inl ij⟩⟩
  obtain ⟨a,b,ha,hb,ab⟩ := hit 2 0 1 (by unfold cyc lin; decide)
  obtain ⟨b',c,hb',hc,bc⟩ := hit 1 1 2 (by unfold cyc lin; decide)
  obtain ⟨c',a',hc',ha',ca⟩ := hit 0 2 0 (by unfold cyc lin; decide)
  obtain rfl := fi (hb'.trans hb.symm)
  obtain rfl := fi (hc'.trans hc.symm)
  obtain rfl := fi (ha'.trans ha.symm)
  exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _ (is3Clique_triple_iff.mpr ⟨ab,ca.symm,bc⟩)

def virtual (D : Digraph V) (U : Finset V) (B : V → Prop) :
    (↥U ⊕ Fin 3) → (↥U ⊕ Fin 3) → Prop
  | .inl u, .inl v => D.Adj u v
  | .inl u, .inr _ => B u
  | .inr _, .inl u => ¬ B u
  | .inr x, .inr y => cyc x y

theorem virtualTour (U : Finset V) (B : V → Prop)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v) :
    Tour (virtual D U B) univ := by
  constructor
  · rintro (u|x) _ (v|y) _ e
    · exact o _ _ e
    · exact fun p => p e
    · exact e
    · exact (show ∀ x y, cyc x y → ¬cyc y x by unfold cyc; decide) x y e
  rintro (u|x) _ (v|y) _ ne
  · exact ((fromRel_adj _ _ _).mp (cl u u.property v v.property
      (fun eq => ne (congrArg Sum.inl (Subtype.ext eq))))).2
  · exact em _
  · exact (em _).symm
  · exact (show ∀ x y, x ≠ y → cyc x y ∨ cyc y x by unfold cyc; decide) x y
      (fun eq => ne (congrArg Sum.inr eq))

abbrev Slots (U : Finset V) := ↥U ⊕ Fin 3

def Req {L : Type} (T : Digraph (Fin k)) (f : Fin k → L) (a b : L) :=
  ∃ i j, T.Adj i j ∧ f i = a ∧ f j = b

def Touch {L : Type} (T : Digraph (Fin k)) (f : Fin k → L) (a b : L) :=
  Req T f a b ∨ Req T f b a

def Inside (T : Digraph (Fin k)) (f : Fin k → Slots U) (i j : Fin 3) :=
  Req T f (.inr i) (.inr j)

structure Base (D : Digraph V) (T : Digraph (Fin k)) (U : Finset V)
    (B : V → Prop) (f : Fin k → Slots U) : Prop where
  inj : Function.Injective f
  valid : ∀ a b, Req T f a b → virtual D U B a b
  line : ∀ i j, Inside T f i j → lin i j

theorem getBase [keyTour : Fact TournamentInput] (hk : 2 ≤ k) (ht : IsOrientedTree T)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (sz : U.card + 3 = 2*k-2)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v)
    (B : V → Prop) :
    ∃ f, Base D T U B f := by
  obtain ⟨f,fi,_,fe⟩ := place hk ht (by simpa using sz :
    (univ : Finset (↥U ⊕ Fin 3)).card = 2*k-2) (virtualTour U B o cl)
  obtain ⟨r,shift⟩ := shifts ht f fi
  let g : Slots U → Slots U := Sum.map id (· + r)
  have gi : Function.Injective g := by
    rintro (a|a) (b|b) e <;> simp [g] at e ⊢
    · exact e
    · exact e
  have norm (i j) (e : T.Adj i j) :
      virtual D U B (g (f i)) (g (f j)) ∧
      ∀ x y, g (f i) = .inr x → g (f j) = .inr y → lin x y := by
    have a := fe i j e
    cases hi : f i <;> cases hj : f j <;> rw [hi,hj] at a
    · exact ⟨a, by simp [g]⟩
    · exact ⟨a, by simp [g]⟩
    · exact ⟨a, by simp [g]⟩
    have l := shift i j e _ _ hi hj a
    exact ⟨(show ∀ x y, lin x y → cyc x y by unfold cyc lin; decide) _ _ l,
      by simp [g]; exact l⟩
  refine ⟨g ∘ f,gi.comp fi,?_,?_⟩
  · rintro _ _ ⟨i,j,e,rfl,rfl⟩
    exact (norm i j e).1
  rintro x y ⟨i,j,e,a,b⟩
  exact (norm i j e).2 x y a b

def Matches (D : Digraph V) (B : V → Prop) (u v : V) :=
  (B u → D.Adj u v) ∧ (¬ B u → D.Adj v u)

def Fits (D : Digraph V) (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (B : V → Prop) (i : Fin 3) (v : V) :=
  ∀ u : ↥U, Touch T f (.inr i) (.inl u) → Matches D B u v

variable {f : Fin k → Slots U} {B : V → Prop}

theorem glue (h : Base D T U B f) (a : Fin 3 → V)
    (inj : Function.Injective a) (out : ∀ i, a i ∉ U)
    (fit : ∀ i, Fits D T f B i (a i))
    (arcs : ∀ i j, Inside T f i j → D.Adj (a i) (a j)) :
    ContainsSubdigraph D T := by
  let g : Slots U → V := Sum.elim Subtype.val a
  have gi : Function.Injective g := by
    rintro (u|x) (v|y) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · change u.val = a y at e; exact (out y (e ▸ u.property)).elim
    · change a x = v.val at e; exact (out x (e.symm ▸ v.property)).elim
    · exact congrArg Sum.inr (inj e)
  have ok (x y) (e : Req T f x y) : D.Adj (g x) (g y) := by
    have r := h.valid _ _ e
    cases x <;> cases y
    · exact r
    · exact (fit _ _ (Or.inr e)).1 r
    · exact (fit _ _ (Or.inl e)).2 r
    · exact arcs _ _ e
  exact ⟨g ∘ f,gi.comp h.inj,fun i j e => ok _ _ ⟨i,j,e,rfl,rfl⟩⟩

/-- Distinct unordered contacts supported in a nonempty palette of labels. -/
theorem forestBound {L : Type} (ht : IsOrientedTree T)
    (g : Fin k → L) (gi : Function.Injective g) (A : Finset L) (hn : A.Nonempty)
    (E : Finset I) (x y : I → L)
    (src : ∀ e ∈ E, x e ∈ A ∧ y e ∈ A ∧ Touch T g (x e) (y e))
    (uniq : ∀ e ∈ E, ∀ d ∈ E, (x e = x d ∧ y e = y d) ∨
      (x e = y d ∧ y e = x d) → e = d) :
    E.card + 1 ≤ A.card := by
  rcases E.eq_empty_or_nonempty with h|h
  · rw [h,card_empty]; exact card_pos.mpr hn
  let W := univ.filter (fun i => g i ∈ A)
  have r (e : ↥E) : ∃ i j : ↥W, (fromRel T.Adj).Adj i j ∧
      g i = x e ∧ g j = y e := by
    obtain ⟨hx,hy,p⟩ := src e e.property
    rcases p with ⟨i,j,t,hi,hj⟩|⟨j,i,t,hj,hi⟩
    · exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hx⟩⟩,
        ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hy⟩⟩,
        (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact ht.1 _ _ t t,Or.inl t⟩,hi,hj⟩
    exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hx⟩⟩,
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hy⟩⟩,
      (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact ht.1 _ _ t t,Or.inr t⟩,hi,hj⟩
  choose a b p using r
  have : Nonempty ↥W := ⟨a ⟨_,h.choose_spec⟩⟩
  let G := (fromRel T.Adj).induce (W : Set (Fin k))
  obtain ⟨F,sub,_,tree⟩ := (connected_top (V := ↥W)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) (ht.2.2.induce _)
  let lab (e : ↥E) : ↥F.edgeFinset := ⟨s(a e,b e), mem_edgeFinset.mpr (sub (p e).1)⟩
  have li : Function.Injective lab := by
    intro e d eq
    apply Subtype.ext
    apply uniq _ e.property _ d.property
    rw [← (p e).2.1,← (p e).2.2,← (p d).2.1,← (p d).2.2]
    rcases Sym2.eq_iff.mp (show s(a e,b e) = s(a d,b d) from congrArg Subtype.val eq) with
      ⟨aa,bb⟩|⟨aa,bb⟩
    · exact Or.inl (by rw [aa,bb]; exact ⟨rfl,rfl⟩)
    exact Or.inr (by rw [aa,bb]; exact ⟨rfl,rfl⟩)
  have bound := Fintype.card_le_of_injective lab li
  have ec := tree.card_edgeFinset
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  rw [Fintype.card_coe] at ec
  have ws : W.card ≤ A.card := card_le_card_of_injOn g
    (fun _ m => (mem_filter.mp m).2) gi.injOn
  omega

noncomputable def neighbors (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (Q : Finset ↥U) (i : Fin 3) :=
  Q.filter (fun u => Touch T f (.inr i) (.inl u))

noncomputable def inner (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (J : Finset (Fin 3)) :=
  (J ×ˢ J).filter (fun p => Inside T f p.1 p.2)

theorem layerBound (ht : IsOrientedTree T) (h : Base D T U B f)
    (Q : Finset ↥U) (J : Finset (Fin 3)) (hn : J.Nonempty) :
    (∑ i ∈ J, (neighbors T f Q i).card) + (inner T f J).card + 1 ≤
      Q.card + J.card := by
  let A := Q.disjSum J
  let E := (J.sigma (neighbors T f Q)).disjSum (inner T f J)
  let x : ((Σ _ : Fin 3, ↥U) ⊕ (Fin 3 × Fin 3)) → Slots U :=
    Sum.elim (fun z => .inr z.1) (fun z => .inr z.1)
  let y : ((Σ _ : Fin 3, ↥U) ⊕ (Fin 3 × Fin 3)) → Slots U :=
    Sum.elim (fun z => .inl z.2) (fun z => .inr z.2)
  have na : A.Nonempty := ⟨.inr hn.choose,by simpa [A] using hn.choose_spec⟩
  suffices E.card + 1 ≤ A.card by simpa [E,A,card_sigma] using this
  apply forestBound ht f h.inj A na E x y
  · rintro (⟨i,u⟩|⟨i,j⟩) e
    · simp [E,neighbors] at e
      exact ⟨by simpa [x,A] using e.1,by simpa [y,A] using e.2.1,e.2.2⟩
    simp [E,inner] at e
    exact ⟨by simpa [x,A] using e.1.1,by simpa [y,A] using e.1.2,Or.inl e.2⟩
  rintro (⟨i,u⟩|⟨i,j⟩) e (⟨a,v⟩|⟨a,b⟩) d eq <;> simp [x,y] at eq ⊢
  · obtain ⟨rfl,rfl⟩ := eq
    exact ⟨rfl,rfl⟩
  rcases eq with p|⟨rfl,rfl⟩
  · exact p
  simp [E,inner] at e d
  exact ((show ∀ i j, lin i j → ¬lin j i by unfold lin; decide)
    _ _ (h.line _ _ e.2) (h.line _ _ d.2)).elim

variable [Fintype I]

noncomputable def lost (D : Digraph V) (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (B : V → Prop) (P : I → Fin 3 → V) (i : Fin 3) :=
  univ.filter (fun s => ¬ Fits D T f B i (P s i))

noncomputable def misses (D : Digraph V) (B : V → Prop) (P : I → Fin 3 → V)
    (u : V) (i : Fin 3) :=
  univ.filter (fun s => ¬ Matches D B u (P s i))

theorem columnBound (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (P : I → Fin 3 → V) (i : Fin 3) (Q R : Finset ↥U)
    (err : ∀ u : ↥U, Touch T f (.inr i) (.inl u) →
      (misses D B P u i).card ≤ (if u ∈ Q then 1 else 0) + (if u ∈ R then 1 else 0)) :
    (lost D T f B P i).card ≤ (neighbors T f Q i).card + (neighbors T f R i).card := by
  let N := neighbors T f univ i
  have sub : lost D T f B P i ⊆ N.biUnion (fun u => misses D B P u i) := by
    intro s hs
    have bad := (mem_filter.mp hs).2
    unfold Fits at bad
    push Not at bad
    obtain ⟨u,e,z⟩ := bad
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  have same (A : Finset ↥U) : N.filter (· ∈ A) = neighbors T f A i := by
    ext; simp [N,neighbors,and_comm]
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [← same Q,← same R,card_filter,card_filter,← sum_add_distrib]
  exact sum_le_sum (fun u hu => err u (mem_filter.mp hu).2)

/-- Each contact can remove two rows. Count actual losses even when different
contacts remove the same row. Only contacts actually used need an allowance. -/
theorem twoLayers (ht : IsOrientedTree T) (h : Base D T U B f)
    (P : I → Fin 3 → V) (Q R : Finset ↥U)
    (err : ∀ i (u : ↥U), Touch T f (.inr i) (.inl u) →
      (misses D B P u i).card ≤ (if u ∈ Q then 1 else 0) + (if u ∈ R then 1 else 0))
    (J : Finset (Fin 3)) (hn : J.Nonempty) :
    (∑ i ∈ J, (lost D T f B P i).card) + 2 * (inner T f J).card + 2 ≤
      Q.card + R.card + 2 * J.card := by
  have c := sum_le_sum (s := J) (fun i _ => columnBound T f P i Q R (err i))
  rw [sum_add_distrib] at c
  have a := layerBound ht h Q J hn
  have b := layerBound ht h R J hn
  omega
end BurrGA.Alfa

namespace BurrGA.Alfa
open Finset SimpleGraph
open scoped Classical
variable {V I : Type} {k : ℕ} {T : Digraph (Fin k)} {D : Digraph V} {U : Finset V}
variable {f : Fin k → Slots U} {B : V → Prop}
variable [Fintype I]

omit [Fintype I] in
/-- If every available isolated vertex conflicts with every available directed
edge, then the total number of choices is at most three. -/
theorem compatibleEdge (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (a b : I → V) (ai : Function.Injective a) (bi : Function.Injective b)
    (ab : ∀ i, D.Adj (a i) (b i))
    (S : Finset I) (C : Finset V) (spos : S.Nonempty) (cpos : C.Nonempty)
    (big : 4 ≤ S.card + C.card) :
    ∃ s ∈ S, ∃ v ∈ C, v ≠ a s ∧ v ≠ b s := by
  by_contra! bad
  have conflict (s) (hs : s ∈ S) : C ⊆ {a s,b s} := by
    intro v hv
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (bad s hs v hv)
  have pair (s) : ({a s,b s} : Finset V).card = 2 :=
    card_pair (fun e => o _ _ (ab s) (e ▸ ab s))
  have cc := card_le_card (conflict _ spos.choose_spec)
  rw [pair] at cc
  have ss : S.card ≤ 2 := by
    obtain ⟨v,hv⟩ := cpos
    have one (g : I → V) (gi : Function.Injective g) :
        (S.filter (fun s => v = g s)).card ≤ 1 :=
      card_le_one.mpr (fun _ hu _ hw => gi
        ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hw).2))
    have sub : S ⊆ S.filter (fun s => v = a s) ∪ S.filter (fun s => v = b s) := by
      intro s hs
      have e := conflict _ hs hv
      simpa [hs] using e
    have c := (card_le_card sub).trans (card_union_le _ _)
    exact c.trans (Nat.add_le_add (one a ai) (one b bi))
  have eq (s) (hs : s ∈ S) : C = {a s,b s} :=
    eq_of_subset_of_card_le (conflict s hs) (by rw [pair]; omega)
  obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have x : a s ∈ C := by rw [eq s hs]; simp
  have y : b s ∈ C := by rw [eq s hs]; simp
  rw [eq t ht] at x y
  simp only [mem_insert,mem_singleton] at x y
  have e := x.resolve_left (fun h => ne (ai h))
  have d := y.resolve_right (fun h => ne (bi h))
  exact o _ _ (ab s) (by rw [e,d]; exact ab t)

/-- Exact numerical threshold used for stitching the three slots. -/
def Budget (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (F : Fin 3 → Finset I) :=
  ∀ J : Finset (Fin 3), J.Nonempty →
    (∑ i ∈ J, (F i).card) + 2 * (inner T f J).card + 3 ≤
      Fintype.card I + 2 * J.card

theorem freeSlots (P : I → Fin 3 → V)
    (col : ∀ j, Function.Injective (fun s => P s j))
    (many : 5 ≤ Fintype.card I)
    (F : Fin 3 → Finset I) (h : Budget T f F) :
    ∃ a : Fin 3 → V, Function.Injective a ∧ ∀ i, ∃ s ∉ F i, a i = P s i := by
  let C (i : Fin 3) := (univ \ F i).image (fun s => P s i)
  suffices ∀ J : Finset (Fin 3), J.card ≤ (J.biUnion C).card by
    obtain ⟨a,ai,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' C).mp this
    refine ⟨a,ai,fun i => ?_⟩
    obtain ⟨s,hs,eq⟩ := mem_image.mp (ha i)
    exact ⟨s,(mem_sdiff.mp hs).2,eq.symm⟩
  intro J
  rcases J.eq_empty_or_nonempty with e|n
  · simp [e]
  let u := (J.biUnion C).card
  have ineq (i) (hi : i ∈ J) : Fintype.card I ≤ (F i).card + u := by
    have c : (C i).card ≤ u := card_le_card (subset_biUnion_of_mem C hi)
    unfold C at c
    rw [card_image_of_injective _ (col i),card_sdiff_of_subset (subset_univ _),card_univ] at c
    omega
  have z := sum_le_sum ineq
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at z
  have cost := h J n
  have small : J.card ≤ 3 := by simpa using card_le_univ J
  have pos := card_pos.mpr n
  change J.card ≤ u
  have cases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
  rcases cases with c|c|c <;> rw [c] at z <;> omega

theorem oneArc (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (P : I → Fin 3 → V) (col : ∀ j, Function.Injective (fun s => P s j))
    (many : 5 ≤ Fintype.card I)
    (F : Fin 3 → Finset I) (h : Budget T f F)
    (a b c : Fin 3) (ne : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all3 : ∀ i, i = a ∨ i = b ∨ i = c)
    (req : Inside T f a b) (only : ∀ i j, Inside T f i j → i = a ∧ j = b)
    (arc : ∀ s, D.Adj (P s a) (P s b)) :
    ∃ z : Fin 3 → V, Function.Injective z ∧ (∀ i, ∃ s ∉ F i, z i = P s i) ∧
      ∀ i j, Inside T f i j → D.Adj (z i) (z j) := by
  let S := univ \ (F a ∪ F b)
  let C := (univ \ F c).image (fun s => P s c)
  have sc : S.card = Fintype.card I - (F a ∪ F b).card := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have cc : C.card = Fintype.card I - (F c).card := by
    unfold C
    rw [card_image_of_injective _ (col c),card_sdiff_of_subset (subset_univ _),card_univ]
  have ep (J : Finset (Fin 3)) (ha : a ∈ J) (hb : b ∈ J) : 1 ≤ (inner T f J).card :=
    card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,req⟩⟩
  have sp := h {a,b} (by simp)
  have cp := h {c} (by simp)
  have tp := h {a,b,c} (by simp)
  have pl := ep {a,b} (by simp) (by simp)
  have tl := ep {a,b,c} (by simp) (by simp)
  rw [sum_pair ne,card_pair ne] at sp
  rw [sum_singleton,card_singleton] at cp
  rw [sum_insert (by simp [ne,ac]),sum_pair bc,card_insert_of_notMem (by simp [ne,ac]),
    card_pair bc] at tp
  have unionb := card_union_le (F a) (F b)
  obtain ⟨s,hs,v,hv,va,vb⟩ := compatibleEdge o _ _ (col a) (col b) arc S C
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) (by omega)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  have ok := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hs).2)
  let z (i : Fin 3) := if i = c then P t c else P s i
  refine ⟨z,?_,?_,?_⟩
  · intro i j eq
    rcases all3 i with rfl|rfl|rfl <;> rcases all3 j with rfl|rfl|rfl <;>
      simp [z,ac,bc,va,vb,Ne.symm va,Ne.symm vb] at eq ⊢
    · exact (o _ _ (arc s) (eq ▸ arc s)).elim
    · exact (o _ _ (arc s) (eq ▸ arc s)).elim
  · intro i
    rcases all3 i with rfl|rfl|rfl
    · exact ⟨s,ok.1,if_neg ac⟩
    · exact ⟨s,ok.2,if_neg bc⟩
    exact ⟨t,(mem_sdiff.mp ht).2,if_pos rfl⟩
  intro i j e
  obtain ⟨rfl,rfl⟩ := only i j e
  simpa [z,ac,bc] using arc s

/-- Sufficient with actual lost sets, including overlapped defects. -/
theorem byLists (h : Base D T U B f) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (P : I → Fin 3 → V) (outside : ∀ s j, P s j ∉ U)
    (row : ∀ s, Function.Injective (P s)) (col : ∀ j, Function.Injective (fun s => P s j))
    (arcs : ∀ s, D.Adj (P s 0) (P s 1) ∧ D.Adj (P s 1) (P s 2))
    (many : 5 ≤ Fintype.card I) (cost : Budget T f (lost D T f B P)) :
    ContainsSubdigraph D T := by
  let F := lost D T f B P
  have useArc (s i j) (e : Inside T f i j) : D.Adj (P s i) (P s j) := by
    rcases h.line _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (arcs s).1
    exact (arcs s).2
  suffices ∃ z : Fin 3 → V, Function.Injective z ∧ (∀ i, ∃ s ∉ F i, z i = P s i) ∧
      ∀ i j, Inside T f i j → D.Adj (z i) (z j) by
    obtain ⟨z,zi,p,e⟩ := this
    refine glue h z zi ?_ ?_ e
    · intro i
      obtain ⟨s,_,eq⟩ := p i
      rw [eq]; exact outside s i
    intro i
    obtain ⟨s,hs,eq⟩ := p i
    rw [eq]
    exact of_not_not (fun n => hs (mem_filter.mpr ⟨mem_univ _,n⟩))
  by_cases a : Inside T f 0 1
  · by_cases b : Inside T f 1 2
    · have pair : ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) ⊆ inner T f univ := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl <;> simp [inner,a,b]
      have count := card_le_card pair
      rw [card_pair (by decide)] at count
      have tot := cost univ univ_nonempty
      rw [card_univ,Fintype.card_fin] at tot
      have sm : (univ.biUnion F).card < (univ : Finset I).card := by
        rw [card_univ]
        apply lt_of_le_of_lt card_biUnion_le
        unfold F
        omega
      obtain ⟨s,_,n⟩ := exists_mem_notMem_of_card_lt_card sm
      exact ⟨P s,row s,fun i => ⟨s,fun hi => n (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩),rfl⟩,
        useArc s⟩
    apply oneArc o P col many F cost 0 1 2 (by decide) (by decide) (by decide)
      (by decide) a _ (fun s => (arcs s).1)
    intro i j e
    rcases h.line _ _ e with r|⟨rfl,rfl⟩
    · exact r
    exact (b e).elim
  by_cases b : Inside T f 1 2
  · apply oneArc o P col many F cost 1 2 0 (by decide) (by decide) (by decide)
      (by decide) b _ (fun s => (arcs s).2)
    intro i j e
    rcases h.line _ _ e with ⟨rfl,rfl⟩|r
    · exact (a e).elim
    exact r
  obtain ⟨z,zi,p⟩ := freeSlots P col many F cost
  refine ⟨z,zi,p,?_⟩
  intro i j e
  rcases h.line _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (a e).elim
  exact (b e).elim

theorem activePacking (ht : IsOrientedTree T) (h : Base D T U B f)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (P : I → Fin 3 → V) (outside : ∀ s j, P s j ∉ U)
    (row : ∀ s, Function.Injective (P s)) (col : ∀ j, Function.Injective (fun s => P s j))
    (arcs : ∀ s, D.Adj (P s 0) (P s 1) ∧ D.Adj (P s 1) (P s 2))
    (many : 5 ≤ Fintype.card I) (Q R : Finset ↥U)
    (err : ∀ i (u : ↥U), Touch T f (.inr i) (.inl u) →
      (misses D B P u i).card ≤ (if u ∈ Q then 1 else 0) + (if u ∈ R then 1 else 0))
    (cost : Q.card + R.card < Fintype.card I) :
    ContainsSubdigraph D T := by
  apply byLists h o P outside row col arcs many
  intro J hn
  have b := twoLayers ht h P Q R err J hn
  omega

end BurrGA.Alfa

namespace BurrGA.Alfa
open Finset SimpleGraph
open scoped Classical
variable {V I : Type} {k : ℕ} {T : Digraph (Fin k)} {D : Digraph V} {U : Finset V}
variable {f : Fin k → Slots U} {B : V → Prop}

theorem weightedPacking [keyTour : Fact TournamentInput] [Fintype I] (hk : 2 ≤ k) (ht : IsOrientedTree T)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (sz : U.card + 3 = 2*k-2)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v)
    (P : I → Fin 3 → V) (outside : ∀ s j, P s j ∉ U)
    (row : ∀ s, Function.Injective (P s)) (col : ∀ j, Function.Injective (fun s => P s j))
    (arcs : ∀ s, D.Adj (P s 0) (P s 1) ∧ D.Adj (P s 1) (P s 2))
    (many : 5 ≤ Fintype.card I) (B : V → Prop) (w : ↥U → ℕ)
    (err : ∀ i (u : ↥U), (misses D B P u i).card ≤ w u)
    (cap : ∀ u, w u ≤ 2) (cost : ∑ u, w u < Fintype.card I) :
    ContainsSubdigraph D T := by
  obtain ⟨g,h⟩ := getBase hk ht o sz cl B
  let Q := univ.filter (fun u => 1 ≤ w u)
  let R := univ.filter (fun u => 2 ≤ w u)
  have split (u) : w u = (if 1 ≤ w u then 1 else 0) + (if 2 ≤ w u then 1 else 0) := by
    have := cap u
    split_ifs <;> omega
  apply activePacking ht h o P outside row col arcs many Q R
  · intro i u _
    apply (err i u).trans
    simp only [Q,R,mem_filter,mem_univ,true_and]
    exact (split u).le
  unfold Q R
  rw [card_filter,card_filter,← sum_add_distrib,← sum_congr rfl (fun u _ => split u)]
  exact cost

noncomputable def down (D : Digraph V) (C : Fin 5 → V) (u : V) :=
  (univ.filter (fun t => D.Adj u (C t))).card

noncomputable def defects (D : Digraph V) (C : Fin 5 → V) (u : V) :=
  min (down D C u) (5 - down D C u)

theorem pentagon [keyTour : Fact TournamentInput] (hk : 2 ≤ k) (ht : IsOrientedTree T)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (sz : U.card + 3 = 2*k-2)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v)
    (C : Fin 5 → V) (inj : Function.Injective C)
    (out : ∀ s, C s ∉ U) (arc : ∀ s, D.Adj (C s) (C (s+1)))
    (join : ∀ u ∈ U, ∀ s, D.Adj u (C s) ∨ D.Adj (C s) u)
    (cost : ∑ u : ↥U, defects D C u ≤ 4) : ContainsSubdigraph D T := by
  let off (j : Fin 3) : Fin 5 := ⟨j.val,by omega⟩
  let B (u) := 3 ≤ down D C u
  apply weightedPacking hk ht o sz cl (fun s j => C (s + off j))
    (fun _ _ => out _) _ _ _ (by decide) B (fun u => defects D C u) _ _
    (by simpa using Nat.lt_succ_of_le cost)
  · intro s a b e
    have cancel : ∀ x y z : Fin 5, x+y = x+z → y = z := by decide
    exact Fin.ext (congrArg (@Fin.val 5) (cancel _ _ _ (inj e)))
  · intro j a b e
    exact (show ∀ x y z : Fin 5, x+z = y+z → x = y by decide) _ _ _ (inj e)
  · intro s
    have h : ∀ t : Fin 5, t + off 0 = t ∧ t + off 1 = t+1 ∧ t + off 2 = t+1+1 := by
      change ∀ t : Fin 5, t+0=t ∧ t+1=t+1 ∧ t+2=t+1+1; decide
    rw [(h s).1,(h s).2.1,(h s).2.2]
    exact ⟨arc s,arc _⟩
  · intro j u
    let A := univ.filter (fun t => D.Adj u (C t))
    have d : down D C u = A.card := rfl
    have ai : Function.Injective (fun t : Fin 5 => t + off j) := by
      intro s t e
      exact (show ∀ x y z : Fin 5, x+z = y+z → x = y by decide) _ _ _ e
    by_cases b : B u
    · apply le_trans (b := (univ \ A).card)
      · apply card_le_card_of_injOn _ _ ai.injOn
        intro s hs
        apply mem_sdiff.mpr
        refine ⟨mem_univ _,fun hx => (mem_filter.mp hs).2 ?_⟩
        exact ⟨fun _ => (mem_filter.mp hx).2,fun n => (n b).elim⟩
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      unfold defects
      unfold B at b
      omega
    apply le_trans (b := A.card)
    · apply card_le_card_of_injOn _ _ ai.injOn
      intro s hs
      apply mem_filter.mpr
      refine ⟨mem_univ _,(join u u.property _).resolve_right ?_⟩
      exact fun rev => (mem_filter.mp hs).2 ⟨fun z => (b z).elim,fun _ => rev⟩
    unfold B at b
    unfold defects
    omega
  intro u
  unfold defects
  omega

end BurrGA.Alfa
namespace BurrGA.Beta
open Finset SimpleGraph
open BurrGA.Alfa
open scoped Classical
variable {V I : Type} {k : ℕ} {T : Digraph (Fin k)} {D : Digraph V} {U : Finset V}
variable {f : Fin k → Slots U} {B : V → Prop} {C : Fin 5 → V}

/-- Extracted from Alfa.byLists. External lists can be computed in a different
relation from the one used for the internal arcs. -/
theorem assign [Fintype I] (h : Base D T U B f) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (P : I → Fin 3 → V)
    (row : ∀ s, Function.Injective (P s)) (col : ∀ j, Function.Injective (fun s => P s j))
    (arcs : ∀ s, D.Adj (P s 0) (P s 1) ∧ D.Adj (P s 1) (P s 2))
    (many : 5 ≤ Fintype.card I) (F : Fin 3 → Finset I) (cost : Budget T f F) :
    ∃ z : Fin 3 → V, Function.Injective z ∧ (∀ i, ∃ s ∉ F i, z i = P s i) ∧
      ∀ i j, Inside T f i j → D.Adj (z i) (z j) := by
  have useArc (s i j) (e : Inside T f i j) : D.Adj (P s i) (P s j) := by
    rcases h.line _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (arcs s).1
    exact (arcs s).2
  by_cases a : Inside T f 0 1
  · by_cases b : Inside T f 1 2
    · have pair : ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) ⊆ inner T f univ := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl <;> simp [inner,a,b]
      have count := card_le_card pair
      rw [card_pair (by decide)] at count
      have tot := cost univ univ_nonempty
      rw [card_univ,Fintype.card_fin] at tot
      have sm : (univ.biUnion F).card < (univ : Finset I).card := by
        rw [card_univ]
        apply lt_of_le_of_lt card_biUnion_le
        omega
      obtain ⟨s,_,n⟩ := exists_mem_notMem_of_card_lt_card sm
      exact ⟨P s,row s,fun i => ⟨s,fun hi => n (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩),rfl⟩,
        useArc s⟩
    apply oneArc o P col many F cost 0 1 2 (by decide) (by decide) (by decide)
      (by decide) a _ (fun s => (arcs s).1)
    intro i j e
    rcases h.line _ _ e with r|⟨rfl,rfl⟩
    · exact r
    exact (b e).elim
  by_cases b : Inside T f 1 2
  · apply oneArc o P col many F cost 1 2 0 (by decide) (by decide) (by decide)
      (by decide) b _ (fun s => (arcs s).2)
    intro i j e
    rcases h.line _ _ e with ⟨rfl,rfl⟩|r
    · exact (a e).elim
    exact r
  obtain ⟨z,zi,p⟩ := freeSlots P col many F cost
  refine ⟨z,zi,p,?_⟩
  intro i j e
  rcases h.line _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (a e).elim
  exact (b e).elim

def major (D : Digraph V) (C : Fin 5 → V) (u : V) := 3 ≤ down D C u

noncomputable def errors (D : Digraph V) (C : Fin 5 → V) (B : V → Prop) (u : V) :=
  univ.filter fun t => ¬ Matches D B u (C t)

structure Ring (D : Digraph V) (U : Finset V) (C : Fin 5 → V) : Prop where
  inj : Function.Injective C
  out : ∀ s, C s ∉ U
  arc : ∀ s, D.Adj (C s) (C (s+1))
  join : ∀ u ∈ U, ∀ s, D.Adj u (C s) ∨ D.Adj (C s) u

theorem majorityCount (r : Ring D U C) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (u : ↥U) : (errors D C (major D C) u).card = defects D C u ∧ defects D C u ≤ 2 := by
  let A := univ.filter fun t => D.Adj u (C t)
  have d : down D C u = A.card := rfl
  by_cases b : major D C u
  · have e : errors D C (major D C) u = univ \ A := by
      ext
      simp [A,errors,Matches,b]
    rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold defects
    unfold major at b
    omega
  have e : errors D C (major D C) u = A := by
    ext t
    simp [A,errors,Matches,b]
    exact ⟨fun n => (r.join u u.property t).resolve_right n, o _ _⟩
  rw [e]
  unfold defects
  unfold major at b
  omega

def offset (j : Fin 3) : Fin 5 := ⟨j.val,by omega⟩
def paths (C : Fin 5 → V) (s : Fin 5) (j : Fin 3) := C (s + offset j)

theorem pathData (r : Ring D U C) :
    (∀ s, Function.Injective (paths C s)) ∧
    (∀ j, Function.Injective (fun s => paths C s j)) ∧
    (∀ s, D.Adj (paths C s 0) (paths C s 1) ∧ D.Adj (paths C s 1) (paths C s 2)) := by
  refine ⟨?_,?_,?_⟩
  · intro s a b e
    exact Fin.ext (congrArg (@Fin.val 5) (add_left_cancel (r.inj e : s + offset a = s + offset b)))
  · intro j a b e
    exact add_right_cancel (r.inj e : a + offset j = b + offset j)
  intro s
  have eq : ∀ t : Fin 5, t + offset 0 = t ∧ t + offset 1 = t+1 ∧
      t + offset 2 = t+1+1 := by
    change ∀ t : Fin 5, t+0=t ∧ t+1=t+1 ∧ t+2=t+1+1; decide
  unfold paths
  rw [(eq s).1,(eq s).2.1,(eq s).2.2]
  exact ⟨r.arc s,r.arc _⟩

theorem missBound (D : Digraph V) (C : Fin 5 → V) (B : V → Prop) (u : V) (i : Fin 3) :
    (misses D B (paths C) u i).card ≤ (errors D C B u).card := by
  apply card_le_card_of_injOn (fun s => s + offset i)
  · exact fun _ hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  exact (show Function.Injective (fun s : Fin 5 => s + offset i) from
    fun _ _ h => add_right_cancel h).injOn

noncomputable def layer (w : ↥U → ℕ) (a : ℕ) := univ.filter fun u => a ≤ w u

theorem layers (w : ↥U → ℕ) (cap : ∀ u, w u ≤ 2) :
    (layer w 1).card + (layer w 2).card = ∑ u, w u ∧
      ∀ u, w u = (if u ∈ layer w 1 then 1 else 0) + (if u ∈ layer w 2 then 1 else 0) := by
  have split (u) : w u = (if 1 ≤ w u then 1 else 0) + (if 2 ≤ w u then 1 else 0) := by
    have := cap u
    split_ifs <;> omega
  constructor
  · unfold layer
    rw [card_filter,card_filter,← sum_add_distrib]
    exact sum_congr rfl (fun u _ => (split u).symm)
  simpa only [layer,mem_filter,mem_univ,true_and] using split

theorem flexibleBudget (ht : IsOrientedTree T) (h : Base D T U B f)
    (C : Fin 5 → V) (D' : Digraph V) (w : ↥U → ℕ) (cap : ∀ u, w u ≤ 2)
    (bound : ∀ u : ↥U, (errors D' C B u).card ≤ w u) (small : ∑ u, w u ≤ 4) :
    Budget T f (lost D' T f B (paths C)) := by
  obtain ⟨size,split⟩ := layers w cap
  intro J hn
  have a := layerBound ht h (layer w 1) J hn
  have b := layerBound ht h (layer w 2) J hn
  have c := sum_le_sum (s := J) (fun i _ =>
    columnBound (D := D') (B := B) T f (paths C) i (layer w 1) (layer w 2)
      (fun u _ => (missBound _ _ _ _ _).trans ((bound u).trans (split u).le)))
  rw [sum_add_distrib] at c
  rw [Fintype.card_fin]
  omega

/-- This relation is used only to compute external lists.
The original digraph still governs internal arcs. -/
def allow (D : Digraph V) (a b : V) : Digraph V :=
  ⟨fun x y => D.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)⟩

def Near (D : Digraph V) (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (C : Fin 5 → V) (u : ↥U) (t : Fin 5) (g : Fin k → V) :=
  Function.Injective g ∧ (∀ i v, f i = .inl v → g i = v.val) ∧
    (∀ i j, f i = .inr j → g i ∈ Set.range C) ∧
    ∀ i j, T.Adj i j → ¬ D.Adj (g i) (g j) →
      (f i = .inl u ∧ g j = C t) ∨ (f j = .inl u ∧ g i = C t)

theorem prescribed (ht : IsOrientedTree T) (h : Base D T U (major D C) f)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i) (r : Ring D U C)
    (cost : ∑ v : ↥U, defects D C v = 5) (u : ↥U) (t : Fin 5)
    (e : t ∈ errors D C (major D C) u) :
    ∃ g, Near D T f C u t g := by
  let E := allow D u (C t)
  let B := major D C
  let w (v : ↥U) := (errors E C B v).card
  have sub (v : ↥U) : errors E C B v ⊆ errors D C B v := by
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _,fun p => (mem_filter.mp hs).2 ?_⟩
    exact ⟨fun z => Or.inl (p.1 z),fun z => Or.inl (p.2 z)⟩
  have le (v : ↥U) : w v ≤ defects D C v :=
    (card_le_card (sub v)).trans (majorityCount r o v).1.le
  have less : w u < defects D C u := by
    rw [← (majorityCount r o u).1]
    apply card_lt_card
    refine ⟨sub u,fun a => (mem_filter.mp (a e)).2 ?_⟩
    exact ⟨fun _ => Or.inr (Or.inl ⟨rfl,rfl⟩),fun _ => Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  have small : ∑ v, w v ≤ 4 := by
    have z : ∑ v, w v < ∑ v : ↥U, defects D C v :=
      sum_lt_sum (fun v _ => le v) ⟨u,mem_univ _,less⟩
    omega
  have bd := flexibleBudget ht h C E w (fun v => (le v).trans (majorityCount r o v).2)
    (fun _ => le_rfl) small
  obtain ⟨row,col,arcs⟩ := pathData r
  obtain ⟨a,ai,pos,ae⟩ := assign h o _ row col arcs (by decide) _ bd
  have inside (i) : a i ∈ Set.range C ∧ Fits E T f B i (a i) := by
    obtain ⟨s,hs,e⟩ := pos i
    rw [e]
    exact ⟨⟨s+offset i,rfl⟩,of_not_not (fun n => hs (mem_filter.mpr ⟨mem_univ _,n⟩))⟩
  have out (i) : a i ∉ U := by
    obtain ⟨s,e⟩ := (inside i).1
    rw [← e]; exact r.out s
  let g : Slots U → V := Sum.elim Subtype.val a
  have gi : Function.Injective g := by
    rintro (v|x) (w|y) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change v.val = a y at eq; exact (out y (eq ▸ v.property)).elim
    · change a x = w.val at eq; exact (out x (eq.symm ▸ w.property)).elim
    exact congrArg Sum.inr (ai eq)
  have fail (x y) (z : Req T f x y) (n : ¬ D.Adj (g x) (g y)) :
      (x = .inl u ∧ g y = C t) ∨ (y = .inl u ∧ g x = C t) := by
    have v := h.valid x y z
    cases x <;> cases y
    · exact (n v).elim
    · rename_i b i
      rcases ((inside i).2 b (Or.inr z)).1 v with p|⟨d,k⟩|⟨d,_⟩
      · exact (n p).elim
      · exact Or.inl ⟨congrArg Sum.inl (Subtype.ext d),k⟩
      exact (r.out t (d ▸ b.property)).elim
    · rename_i i b
      rcases ((inside i).2 b (Or.inl z)).2 v with p|⟨_,d⟩|⟨k,d⟩
      · exact (n p).elim
      · exact (r.out t (d ▸ b.property)).elim
      exact Or.inr ⟨congrArg Sum.inl (Subtype.ext d),k⟩
    exact (n (ae _ _ z)).elim
  refine ⟨g ∘ f,gi.comp h.inj,?_,?_,fun i j z => fail _ _ ⟨i,j,z,rfl,rfl⟩⟩
  · intro i v eq; rw [Function.comp_apply,eq]; rfl
  intro i j eq
  rw [Function.comp_apply,eq]
  exact (inside j).1

theorem uniqueFault {g : Fin k → V} {u : ↥U} {t : Fin 5}
    (p : Near D T f C u t g) (bad : ¬ ContainsSubdigraph D T) :
    ∃ i j, f i = .inl u ∧ g j = C t ∧
      ((T.Adj i j ∧ ¬ D.Adj (g i) (g j)) ∨ (T.Adj j i ∧ ¬ D.Adj (g j) (g i))) ∧
      ∀ x y, T.Adj x y → ¬ D.Adj (g x) (g y) → (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
  have n : ¬∀ i j, T.Adj i j → D.Adj (g i) (g j) := fun z => bad ⟨g,p.1,z⟩
  push Not at n
  obtain ⟨a,b,e,d⟩ := n
  have q (i j) (hi : f i = .inl u) (hj : g j = C t) (x y)
      (xy : T.Adj x y) (nxy : ¬D.Adj (g x) (g y)) :
      (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
    have same (w) (hw : f w = .inl u) := p.1 ((p.2.1 w u hw).trans (p.2.1 i u hi).symm)
    rcases p.2.2.2 x y xy nxy with ⟨l,r⟩|⟨l,r⟩
    · exact Or.inl ⟨same x l,p.1 (r.trans hj.symm)⟩
    exact Or.inr ⟨p.1 (r.trans hj.symm),same y l⟩
  rcases p.2.2.2 a b e d with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨a,b,l,r,Or.inl ⟨e,d⟩,q a b l r⟩
  exact ⟨b,a,l,r,Or.inr ⟨e,d⟩,q b a l r⟩

noncomputable def links (T : Digraph (Fin k)) (f : Fin k → Slots U) (Q : Finset ↥U) :=
  (Q ×ˢ Q).filter (fun p => Req T f (.inl p.1) (.inl p.2))

theorem layerSaving (ht : IsOrientedTree T) (h : Base D T U B f)
    (Q : Finset ↥U) (J : Finset (Fin 3)) (hn : J.Nonempty) :
    (∑ i ∈ J, (neighbors T f Q i).card) + (inner T f J).card +
      (links T f Q).card + 1 ≤ Q.card + J.card := by
  let A := Q.disjSum J
  let E := ((J.sigma (neighbors T f Q)).disjSum (inner T f J)).disjSum (links T f Q)
  let x : (((Σ _ : Fin 3, ↥U) ⊕ (Fin 3 × Fin 3)) ⊕ (↥U × ↥U)) → Slots U :=
    Sum.elim (Sum.elim (fun z => .inr z.1) (fun z => .inr z.1)) (fun z => .inl z.1)
  let y : (((Σ _ : Fin 3, ↥U) ⊕ (Fin 3 × Fin 3)) ⊕ (↥U × ↥U)) → Slots U :=
    Sum.elim (Sum.elim (fun z => .inl z.2) (fun z => .inr z.2)) (fun z => .inl z.2)
  have na : A.Nonempty := ⟨.inr hn.choose,by simpa [A] using hn.choose_spec⟩
  suffices E.card + 1 ≤ A.card by simpa [E,A,card_sigma] using this
  apply forestBound ht f h.inj A na E x y
  · rintro ((⟨i,u⟩|⟨i,j⟩)|⟨u,v⟩) e
    · simp [E,neighbors] at e
      exact ⟨by simpa [x,A] using e.1,by simpa [y,A] using e.2.1,e.2.2⟩
    · simp [E,inner] at e
      exact ⟨by simpa [x,A] using e.1.1,by simpa [y,A] using e.1.2,Or.inl e.2⟩
    simp [E,links] at e
    exact ⟨by simpa [x,A] using e.1.1,by simpa [y,A] using e.1.2,Or.inl e.2⟩
  rintro ((⟨i,u⟩|⟨i,j⟩)|⟨u,w⟩) e ((⟨a,v⟩|⟨a,b⟩)|⟨v,z⟩) d eq <;> simp [x,y] at eq ⊢
  · exact eq
  · rcases eq with p|⟨rfl,rfl⟩
    · exact p
    simp [E,inner] at e d
    exact ((show ∀ i j, lin i j → ¬lin j i by unfold lin; decide)
      _ _ (h.line _ _ e.2) (h.line _ _ d.2)).elim
  rcases eq with p|⟨rfl,rfl⟩
  · exact p
  simp [E,links] at e d
  obtain ⟨i,j,ij,hi,hj⟩ := e.2
  obtain ⟨a,b,ab,ha,hb⟩ := d.2
  obtain rfl := h.inj (ha.trans hj.symm)
  obtain rfl := h.inj (hb.trans hi.symm)
  exact (ht.1 _ _ ij ab).elim

/-- In any two active layers, internal tree edges can be discounted. -/
theorem pressure [Fintype I] (ht : IsOrientedTree T) (h : Base D T U B f)
    (P : I → Fin 3 → V) (Q R : Finset ↥U)
    (err : ∀ i (u : ↥U), Touch T f (.inr i) (.inl u) →
      (misses D B P u i).card ≤ (if u ∈ Q then 1 else 0) + (if u ∈ R then 1 else 0))
    (fail : ¬ Budget T f (lost D T f B P)) :
    Fintype.card I + (links T f Q).card + (links T f R).card ≤ Q.card + R.card := by
  unfold Budget at fail
  push Not at fail
  obtain ⟨J,hn,b⟩ := fail
  have a := layerSaving ht h Q J hn
  have d := layerSaving ht h R J hn
  have c := sum_le_sum (s := J) (fun i _ => columnBound T f P i Q R (err i))
  rw [sum_add_distrib] at c
  omega

def Saturated (D : Digraph V) (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (B : V → Prop) (P : Fin 5 → Fin 3 → V) (Q R : Finset ↥U) :=
  ∃ J : Finset (Fin 3), J.Nonempty ∧
    (∑ i ∈ J, (lost D T f B P i).card) + 2 * (inner T f J).card + 2 = 5 + 2 * J.card ∧
    (∑ i ∈ J, (neighbors T f Q i).card) + (inner T f J).card + 1 = Q.card + J.card ∧
    (∑ i ∈ J, (neighbors T f R i).card) + (inner T f J).card + 1 = R.card + J.card ∧
    ∀ i ∈ J, (lost D T f B P i).card = (neighbors T f Q i).card + (neighbors T f R i).card

theorem equality (ht : IsOrientedTree T) (h : Base D T U B f)
    (P : Fin 5 → Fin 3 → V) (Q R : Finset ↥U) (cost : Q.card + R.card = 5)
    (err : ∀ i (u : ↥U), Touch T f (.inr i) (.inl u) →
      (misses D B P u i).card ≤ (if u ∈ Q then 1 else 0) + (if u ∈ R then 1 else 0))
    (fail : ¬ Budget T f (lost D T f B P)) :
    Saturated D T f B P Q R ∧ (links T f Q).card = 0 := by
  have zero := pressure ht h P Q R err fail
  rw [Fintype.card_fin] at zero
  refine ⟨?_,by omega⟩
  unfold Budget at fail
  push Not at fail
  obtain ⟨J,hn,b⟩ := fail
  rw [Fintype.card_fin] at b
  have a := layerBound ht h Q J hn
  have d := layerBound ht h R J hn
  have c := sum_le_sum (s := J) (fun i _ => columnBound T f P i Q R (err i))
  rw [sum_add_distrib] at c
  refine ⟨J,hn,by omega,by omega,by omega,?_⟩
  apply (sum_eq_sum_iff_of_le (s := J) (fun i _ => columnBound T f P i Q R (err i))).mp
  rw [sum_add_distrib]
  omega

def mixed (f : Fin k → Slots U) (Q : Finset ↥U) : Set (Fin k) :=
  {i | ∃ u ∈ Q, f i = .inl u}

def Independent (T : Digraph (Fin k)) (M : Set (Fin k)) :=
  ∀ i ∈ M, ∀ j ∈ M, ¬ T.Adj i j

theorem rigid (ht : IsOrientedTree T) (h : Base D T U (major D C) f)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i) (r : Ring D U C)
    (cost : ∑ v : ↥U, defects D C v = 5) (bad : ¬ ContainsSubdigraph D T) :
    let w (u : ↥U) := defects D C u
    let Q := layer w 1
    let R := layer w 2
    Saturated D T f (major D C) (paths C) Q R ∧ Independent T (mixed f Q) := by
  intro w Q R
  obtain ⟨size,split⟩ := layers w (fun u => (majorityCount r o u).2)
  obtain ⟨row,col,arcs⟩ := pathData r
  have fail : ¬ Budget T f (lost D T f (major D C) (paths C)) :=
    fun z => bad (byLists h o (paths C) (fun _ _ => r.out _) row col arcs (by decide) z)
  obtain ⟨sat,zero⟩ := equality ht h (paths C) Q R (size.trans cost) (fun i u _ =>
    (missBound _ _ _ _ _).trans (((majorityCount r o u).1.trans (split u)).le)) fail
  refine ⟨sat,?_⟩
  rintro i ⟨u,hu,hi⟩ j ⟨v,hv,hj⟩ e
  have ne : (links T f Q).Nonempty := ⟨(u,v),mem_filter.mpr
    ⟨mem_product.mpr ⟨hu,hv⟩,i,j,e,hi,hj⟩⟩
  exact (ne_of_gt (card_pos.mpr ne)) zero

/-- Every mixed vertex touches the very same tight subfamily. -/
theorem layerHit (ht : IsOrientedTree T) (h : Base D T U B f)
    (Q : Finset ↥U) (J : Finset (Fin 3)) (hn : J.Nonempty)
    (tight : (∑ i ∈ J, (neighbors T f Q i).card) + (inner T f J).card + 1 =
      Q.card + J.card) :
    ∀ u ∈ Q, ∃ i ∈ J, Touch T f (.inr i) (.inl u) := by
  intro u hu
  by_contra! absent
  have eq (i) (hi : i ∈ J) : neighbors T f Q i = neighbors T f (Q.erase u) i := by
    ext v
    by_cases e : v = u
    · subst v; simp [neighbors,absent i hi]
    simp [neighbors,e]
  have small := layerBound ht h (Q.erase u) J hn
  rw [sum_congr (s₂ := J) rfl (fun i hi => congrArg Finset.card (eq i hi))] at tight
  rw [card_erase_of_mem hu] at small
  have pos := card_pos.mpr (show Q.Nonempty from ⟨u,hu⟩)
  omega

theorem criticalSlots (ht : IsOrientedTree T) (h : Base D T U B f)
    {P : Fin 5 → Fin 3 → V} {Q R : Finset ↥U} (sat : Saturated D T f B P Q R) :
    ∃ J : Finset (Fin 3), J.Nonempty ∧
      (∀ u ∈ Q, ∃ i ∈ J, Touch T f (.inr i) (.inl u)) ∧
      (∀ u ∈ R, ∃ i ∈ J, Touch T f (.inr i) (.inl u)) ∧
      (R = ∅ → (inner T f J).card + 1 = J.card ∧
        ∑ i ∈ J, (neighbors T f Q i).card = Q.card) := by
  obtain ⟨J,hn,_,q,r,_⟩ := sat
  refine ⟨J,hn,layerHit ht h Q J hn q,layerHit ht h R J hn r,?_⟩
  rintro rfl
  simp [neighbors] at r
  constructor <;> omega

variable {L : Set (Fin k)} {p : Fin k} {b : Bool} {H : Finset V}

def sign {W : Type} (D : Digraph W) (b : Bool) (x y : W) :=
  if b then D.Adj x y else D.Adj y x

structure Bundle (T : Digraph (Fin k)) (L : Set (Fin k)) (p : Fin k) (b : Bool) : Prop where
  ne : L.Nonempty
  root : p ∉ L
  leaf : ∀ z ∈ L, ∀ u, (fromRel T.Adj).Adj z u ↔ u = p
  sense : ∀ z ∈ L, sign T b p z

structure Core (D : Digraph V) (T : Digraph (Fin k)) (L : Set (Fin k)) (H : Finset V)
    (g : Fin k → V) : Prop where
  inj : Set.InjOn g Lᶜ
  loc : ∀ i ∉ L, g i ∈ H
  arcs : ∀ i ∉ L, ∀ j ∉ L, T.Adj i j → D.Adj (g i) (g j)

/-- Reindexing as in R3.placeCore, with a tournament certificate in place of
an assumption of the full theorem at smaller orders. -/
theorem prune [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (z : Bundle T L p b)
    (hk : 2 ≤ k-L.ncard) (sz : H.card = 2*(k-L.ncard)-2) (tr : Tour D.Adj H) :
    ∃ g, Core D T L H g := by
  let W := (Lᶜ : Set (Fin k))
  let m := k - L.ncard
  have size : Fintype.card ↥W = m := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    unfold W m
    rw [Set.ncard_compl,Nat.card_eq_fintype_card,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq size).symm
  let A : Digraph (Fin m) := ⟨fun i j => T.Adj (e i).val (e j).val⟩
  have iso : (fromRel A.Adj) ≃g (fromRel T.Adj).induce W := by
    refine ⟨e,?_⟩
    intro i j
    rw [induce_adj,fromRel_adj,fromRel_adj]
    exact and_congr (not_congr (Subtype.ext_iff.symm.trans e.injective.eq_iff)) Iff.rfl
  have ha : IsOrientedTree A :=
    ⟨fun i j => ht.1 _ _,iso.isTree_iff.mpr
      (prunedTree _ ht.2 L (fun x hx => ⟨p,z.root,z.leaf x hx⟩))⟩
  obtain ⟨g,gi,gl,ge⟩ := place hk ha sz tr
  let f (i) := if h : i ∉ L then g (e.symm ⟨i,h⟩) else g (e.symm ⟨p,z.root⟩)
  refine ⟨f,?_,?_,?_⟩
  · intro i hi j hj eq
    simp only [f,dif_pos (show i ∉ L from hi),dif_pos (show j ∉ L from hj)] at eq
    exact congrArg Subtype.val (e.symm.injective (gi eq))
  · intro i hi
    simp only [f,dif_pos hi]
    exact gl _
  intro i hi j hj ij
  simp only [f,dif_pos hi,dif_pos hj]
  apply ge
  change T.Adj (e (e.symm ⟨i,hi⟩)).val (e (e.symm ⟨j,hj⟩)).val
  simpa only [Equiv.apply_symm_apply] using ij

variable [Fintype V]

/-- Every set of free vertices, including unused vertices inside the
tournament, offers strictly fewer than t choices in the required sense. -/
theorem vacant (ht : IsOrientedTree T) (z : Bundle T L p b) (bad : ¬ ContainsSubdigraph D T)
    {g : Fin k → V} (c : Core D T L H g) (A : Finset V)
    (out : ∀ y ∈ A, y ∉ g '' Lᶜ) : (A.filter (sign D b (g p))).card < L.ncard := by
  have adj (i j) (e : T.Adj i j) : (fromRel T.Adj).Adj i j :=
    (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact ht.1 _ _ e e,Or.inl e⟩
  have indep (i) (hi : i ∈ L) (j) (hj : j ∈ L) (e : T.Adj i j) : False :=
    z.root (((z.leaf i hi j).mp (adj _ _ e)) ▸ hj)
  by_contra! plenty
  apply bad
  have hall : ∀ S : Finset ↥L, S.card ≤ (S.biUnion (BurrP1.free D T L g)).card := by
    intro S
    rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    have small : S.card ≤ L.ncard := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]; exact card_le_univ S
    apply (small.trans plenty).trans
    apply card_le_card
    intro y hy
    obtain ⟨m,q⟩ := mem_filter.mp hy
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,out _ m,?_⟩⟩
    intro j _
    have dir := z.sense i i.property
    constructor
    · intro e
      obtain rfl := (z.leaf i i.property j).mp (adj _ _ e)
      cases b <;> simp [sign] at dir q
      · exact q
      exact (ht.1 _ _ e dir).elim
    intro e
    obtain rfl := (z.leaf i i.property j).mp (adj _ _ e).symm
    cases b <;> simp [sign] at dir q
    · exact (ht.1 _ _ e dir).elim
    exact q
  obtain ⟨f,fi,fe,_⟩ := (BurrP1.extend_iff_hall D T L g indep c.inj c.arcs).mpr hall
  exact ⟨f,fi,fe⟩

noncomputable def parents (D : Digraph V) (T : Digraph (Fin k)) (L : Set (Fin k))
    (p : Fin k) (H : Finset V) :=
  H.filter (fun x => ∃ g, Core D T L H g ∧ g p = x)

def Reserve (S : V → V → Prop) (P H : Finset V) (t : ℕ) :=
  ∀ R ⊆ H, R.card ≤ 2*t-1 → ∃ x ∈ P, x ∉ R ∧
    ((R ∪ (univ \ H)).filter (S x)).card < t

theorem reserve [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (z : Bundle T L p b) (bad : ¬ ContainsSubdigraph D T)
    (hk : 2 ≤ k-L.ncard) (sz : H.card = 2*k-3) (tr : Tour D.Adj H) :
    Reserve (sign D b) (parents D T L p H) H L.ncard := by
  intro R sub small
  have pos := (Set.ncard_pos (s := L)).mpr z.ne
  obtain ⟨A,ra,ah,size⟩ := exists_subsuperset_card_eq sub small (by omega)
  have hs : (H \ A).card = 2*(k-L.ncard)-2 := by
    rw [card_sdiff_of_subset ah]; omega
  have inc : H \ A ⊆ H := sdiff_subset
  obtain ⟨f,c⟩ := prune ht z hk hs (D := D)
    ⟨fun _ hu _ hv => tr.1 _ (inc hu) _ (inc hv),fun _ hu _ hv => tr.2 _ (inc hu) _ (inc hv)⟩
  have loc (i) (hi : i ∉ L) := mem_sdiff.mp (c.loc i hi)
  refine ⟨f p,mem_filter.mpr ⟨(loc p z.root).1,f,⟨c.inj,fun i hi => (loc i hi).1,c.arcs⟩,rfl⟩,
    fun e => (loc p z.root).2 (ra e),vacant ht z bad c _ ?_⟩
  rintro y hy ⟨i,hi,rfl⟩
  rcases mem_union.mp hy with e|e
  · exact (loc i hi).2 (ra e)
  exact (mem_sdiff.mp e).2 (loc i hi).1

variable {S : V → V → Prop} {P : Finset V} {t : ℕ}

noncomputable def degree (S : V → V → Prop) (P : Finset V) (x : V) :=
  (P.filter (S x)).card

noncomputable def mark (S : V → V → Prop) (x y : V) : ℕ := if S x y then 1 else 0

omit [Fintype V] in
theorem scoreSum (S : V → V → Prop) (P : Finset V) (x : V) :
    ∑ y ∈ P, mark S x y = degree S P x := by
  unfold degree mark
  rw [card_filter]

omit [Fintype V] in
theorem tally (tr : Tour S P) :
    (∑ x ∈ P, degree S P x) + (∑ x ∈ P, degree S P x) = ∑ _x ∈ P, (P.card - 1) := by
  have one (x) (hx : x ∈ P) :
      (∑ y ∈ P, mark S x y) + (∑ y ∈ P, mark S y x) = P.card - 1 := by
    rw [← sum_add_distrib,← card_erase_of_mem hx]
    have sub : P.erase x = P.filter (fun y => y ≠ x) := by ext; simp [and_comm]
    rw [sub,card_filter]
    apply sum_congr rfl
    intro y hy
    by_cases e : y = x
    · subst y
      have ir : ¬ S x x := fun a => tr.1 x hx x hx a a
      simp [mark,ir]
    rcases tr.2 _ hx _ hy (Ne.symm e) with h|h
    · simp [mark,h,tr.1 _ hx _ hy h,e]
    simp [mark,h,tr.1 _ hy _ hx h,e]
  have total := sum_congr (s₁ := P) (s₂ := P) rfl one
  rw [sum_add_distrib,sum_comm (s := P) (t := P) (f := fun x y => mark S y x)] at total
  simpa only [scoreSum] using total

theorem reserveDegree (sub : P ⊆ H) (rule : Reserve S P H t)
    (R : Finset V) (inc : R ⊆ P) (size : R.card ≤ 2*t-1) :
    ∃ x ∈ P, x ∉ R ∧ degree S R x + degree S (univ \ H) x < t := by
  obtain ⟨x,hx,h,b⟩ := rule R (inc.trans sub) size
  refine ⟨x,hx,h,?_⟩
  rw [filter_union,card_union_of_disjoint] at b
  · exact b
  exact disjoint_left.mpr (fun _ a c => (mem_sdiff.mp (mem_filter.mp c).1).2
    (sub (inc (mem_filter.mp a).1)))

theorem parentCount (pos : 0 < t) (sub : P ⊆ H) (tr : Tour S P)
    (rule : Reserve S P H t) : 2*t+1 ≤ P.card := by
  have low : 2*t ≤ P.card := by
    by_contra! h
    obtain ⟨_,hx,n,_⟩ := rule P sub (by omega)
    exact n hx
  by_contra! h
  have score (x) (hx : x ∈ P) : degree S P x + degree S P x < P.card - 1 := by
    obtain ⟨y,hy,n,b⟩ := reserveDegree sub rule (P.erase x) (erase_subset _ _)
      (by rw [card_erase_of_mem hx]; omega)
    have eq : y = x := by by_contra ne; exact n (mem_erase.mpr ⟨ne,hy⟩)
    subst y
    have q := sum_erase_add P (mark S x) hx
    have ir : ¬ S x x := fun a => tr.1 x hx x hx a a
    rw [scoreSum,scoreSum,show mark S x x = 0 by simp [mark,ir]] at q
    omega
  have neq := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < P.card by omega)) score
  rw [sum_add_distrib,tally tr] at neq
  exact lt_irrefl _ neq

theorem pairChoice (sub : P ⊆ H) (tr : Tour S P) (rule : Reserve S P H t)
    (size : P.card = 2*t+1) (x y : V) (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) :
    degree S P x + degree S (univ \ H) x < t + mark S x y ∨
    degree S P y + degree S (univ \ H) y < t + mark S y x := by
  have hy' : y ∈ P.erase x := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  obtain ⟨a,ha,n,b⟩ := reserveDegree sub rule ((P.erase x).erase y)
    ((erase_subset _ _).trans (erase_subset _ _))
    (by rw [card_erase_of_mem hy',card_erase_of_mem hx]; omega)
  have ax := sum_erase_add P (mark S a) hx
  have ay := sum_erase_add (P.erase x) (mark S a) hy'
  rw [scoreSum,scoreSum] at ax ay
  have ir : mark S a a = 0 := by
    have e : ¬S a a := fun z => tr.1 a ha a ha z z
    simp [mark,e]
  by_cases e : a = x
  · subst a; left; omega
  have d : a = y := by by_contra d; exact n (mem_erase.mpr ⟨d,mem_erase.mpr ⟨e,ha⟩⟩)
  subst a; right; omega

theorem regular (pos : 0 < t) (sub : P ⊆ H) (tr : Tour S P) (rule : Reserve S P H t)
    (size : P.card = 2*t+1) :
    ∀ x ∈ P, degree S P x = t ∧ degree S (univ \ H) x = 0 := by
  have total : (∑ x ∈ P, degree S P x) = ∑ _x ∈ P, t := by
    have z := tally tr
    rw [show P.card - 1 = t+t by omega,sum_add_distrib] at z
    omega
  have upper (x) (hx : x ∈ P) : degree S P x ≤ t := by
    by_contra! h
    have bound (y) (hy : y ∈ P) :
        degree S P y + mark S x y ≤ t + (if x = y then degree S P x else 0) := by
      by_cases ne : x = y
      · subst y
        have ir : ¬S x x := fun a => tr.1 x hx x hx a a
        simp [mark,ir]
      rw [if_neg ne,add_zero]
      have a := pairChoice sub tr rule size x y hx hy ne
      rcases tr.2 _ hx _ hy ne with e|e
      · simp [mark,e,tr.1 _ hx _ hy e] at a ⊢
        omega
      simp [mark,e,tr.1 _ hy _ hx e] at a ⊢
      omega
    have ir : ¬S x x := fun a => tr.1 x hx x hx a a
    have lt := sum_lt_sum bound ⟨x,hx,by simp [mark,ir];omega⟩
    rw [sum_add_distrib,sum_add_distrib,scoreSum,total,sum_ite_eq,if_pos hx] at lt
    exact lt_irrefl _ lt
  have same := (sum_eq_sum_iff_of_le upper).mp total
  intro x hx
  refine ⟨same x hx,?_⟩
  have d : 0 < (P.filter (S x)).card := lt_of_lt_of_eq pos (same x hx).symm
  obtain ⟨y,hy⟩ := card_pos.mp d
  obtain ⟨my,e⟩ := mem_filter.mp hy
  have ne : x ≠ y := by rintro rfl; exact tr.1 _ hx _ hx e e
  have a := pairChoice sub tr rule size x y hx my ne
  simp [mark,e,tr.1 _ hx _ my e,same x hx,same y my] at a
  omega

/-- Complete conclusion about actual parent images for every admissible pruning. -/
def ParentCondition (D : Digraph V) (T : Digraph (Fin k)) :=
  ∀ L p b, Bundle T L p b → 2 ≤ k-L.ncard →
  ∀ H : Finset V, H.card = 2*k-3 → Tour D.Adj H →
    let P := parents D T L p H
    let S := sign D b
    Reserve S P H L.ncard ∧ 2*L.ncard+1 ≤ P.card ∧
      (P.card = 2*L.ncard+1 → ∀ x ∈ P,
        degree S P x = L.ncard ∧ degree S (univ \ H) x = 0) ∧
      ∀ g, Core D T L H g → ∀ A : Finset V,
        (∀ y ∈ A, y ∉ g '' Lᶜ) → degree S A (g p) < L.ncard

theorem parentCondition [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (bad : ¬ ContainsSubdigraph D T) :
    ParentCondition D T := by
  intro L p b z hk H sz tr P S
  have sub : P ⊆ H := filter_subset _ _
  have trP : Tour S P := by
    change Tour (sign D b) P
    cases b
    · constructor
      · intro x hx y hy e; exact tr.1 y (sub hy) x (sub hx) e
      intro x hx y hy ne
      exact tr.2 _ (sub hy) _ (sub hx) (Ne.symm ne)
    exact ⟨fun _ hx _ hy => tr.1 _ (sub hx) _ (sub hy),
      fun _ hx _ hy => tr.2 _ (sub hx) _ (sub hy)⟩
  have pos := (Set.ncard_pos (s := L)).mpr z.ne
  have rule := reserve ht z bad hk sz tr
  exact ⟨rule,parentCount pos sub trP rule,regular pos sub trP rule,
    fun _ c A out => vacant ht z bad c A out⟩


end BurrGA.Beta
namespace BurrGA.Gama
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {A L : Set (Fin k)} {c : Fin k} {g : Fin k → V}
variable {X H U W : Finset V} {x : V} {b : Bool}

theorem shadow (ht : IsOrientedTree T) {i j} (e : T.Adj i j) :
    (fromRel T.Adj).Adj i j :=
  (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact ht.1 _ _ e e,Or.inl e⟩

theorem signOnly (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    {u v : V} {a d : Bool} (p : sign D a u v) (q : sign D d u v) : a = d := by
  cases a <;> cases d <;> simp [sign] at p q ⊢
  · exact o _ _ p q
  exact o _ _ p q

theorem restrictTour (tr : Tour D.Adj H) (s : X ⊆ H) : Tour D.Adj X :=
  ⟨fun i h j m => tr.1 i (s h) j (s m), fun i h j m => tr.2 i (s h) j (s m)⟩

theorem reverseTour (tr : Tour D.Adj H) (b : Bool) : Tour (sign D b) H := by
  cases b
  · exact ⟨fun i h j m => tr.1 j m i h, fun i h j m e => tr.2 j m i h (Ne.symm e)⟩
  exact tr

section Signed
variable {B : I → Finset V} {d : I → Bool}

noncomputable def options (D : Digraph V) (d : I → Bool) (B : I → Finset V)
    (x : V) (i : I) := (B i).filter (sign D (d i) x)

def hall (F : I → Finset V) := ∀ S : Finset I, S.card ≤ (S.biUnion F).card

def bySign (d : I → Bool) (F : I → Finset V) :=
  ∀ b : Bool, ∀ S : Finset I, (∀ i ∈ S, d i = b) → S.card ≤ (S.biUnion F).card

theorem splitHall (o : ∀ i j, D.Adj i j → ¬D.Adj j i) :
    hall (options D d B x) ↔ bySign d (options D d B x) := by
  refine ⟨fun h _ S _ => h S,?_⟩
  intro h S
  let P := S.filter (fun i => d i = true)
  let N := S.filter (fun i => ¬ d i = true)
  let F := options D d B x
  have a := h true P (fun _ m => (mem_filter.mp m).2)
  have z (i) (m : i ∈ N) : d i = false := by simpa using (mem_filter.mp m).2
  have e := h false N z
  have sep : Disjoint (P.biUnion F) (N.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro y p n
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp p
    obtain ⟨j,hj,r⟩ := mem_biUnion.mp n
    have s := signOnly o (mem_filter.mp m).2 (mem_filter.mp r).2
    rw [(mem_filter.mp hi).2,z j hj] at s
    cases s
  have inc : P.biUnion F ∪ N.biUnion F ⊆ S.biUnion F :=
    union_subset (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
      (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
  have q := card_le_card inc
  rw [card_union_of_disjoint sep] at q
  have eq : P.card + N.card = S.card := card_filter_add_card_filter_not _
  exact eq.ge.trans ((Nat.add_le_add a e).trans q)

def Obstruction (d : I → Bool) (F : I → Finset V) :=
  ∃ b : Bool, ∃ S : Finset I, S.Nonempty ∧ (∀ i ∈ S, d i = b) ∧
    (S.biUnion F).card + 1 = S.card ∧
    (∀ P ⊂ S, P.card ≤ (P.biUnion F).card) ∧
    ∀ i ∈ S, (S.erase i).biUnion F = S.biUnion F

/-- A signed version of BurrP1.tight_defect with explicit minimality. -/
theorem tightSign [Fintype I] {F : I → Finset V} (n : ¬ bySign d F) :
    Obstruction d F := by
  unfold bySign at n
  push Not at n
  obtain ⟨b,P,c,l⟩ := n
  let C := univ.filter fun S : Finset I => (∀ i ∈ S, d i = b) ∧ (S.biUnion F).card < S.card
  obtain ⟨S,h,small⟩ := C.exists_min_image Finset.card
    ⟨P,mem_filter.mpr ⟨mem_univ _,c,l⟩⟩
  obtain ⟨u,lt⟩ := (mem_filter.mp h).2
  have m (R : Finset I) (p : R ⊂ S) : R.card ≤ (R.biUnion F).card := by
    by_contra! no
    exact (not_le_of_gt (card_lt_card p)) (small R
      (mem_filter.mpr ⟨mem_univ _,fun i hi => u i (p.1 hi),no⟩))
  have ne := card_pos.mp (Nat.zero_lt_of_lt lt)
  have sub (i : I) := biUnion_subset_biUnion_of_subset_left F (erase_subset i S)
  refine ⟨b,S,ne,u,?_,m,?_⟩
  · obtain ⟨i,hi⟩ := ne
    have a := (m _ (erase_ssubset hi)).trans (card_le_card (sub i))
    rw [card_erase_of_mem hi] at a
    omega
  intro i hi
  apply eq_of_subset_of_card_le (sub i)
  have a := m _ (erase_ssubset hi)
  rw [card_erase_of_mem hi] at a
  omega

def Park (D : Digraph V) (d : I → Bool) (B : I → Finset V) (X : Finset V)
    (x : V) (P : Finset I) :=
  ∃ r : I → V, Set.InjOn r P ∧ ∀ i ∈ P, r i ∈ options D d B x i ∧ r i ∉ X

/-- The sharper union cost. The empty family contributes zero. -/
noncomputable def cost [Fintype I] (d : I → Bool) (B : I → Finset V)
    (X : Finset V) (P : Finset I) (b : Bool) :=
  (univ.filter (fun S : Finset I => S.Nonempty ∧ ∀ i ∈ S, i ∉ P ∧ d i = b)).sup
    (fun S => S.card + (X \ S.biUnion B).card)

theorem price [Fintype I] (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (n : ¬ hall (options D d B x)) {P : Finset I} (ok : Park D d B X x P) :
    ∃ b : Bool, degree (sign D b) X x < cost d B X P b := by
  obtain ⟨b,S,_,side,cut,_,_⟩ := tightSign (fun h => n ((splitHall o).mpr h))
  obtain ⟨r,ri,rr⟩ := ok
  let A := S \ P
  let N := X.filter (sign D b x)
  let M := N ∩ A.biUnion B
  have sm : M ⊆ S.biUnion (options D d B x) := by
    intro y hy
    obtain ⟨h,j⟩ := mem_inter.mp hy
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp j
    have si := (mem_sdiff.mp hi).1
    exact mem_biUnion.mpr ⟨i,si,mem_filter.mpr ⟨m,by rw [side i si]; exact (mem_filter.mp h).2⟩⟩
  have sp : (S ∩ P).image r ⊆ S.biUnion (options D d B x) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,(rr i (mem_inter.mp hi).2).1⟩
  have dis : Disjoint M ((S ∩ P).image r) := by
    apply Finset.disjoint_left.mpr
    intro y hy m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact (rr i (mem_inter.mp hi).2).2 (mem_filter.mp (mem_inter.mp hy).1).1
  have e := card_le_card (union_subset sm sp)
  rw [card_union_of_disjoint dis,card_image_of_injOn
    (show Set.InjOn r (↑(S ∩ P : Finset I)) from ri.mono (fun _ h => (mem_inter.mp h).2))] at e
  have p : A.card + (S ∩ P).card = S.card := card_sdiff_add_card_inter _ _
  have m : M.card < A.card := by omega
  have n' : (N \ A.biUnion B).card + M.card = N.card := card_sdiff_add_card_inter _ _
  have z : (N \ A.biUnion B).card ≤ (X \ A.biUnion B).card :=
    card_le_card (fun _ h => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,
      (mem_sdiff.mp h).2⟩)
  have a : A ∈ univ.filter (fun R : Finset I => R.Nonempty ∧ ∀ i ∈ R, i ∉ P ∧ d i = b) :=
    mem_filter.mpr ⟨mem_univ _,card_pos.mp (Nat.zero_lt_of_lt m),
      fun i h => ⟨(mem_sdiff.mp h).2,side _ (mem_sdiff.mp h).1⟩⟩
  refine ⟨b,lt_of_lt_of_le ?_ (le_sup (f := fun S => S.card + (X \ S.biUnion B).card) a)⟩
  change N.card < _
  omega


end Signed

def Pay (D : Digraph V) (X : Finset V) (K : V → Bool → ℕ) :=
  ∃ t : V → Bool, (∀ x ∈ X, degree (sign D (t x)) X x < K x (t x)) ∧
    (∀ b : Bool, ∀ Y ⊆ X, (∀ x ∈ Y, t x = b) →
      Y.card * (Y.card - 1) + 2 * Y.card ≤ 2 * ∑ x ∈ Y, K x b) ∧
    ∀ l : Bool → ℕ, (∀ x ∈ X, K x (t x) ≤ l (t x)) →
      X.card ≤ (2*l true - 1) + (2*l false - 1)

theorem account {K : V → Bool → ℕ} (tr : Tour D.Adj X)
    (h : ∀ x ∈ X, ∃ b : Bool, degree (sign D b) X x < K x b) : Pay D X K := by
  let t (x : V) := if m : x ∈ X then (h x m).choose else false
  have n (x) (m : x ∈ X) : degree (sign D (t x)) X x < K x (t x) := by
    simp only [t,dif_pos m]
    exact (h x m).choose_spec
  have tiny (b : Bool) (Y : Finset V) (s : Y ⊆ X) (p : ∀ x ∈ Y, t x = b)
      (x) (m : x ∈ Y) : degree (sign D b) Y x < K x b := by
    have e := n x (s m)
    rw [p x m] at e
    exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ s)) e
  refine ⟨t,n,?_,?_⟩
  · intro b Y s p
    have small := sum_le_sum (fun x hx => Nat.succ_le_of_lt (tiny b Y s p x hx))
    simp only [Nat.succ_eq_add_one,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at small
    have total := tally (reverseTour (restrictTour tr s) b)
    rw [sum_const,smul_eq_mul] at total
    omega
  intro l bound
  have cap (b : Bool) (Y : Finset V) (s : Y ⊆ X) (p : ∀ x ∈ Y, t x = b) :
      Y.card ≤ 2*l b - 1 := by
    by_contra! fail
    have score (x) (hx : x ∈ Y) :
        degree (sign D b) Y x + degree (sign D b) Y x < Y.card - 1 := by
      have d := bound x (s hx)
      rw [p x hx] at d
      have f := tiny b Y s p x hx
      omega
    have neq := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Y.card by omega)) score
    rw [sum_add_distrib,tally (reverseTour (restrictTour tr s) b)] at neq
    exact lt_irrefl _ neq
  rw [← card_filter_add_card_filter_not (s := X) (fun x => t x = true)]
  exact Nat.add_le_add (cap true _ (filter_subset _ _) (fun _ m => (mem_filter.mp m).2))
    (cap false _ (filter_subset _ _) (fun _ m => by simpa using (mem_filter.mp m).2))

noncomputable def ray (T : Digraph (Fin k)) (c : Fin k) (A : Set (Fin k)) (a : ↥A) : Bool :=
  @decide (T.Adj c a) (Classical.propDecidable _)

def Star (T : Digraph (Fin k)) (c : Fin k) (A : Set (Fin k)) :=
  ∀ i ∈ A, (fromRel T.Adj).Adj c i

theorem starIndependent (ht : IsOrientedTree T) (z : Star T c A) :
    Independent T A := by
  intro i hi j hj e
  exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _
    (is3Clique_triple_iff.mpr ⟨z i hi,z j hj,shadow ht e⟩)

theorem starSign (z : Star T c A) (a : ↥A) : sign T (ray T c A a) c a := by
  rcases ((fromRel_adj _ _ _).mp (z _ a.property)).2 with e|e
  · simp [sign,ray,e]
  by_cases f : T.Adj c a <;> simp [sign,ray,f,e]

def away (A : Set (Fin k)) (c : Fin k) := (insert c A)ᶜ

def atCentre (g : Fin k → V) (c : Fin k) (x : V) (i : Fin k) := if i = c then x else g i

variable [Fintype V]

noncomputable def stock (g : Fin k → V) (c : Fin k) (A : Set (Fin k)) :=
  univ.filter (fun y => y ∉ g '' away A c)

noncomputable def anchors (D : Digraph V) (T : Digraph (Fin k)) (g : Fin k → V)
    (c : Fin k) (A : Set (Fin k)) (a : ↥A) :=
  (stock g c A).filter fun y => ∀ i ∈ away A c,
    (T.Adj a i → D.Adj y (g i)) ∧ (T.Adj i a → D.Adj (g i) y)

def Frozen (D : Digraph V) (T : Digraph (Fin k)) (g : Fin k → V)
    (c : Fin k) (A : Set (Fin k)) :=
  Set.InjOn g (away A c) ∧ ∀ i ∈ away A c, ∀ j ∈ away A c, T.Adj i j → D.Adj (g i) (g j)

def FitsCentre (D : Digraph V) (T : Digraph (Fin k)) (g : Fin k → V)
    (c : Fin k) (A : Set (Fin k)) (x : V) :=
  x ∈ stock g c A ∧ ∀ i ∈ away A c,
    (T.Adj c i → D.Adj x (g i)) ∧ (T.Adj i c → D.Adj (g i) x)

theorem awayEq (c i : Fin k) (A : Set (Fin k)) :
    i ∈ away A c ↔ i ≠ c ∧ i ∉ A := by simp [away]

omit [Fintype V] in
theorem hub (z : Star T c A) : c ∉ A := fun m => (z c m).ne rfl

theorem coreMove (ht : IsOrientedTree T) (f : Frozen D T g c A)
    (ok : FitsCentre D T g c A x) : Core D T A univ (atCentre g c x) := by
  have nm := (mem_filter.mp ok.1).2
  have avoid (i) (hi : i ∈ away A c) : g i ≠ x := fun e => nm ⟨i,hi,e⟩
  refine ⟨?_,fun _ _ => mem_univ _,?_⟩
  · intro i hi j hj eq
    by_cases mi : i = c <;> by_cases mj : j = c <;> simp only [atCentre,mi,mj,if_pos] at eq
    · exact mi.trans mj.symm
    · exact (avoid j ((awayEq ..).mpr ⟨mj,hj⟩) eq.symm).elim
    · exact (avoid i ((awayEq ..).mpr ⟨mi,hi⟩) eq).elim
    exact f.1 ((awayEq ..).mpr ⟨mi,hi⟩) ((awayEq ..).mpr ⟨mj,hj⟩) eq
  intro i hi j hj e
  by_cases mi : i = c
  · subst i
    have n := (shadow ht e).ne.symm
    simpa [atCentre,n] using (ok.2 j ((awayEq ..).mpr ⟨n,hj⟩)).1 e
  by_cases mj : j = c
  · subst j; simpa [atCentre,mi] using (ok.2 i ((awayEq ..).mpr ⟨mi,hi⟩)).2 e
  simpa [atCentre,mi,mj] using
    f.2 i ((awayEq ..).mpr ⟨mi,hi⟩) j ((awayEq ..).mpr ⟨mj,hj⟩) e


omit [Fintype V] in
theorem signIff (ht : IsOrientedTree T) {a : Fin k} {y : V} (q : sign T b c a) :
    sign D b x y ↔ ((T.Adj a c → D.Adj y x) ∧ (T.Adj c a → D.Adj x y)) := by
  cases b
  · change T.Adj a c at q
    simp [sign,q,ht.1 _ _ q]
  change T.Adj c a at q
  simp [sign,q,ht.1 _ _ q]

theorem centreLists (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬ D.Adj j i)
    (z : Star T c A) :
    BurrP1.free D T A (atCentre g c x) =
      options D (ray T c A) (anchors D T g c A) x := by
  funext a
  ext y
  have eq (i) (m : i ∈ away A c) : atCentre g c x i = g i :=
    if_neg ((awayEq ..).mp m).1
  have fix : atCentre g c x c = x := if_pos rfl
  constructor
  · intro h
    obtain ⟨_,out,edges⟩ := mem_filter.mp h
    have s := edges c (hub z)
    rw [fix] at s
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,
      (signIff ht (starSign z a)).mpr s⟩
    · rintro ⟨i,m,rfl⟩; exact out ⟨i,((awayEq ..).mp m).2,eq i m⟩
    intro i m
    rw [← eq i m]
    exact edges i ((awayEq ..).mp m).2
  intro h
  obtain ⟨p,d⟩ := mem_filter.mp h
  obtain ⟨u,f⟩ := mem_filter.mp p
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rintro ⟨i,n,rfl⟩
    by_cases e : i = c
    · subst i; rw [fix] at d
      cases h' : ray T c A a <;> simp [sign,h'] at d <;> exact o _ _ d d
    have m := (awayEq ..).mpr ⟨e,n⟩
    exact (mem_filter.mp u).2 ⟨i,m,(eq i m).symm⟩
  intro i n
  by_cases e : i = c
  · subst i; rw [fix]; exact (signIff ht (starSign z a)).mp d
  have m := (awayEq ..).mpr ⟨e,n⟩
  rw [eq i m]
  exact f i m

theorem centreIff (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬ D.Adj j i)
    (z : Star T c A) (f : Frozen D T g c A) (ok : FitsCentre D T g c A x) :
    (∃ j : Fin k → V, Function.Injective j ∧
        (∀ i a, T.Adj i a → D.Adj (j i) (j a)) ∧ ∀ i ∉ A, j i = atCentre g c x i) ↔
      bySign (ray T c A) (options D (ray T c A) (anchors D T g c A) x) := by
  have r := coreMove ht f ok
  rw [BurrP1.extend_iff_hall D T A _ (starIndependent ht z) r.inj r.arcs,centreLists ht o z]
  exact splitHall o

def Tests (D : Digraph V) (T : Digraph (Fin k)) (g : Fin k → V) (c : Fin k) :=
  ∀ A : Set (Fin k), Star T c A → Frozen D T g c A →
    let d := ray T c A
    let B := anchors D T g c A
    (∀ x, FitsCentre D T g c A x → Obstruction d (options D d B x)) ∧
    ∀ X : Finset V, Tour D.Adj X → (∀ x ∈ X, FitsCentre D T g c A x) →
      ∀ P : V → Finset ↥A, (∀ x ∈ X, Park D d B X x (P x)) →
        Pay D X (fun x => cost d B X (P x))

theorem starTests (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬ D.Adj j i)
    (bad : ¬ ContainsSubdigraph D T) : Tests D T g c := by
  intro A z f d B
  have no (x) (ok : FitsCentre D T g c A x) : ¬ bySign d (options D d B x) := by
    intro h
    obtain ⟨j,ji,je,_⟩ := (centreIff ht o z f ok).mpr h
    exact bad ⟨j,ji,je⟩
  refine ⟨fun _ ok => tightSign (no _ ok),?_⟩
  intro X tr q P good
  exact account tr (fun x m =>
    price o (fun h => no x (q x m) ((splitHall o).mp h)) (good x m))

def Whole (T : Digraph (Fin k)) (c : Fin k) := {i | (fromRel T.Adj).Adj c i}

theorem allNeighbours (ht : IsOrientedTree T) (inj : Function.Injective g)
    (fail : ∀ i j, T.Adj i j → ¬D.Adj (g i) (g j) → i = c ∨ j = c) :
    (∀ A, Frozen D T g c A) ∧
    ∀ x ∈ stock g c (Whole T c), FitsCentre D T g c (Whole T c) x := by
  constructor
  · intro A
    refine ⟨inj.injOn,?_⟩
    intro i hi j hj e
    by_contra n
    exact (fail i j e n).elim ((awayEq ..).mp hi).1 ((awayEq ..).mp hj).1
  intro x m
  refine ⟨m,fun i hi => ?_⟩
  have u := ((awayEq ..).mp hi).2
  exact ⟨fun e => (u (shadow ht e)).elim,fun e => (u (shadow ht e).symm).elim⟩

theorem atFault {f : Fin k → Slots U} {C : Fin 5 → V} {u : ↥U} {t : Fin 5}
    (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬ D.Adj j i)
    (p : Near D T f C u t g) (bad : ¬ ContainsSubdigraph D T) :
    ∃ i j, f i = .inl u ∧ g j = C t ∧
      ∀ a, a = i ∨ a = j → Tests D T g a ∧ (∀ A, Frozen D T g a A) ∧
        ∀ x ∈ stock g a (Whole T a), FitsCentre D T g a (Whole T a) x := by
  obtain ⟨i,j,m,n,_,e⟩ := uniqueFault p bad
  refine ⟨i,j,m,n,fun a h => ⟨starTests ht o bad,allNeighbours ht p.1 ?_⟩⟩
  intro l r z q
  rcases e l r z q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.imp Eq.symm Eq.symm
  exact h.symm.imp Eq.symm Eq.symm


/- The forest version of pruning places any induced complement. -/
omit [Fintype V] in
theorem coreFrom (ht : IsOrientedTree T) (hk : 1 ≤ k-L.ncard)
    (a : BurrP1.universalAt D (↑H) (k-L.ncard)) : ∃ g, Core D T L H g := by
  have e : Lᶜ.ncard = k-L.ncard := by
    rw [Set.ncard_compl,Nat.card_eq_fintype_card,Fintype.card_fin]
  obtain ⟨v,vi,vl,ve⟩ := BurrP1.forest_part D T ht Lᶜ e (by omega) (↑H) a
  obtain ⟨a,ha⟩ := (Set.ncard_pos (s := Lᶜ)).mp (show 0 < Lᶜ.ncard by omega)
  let f (i : Fin k) := if h : i ∉ L then v ⟨i,h⟩ else v ⟨a,ha⟩
  refine ⟨f,?_,?_,?_⟩
  · intro i hi j hj eq
    simp only [f,dif_pos (show i ∉ L from hi),dif_pos (show j ∉ L from hj)] at eq
    exact congrArg Subtype.val (vi eq)
  · intro i hi
    simp only [f,dif_pos hi]
    exact vl _
  intro i hi j hj z
  simp only [f,dif_pos hi,dif_pos hj]
  exact ve ⟨i,hi⟩ ⟨j,hj⟩ z

omit [Fintype V] in
theorem forestCore [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (hk : 2 ≤ k-L.ncard)
    (sz : 2*(k-L.ncard)-2 ≤ H.card) (tr : Tour D.Adj H) :
    ∃ g, Core D T L H g := by
  obtain ⟨J,sub,m⟩ := exists_subset_card_eq sz
  have a : BurrP1.universalAt D (↑H) (k-L.ncard) := by
    intro T' ht'
    obtain ⟨v,vi,vl,ve⟩ := place hk ht' m (restrictTour tr sub)
    exact ⟨v,vi,fun _ => sub (vl _),ve⟩
  exact coreFrom ht (by omega) a

omit [Fintype V] in
theorem reservedCore [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (hk : 2 ≤ k-L.ncard)
    (tr : Tour D.Adj H) {R : Finset V} (hr : R ⊆ H)
    (sz : 2*(k-L.ncard)-2 + R.card ≤ H.card) : ∃ g, Core D T L (H \ R) g := by
  apply forestCore ht hk _ (restrictTour tr sdiff_subset)
  rw [card_sdiff_of_subset hr]; omega

def Leaves (T : Digraph (Fin k)) (L : Set (Fin k)) :=
  ∀ z ∈ L, ∃ p ∉ L, ∀ u, (fromRel T.Adj).Adj z u ↔ u = p

def Joint (D : Digraph V) (T : Digraph (Fin k)) :=
  ∀ L, Leaves T L → 2 ≤ k-L.ncard →
    ∀ H : Finset V, Tour D.Adj H → 2*(k-L.ncard)-2 ≤ H.card →
      (∃ g, Core D T L H g) ∧ ∀ g, Core D T L H g →
        ∃ S : Finset ↥L, S.Nonempty ∧ (S.biUnion (BurrP1.free D T L g)).card + 1 = S.card ∧
          ∀ i ∈ S, (S.erase i).biUnion (BurrP1.free D T L g) = S.biUnion (BurrP1.free D T L g)

theorem joint [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T) : Joint D T := by
  intro L leaf hk H tr sz
  exact ⟨forestCore ht hk sz tr,fun g r =>
    BurrP1.defect_at_core D T L g ht leaf r.inj r.arcs bad⟩

structure Family (T : Digraph (Fin k)) (L : Set (Fin k)) (p : ↥L → Fin k)
    (s : ↥L → Bool) : Prop where
  parent : ∀ z, p z ∉ L
  only : ∀ z : ↥L, ∀ u, (fromRel T.Adj).Adj z u ↔ u = p z
  sense : ∀ z : ↥L, sign T (s z) (p z) z

variable {p : ↥L → Fin k} {s : ↥L → Bool}

omit [Fintype V] in
theorem leaves (f : Family T L p s) : Leaves T L :=
  fun z m => ⟨_,f.parent ⟨z,m⟩,f.only ⟨z,m⟩⟩

theorem leafList (ht : IsOrientedTree T) (f : Family T L p s)
    (a : Core D T L H g) (y : V) (z : ↥L) (out : y ∉ H)
    (ok : sign D (s z) (g (p z)) y) : y ∈ BurrP1.free D T L g z := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rintro ⟨i,m,rfl⟩; exact out (a.loc _ m)
  intro i _
  constructor
  · intro e
    obtain rfl := (f.only z i).mp (shadow ht e)
    exact ((signIff ht (f.sense z)).mp ok).1 e
  intro e
  obtain rfl := (f.only z i).mp (shadow ht e).symm
  exact ((signIff ht (f.sense z)).mp ok).2 e

theorem familyCut (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T)
    (f : Family T L p s) (a : Core D T L H g) (out : Disjoint W H) :
    ∃ S : Finset ↥L, S.Nonempty ∧ ∃ C ⊆ W, C.card < S.card ∧
      ∀ i ∈ S, ∀ y ∈ W, sign D (s i) (g (p i)) y → y ∈ C := by
  obtain ⟨S,m,q,_⟩ := BurrP1.defect_at_core D T L g ht (leaves f) a.inj a.arcs bad
  refine ⟨S,m,W ∩ S.biUnion (BurrP1.free D T L g),inter_subset_left,?_,?_⟩
  · exact lt_of_le_of_lt (card_le_card inter_subset_right) (by omega)
  intro i hi y hy z
  exact mem_inter.mpr ⟨hy,mem_biUnion.mpr ⟨i,hi,leafList ht f a _ _
    (Finset.disjoint_left.mp out hy) z⟩⟩

noncomputable def trapped (D : Digraph V) (b : Bool) (H W C : Finset V) :=
  H.filter fun u => ∀ y ∈ W, sign D b u y → y ∈ C

theorem distinctCut (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T)
    (f : Family T L p (fun _ => b)) (pi : Function.Injective p)
    (a : Core D T L H g) (out : Disjoint W H) :
    ∃ C ⊆ W, C.card < L.ncard ∧ C.card < (trapped D b H W C).card := by
  obtain ⟨S,_,C,sub,small,h⟩ := familyCut ht bad f a out
  have bound : S.card ≤ L.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]; exact card_le_univ S
  refine ⟨C,sub,lt_of_lt_of_le small bound,lt_of_lt_of_le small ?_⟩
  exact card_le_card_of_injOn (fun i => g (p i))
    (fun i hi => mem_filter.mpr ⟨a.loc _ (f.parent i),h i hi⟩)
    (fun i _ j _ eq => pi (a.inj (f.parent i) (f.parent j) eq))

theorem reserveCut [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T)
    (f : Family T L p (fun _ => b)) (pi : Function.Injective p)
    (hk : 2 ≤ k-L.ncard) (tr : Tour D.Adj H) {R : Finset V} (hr : R ⊆ H)
    (sz : 2*(k-L.ncard)-2 + R.card ≤ H.card) (out : Disjoint W H) :
    ∃ C ⊆ W ∪ R, C.card < L.ncard ∧ C.card < (trapped D b (H \ R) (W ∪ R) C).card := by
  obtain ⟨a,m⟩ := reservedCore ht hk tr hr sz
  apply distinctCut ht bad f pi m
  apply Finset.disjoint_left.mpr
  intro y hy h
  exact (mem_union.mp hy).elim (fun e => Finset.disjoint_left.mp out e (mem_sdiff.mp h).1)
    (mem_sdiff.mp h).2


/-- Missing a sign somewhere, including completely empty profiles. -/
noncomputable def partials (D : Digraph V) (b : Bool) (U W : Finset V) :=
  U.filter fun u => ∃ y ∈ W, ¬sign D b u y

noncomputable def mass (D : Digraph V) (b : Bool) (U W : Finset V) :=
  ∑ u ∈ U, min (degree (sign D b) W u) (W.card - degree (sign D b) W u)

def Positive (D : Digraph V) (b : Bool) (U W : Finset V) :=
  ∀ u ∈ U, ∃ v ∈ W, sign D b u v

omit [Fintype V] in
theorem partialBound (pos : Positive D b U W) :
    (partials D b U W).card ≤ mass D b U W := by
  unfold partials mass
  rw [card_filter]
  apply sum_le_sum
  intro u m
  split
  next h =>
    obtain ⟨y,hy,no⟩ := h
    obtain ⟨v,hv,q⟩ := pos u m
    have d : degree (sign D b) W u < W.card := by
      apply card_lt_card
      exact ⟨filter_subset _ _,fun inc => no (mem_filter.mp (inc hy)).2⟩
    exact le_min (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,q⟩⟩) (by omega)
  exact Nat.zero_le _

/-- Keep any matchable subfamily of partial profiles. The remaining
partial profiles must exceed the available pruning budget. -/
theorem matchingReserve [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T)
    (f : Family T L p (fun _ => b)) (pi : Function.Injective p)
    (hk : 2 ≤ k-L.ncard) (tr : Tour D.Adj U) (out : Disjoint W U) (wide : L.ncard ≤ W.card)
    (X : Finset V) (sub : X ⊆ partials D b U W)
    (m : V → V) (mi : Set.InjOn m X) (ok : ∀ x ∈ X, m x ∈ W ∧ sign D b x (m x)) :
    U.card + X.card < 2*(k-L.ncard)-2 + (partials D b U W).card := by
  by_contra! n
  let R := partials D b U W \ X
  have r : R ⊆ U := sdiff_subset.trans (filter_subset _ _)
  have sz : 2*(k-L.ncard)-2 + R.card ≤ U.card := by
    have q : R.card + X.card = (partials D b U W).card := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨g,c⟩ := reservedCore ht hk tr r sz
  obtain ⟨C,s,small,l⟩ := distinctCut ht bad f pi c (out.mono_right sdiff_subset)
  have inc (i) (hi : i ∈ trapped D b (U \ R) W C) : i ∈ X := by
    obtain ⟨u,q⟩ := mem_filter.mp hi
    obtain ⟨v,hv⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le small wide)
    by_contra no
    exact (mem_sdiff.mp u).2 (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨(mem_sdiff.mp u).1,v,hv.1,fun e => hv.2 (q v hv.1 e)⟩,no⟩)
  exact (not_le_of_gt l) (card_le_card_of_injOn m
    (fun i hi => (mem_filter.mp hi).2 _ (ok i (inc i hi)).1 (ok i (inc i hi)).2)
    (mi.mono (fun i hi => inc i hi)))

def Joined (D : Digraph V) (U W : Finset V) :=
  Disjoint W U ∧ ∀ u ∈ U, ∀ y ∈ W, D.Adj u y ∨ D.Adj y u

noncomputable def active (D : Digraph V) (b : Bool) (W : Finset V) :=
  W.filter fun y => ∃ v ∈ W, sign D b y v

omit [Fintype V] in
theorem siteTournament (o : ∀ i j, D.Adj i j → ¬D.Adj j i) (tr : Tour D.Adj U)
    (j : Joined D U W) {v : V} (hv : v ∈ W) : Tour D.Adj (insert v U) := by
  refine ⟨fun _ _ _ _ => o _ _,?_⟩
  intro i hi l hl ne
  rcases mem_insert.mp hi with rfl|m <;> rcases mem_insert.mp hl with rfl|n
  · exact (ne rfl).elim
  · exact (j.2 l n _ hv).symm
  · exact j.2 _ m _ hv
  exact tr.2 _ m _ n ne

theorem forced (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i) (bad : ¬ContainsSubdigraph D T)
    {z a : Fin k} (leaf : Bundle T {z} a b) (j : Joined D U W) (pos : Positive D b U W)
    {v : V} (hv : v ∈ active D b W) (q : Core D T {z} (insert v U) g) :
    g a ∈ U ∧ (∀ y ∈ W, sign D b (g a) y ↔ y = v) ∧ v ∈ g '' ({z}ᶜ : Set (Fin k)) := by
  have use (y) (hy : y ∈ W) (e : sign D b (g a) y) : y ∈ g '' ({z}ᶜ : Set (Fin k)) := by
    by_contra n
    have l := vacant ht leaf bad q {y} (by simpa using n)
    simp [e] at l
  have eq (y) (hy : y ∈ W) (e : sign D b (g a) y) : y = v := by
    obtain ⟨i,h,rfl⟩ := use y hy e
    exact (mem_insert.mp (q.loc i h)).resolve_right (Finset.disjoint_left.mp j.1 hy)
  obtain ⟨_,w,m,s⟩ := mem_filter.mp hv
  have ne : g a ≠ v := by
    intro e
    have l := eq w m (e.symm ▸ s)
    subst w
    cases b <;> exact o _ _ s s
  have gu := (mem_insert.mp (q.loc a leaf.root)).resolve_left ne
  obtain ⟨y,hy,e⟩ := pos (g a) gu
  obtain rfl := eq y hy e
  exact ⟨gu,fun t h => ⟨eq t h,by rintro rfl; exact e⟩,use _ hy e⟩


omit [Fintype V] in
theorem singletonLeaf (f : Family T L p (fun _ => b)) (i : ↥L) :
    Bundle T {i.val} (p i) b := by
  refine ⟨Set.singleton_nonempty _,?_,?_,?_⟩
  · intro e
    exact f.parent i ((show p i = i.val from e).symm ▸ i.property)
  · rintro _ rfl; exact f.only i
  rintro _ rfl; exact f.sense i

theorem siteMatch [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (bad : ¬ContainsSubdigraph D T) {z a : Fin k} (leaf : Bundle T {z} a b)
    (hk : 3 ≤ k) (tr : Tour D.Adj U) (sz : 2*(k-1)-2 ≤ U.card+1)
    (j : Joined D U W) (pos : Positive D b U W) :
    ∃ r : V → V, Set.InjOn r (active D b W) ∧
      ∀ v ∈ active D b W, r v ∈ partials D b U W ∧
        ∀ y ∈ W, sign D b (r v) y ↔ y = v := by
  have get (v) (m : v ∈ active D b W) :
      ∃ u ∈ partials D b U W, ∀ y ∈ W, sign D b u y ↔ y = v := by
    obtain ⟨hv,w,hw,e⟩ := mem_filter.mp m
    have size : 2*(k-({z} : Set (Fin k)).ncard)-2 ≤ (insert v U).card := by
      rw [Set.ncard_singleton,card_insert_of_notMem (Finset.disjoint_left.mp j.1 hv)]
      exact sz
    obtain ⟨g,q⟩ := forestCore ht (by rw [Set.ncard_singleton]; omega)
      size (siteTournament o tr j hv)
    obtain ⟨u,eq,_⟩ := forced ht o bad leaf j pos m q
    refine ⟨g a,mem_filter.mpr ⟨u,w,hw,?_⟩,eq⟩
    intro s
    obtain rfl := (eq w hw).mp s
    cases b <;> exact o _ _ e e
  let r (v : V) := if m : v ∈ active D b W then (get v m).choose else v
  have ok (v) (m : v ∈ active D b W) : r v ∈ partials D b U W ∧
      ∀ y ∈ W, sign D b (r v) y ↔ y = v := by
    rw [show r v = _ from dif_pos m]; exact (get v m).choose_spec
  refine ⟨r,?_,ok⟩
  intro v hv w hw e
  have s := (ok v hv).2 v (mem_filter.mp hv).1
  rw [e] at s
  exact ((ok w hw).2 v (mem_filter.mp hv).1).mp (s.mpr rfl)

theorem costFloor [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (bad : ¬ContainsSubdigraph D T) (f : Family T L p (fun _ => b))
    (pi : Function.Injective p) (two : 2 ≤ L.ncard) (hk : 2 ≤ k-L.ncard)
    (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card) (j : Joined D U W)
    (wide : L.ncard ≤ W.card) (pos : Positive D b U W) :
    (active D b W).card + 2*L.ncard - 3 < mass D b U W := by
  obtain ⟨a,m⟩ := (Set.ncard_pos (s := L)).mp (by omega)
  obtain ⟨r,ri,rs⟩ := siteMatch ht o bad (singletonLeaf f ⟨a,m⟩)
    (by omega) tr (by omega) j pos
  let X := (active D b W).image r
  have eq : X.card = (active D b W).card := card_image_of_injOn ri
  have sub : X ⊆ partials D b U W := by
    intro i h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (rs _ hv).1
  let w (u : V) := if h : u ∈ U then (pos u h).choose else u
  have ok (u) (m : u ∈ X) : w u ∈ W ∧ sign D b u (w u) := by
    have hu := (mem_filter.mp (sub m)).1
    simp only [w,dif_pos hu]
    exact (pos u hu).choose_spec
  have mi : Set.InjOn w X := by
    intro u hu v hv e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    have q := ok _ hu
    have t := ok _ hv
    exact congrArg r ((((rs y hy).2 _ q.1).mp q.2).symm.trans
      (e.trans (((rs z hz).2 _ t.1).mp t.2)))
  have high := matchingReserve ht bad f pi hk tr j.1 wide X sub w mi ok
  have low := partialBound pos
  omega


/- Restore one vertex to any partially placed tree. -/
omit [Fintype V] in
theorem returnOne {i : Fin k} (ht : IsOrientedTree T)
    (q : Core D T (insert i L) H g) (n : x ∉ H)
    (ok : ∀ j ∉ insert i L, (T.Adj i j → D.Adj x (g j)) ∧
      (T.Adj j i → D.Adj (g j) x)) :
    Core D T L (insert x H) (atCentre g i x) := by
  have m (j) (a : j ≠ i) (h : j ∉ L) : j ∉ insert i L := by simp [a,h]
  have diff (j) (a : j ≠ i) (h : j ∉ L) : g j ≠ x :=
    fun e => n (e ▸ q.loc j (m j a h))
  refine ⟨?_,?_,?_⟩
  · intro a ha j hj e
    by_cases p : a = i <;> by_cases r : j = i <;> simp only [atCentre,p,r,if_pos] at e
    · exact p.trans r.symm
    · exact (diff j r hj e.symm).elim
    · exact (diff a p ha e).elim
    exact q.inj (m a p ha) (m j r hj) e
  · intro a ha
    by_cases e : a = i
    · simp [e,atCentre]
    rw [show atCentre g i x a = g a from if_neg e]
    exact mem_insert.mpr (Or.inr (q.loc a (m a e ha)))
  intro a ha j hj e
  by_cases s : a = i
  · subst a
    have d := (shadow ht e).ne.symm
    simpa [atCentre,d] using (ok j (m j d hj)).1 e
  by_cases t : j = i
  · subst j; simpa [atCentre,s] using (ok a (m a s ha)).2 e
  simpa [atCentre,s,t] using q.arcs a (m a s ha) j (m j t hj) e

/-- The two senses on a pendant path may be chosen independently. -/
theorem tailBarrier [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (bad : ¬ContainsSubdigraph D T) {z a j : Fin k} {d : Bool} (leaf : Bundle T {z} a b)
    (stem : sign T d j a) (outside : j ∉ ({a,z} : Set (Fin k)))
    (shape : ∀ u, (fromRel T.Adj).Adj a u → u = z ∨ u = j)
    (hk : 4 ≤ k) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card) (out : Disjoint W U) :
    2 ≤ (trapped D d U (active D b W) ∅).card := by
  by_contra! small
  let R := trapped D d U (active D b W) ∅
  have ne : a ≠ z := fun e => leaf.root e
  have size : ({a,z} : Set (Fin k)).ncard = 2 := by simp [ne]
  have budget : 2*(k-({a,z} : Set (Fin k)).ncard)-2 + R.card ≤ U.card := by
    change R.card < 2 at small
    omega
  obtain ⟨g,c⟩ := reservedCore ht (by omega) tr (filter_subset _ _) budget
  obtain ⟨u,n⟩ := mem_sdiff.mp (c.loc j outside)
  obtain ⟨x,hx,v⟩ : ∃ x ∈ active D b W, sign D d (g j) x := by
    by_contra! h
    exact n (mem_filter.mpr ⟨u,fun y m e => (h y m e).elim⟩)
  obtain ⟨m,y,hy,e⟩ := mem_filter.mp hx
  have avoid (w) (hw : w ∈ W) : w ∉ U \ R :=
    fun t => Finset.disjoint_left.mp out hw (mem_sdiff.mp t).1
  have q : Core D T {z} (insert x (U \ R)) (atCentre g a x) := by
    apply returnOne ht c (avoid x m)
    intro i hi
    have r (t : (fromRel T.Adj).Adj a i) : i = j :=
      (shape i t).resolve_left (fun eq => hi (Set.mem_insert_of_mem _ eq))
    constructor
    · intro t
      obtain rfl := r (shadow ht t)
      exact ((signIff ht stem).mp v).1 t
    intro t
    obtain rfl := r (shadow ht t).symm
    exact ((signIff ht stem).mp v).2 t
  have nxy : y ≠ x := by rintro rfl; cases b <;> exact o _ _ e e
  have l := vacant ht leaf bad q {y} (by
    intro t h
    obtain rfl := mem_singleton.mp h
    rintro ⟨i,hi,rfl⟩
    exact avoid _ hy ((mem_insert.mp (q.loc i hi)).resolve_left nxy))
  simp [atCentre,e] at l


section LowCost
variable {z a r : Fin k} {Y : Finset V}

/-- If all but one possible substitutions of a dummy site fail, each
unitary exterior image can account for just one of them. -/
def ghost (D : Digraph V) (c : V) (Y : Finset V) : Digraph V :=
  ⟨fun i j => if i = c then j ≠ c ∧ j ∉ Y else if j = c then i ∈ Y else D.Adj i j⟩

omit [Fintype V] in
theorem ghostTour (tr : Tour D.Adj U) {c : V} (n : c ∉ U) (Y : Finset V) :
    Tour (ghost D c Y).Adj (insert c U) := by
  constructor <;> intro i hi j hj <;>
    rcases mem_insert.mp hi with rfl|m <;> rcases mem_insert.mp hj with rfl|u
  · simp [ghost]
  · have e : j ≠ i := by rintro rfl; contradiction
    simp [ghost,e]
  · have e : i ≠ j := by rintro rfl; contradiction
    simp [ghost,e]
  · have e : i ≠ c := by rintro rfl; contradiction
    have q : j ≠ c := by rintro rfl; contradiction
    simpa [ghost,e,q] using tr.1 i m j u
  · simp
  · have e : j ≠ i := by rintro rfl; contradiction
    simp [ghost,e]; tauto
  · have e : i ≠ j := by rintro rfl; contradiction
    simp [ghost,e]; tauto
  · have e : i ≠ c := by rintro rfl; contradiction
    have q : j ≠ c := by rintro rfl; contradiction
    simpa [ghost,e,q] using tr.2 i m j u

noncomputable def children (T : Digraph (Fin k)) (z i : Fin k) :=
  ((univ : Finset (Fin k)).erase z).filter (T.Adj i)

omit [Fintype V] in
theorem sinkBudget (ht : IsOrientedTree T) (n : r ≠ z) :
    (children T z r).card ≤
      (((univ : Finset (Fin k)).erase z).filter (fun i => children T z i = ∅)).card := by
  let R := (univ : Finset (Fin k)).erase z
  let E := R.sigma (children T z)
  have hr : r ∈ R := mem_erase.mpr ⟨n,mem_univ _⟩
  have upper : E.card + 1 ≤ R.card := by
    apply forestBound ht id Function.injective_id R ⟨r,hr⟩ E Sigma.fst Sigma.snd
    · intro e h
      obtain ⟨a,m⟩ := mem_sigma.mp h
      obtain ⟨l,f⟩ := mem_filter.mp m
      exact ⟨a,l,Or.inl ⟨_,_,f,rfl,rfl⟩⟩
    rintro ⟨i,j⟩ h ⟨u,v⟩ m (⟨a,d⟩|⟨a,d⟩)
    · change i = u at a
      change j = v at d
      rw [a,d]
    change i = v at a
    change j = u at d
    subst u; subst v
    exact (ht.1 i j (mem_filter.mp (mem_sigma.mp h).2).2
      (mem_filter.mp (mem_sigma.mp m).2).2).elim
  have lower : ∀ i ∈ R, (if i = r then (children T z r).card else 0) +
      (if children T z i = ∅ then 0 else 1) ≤ (children T z i).card + (if i = r then 1 else 0) := by
    intro i _
    by_cases h : i = r
    · subst i; split_ifs <;> omega
    have ne : children T z i ≠ ∅ → 0 < (children T z i).card :=
      fun n => card_pos.mpr (nonempty_iff_ne_empty.mpr n)
    by_cases u : children T z i = ∅
    · simp [h,u]
    have p := ne u
    split_ifs; omega
  have total := sum_le_sum lower
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos hr,if_pos hr] at total
  have ident : (∑ i ∈ R, if children T z i = ∅ then 0 else 1) =
      (R.filter (fun i => ¬children T z i = ∅)).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _; split_ifs <;> simp_all
  rw [ident] at total
  have sum : E.card = _ := card_sigma R (children T z)
  have size := card_filter_add_card_filter_not (s := R) (fun i => children T z i = ∅)
  change _ ≤ (R.filter _).card
  omega


theorem highRole [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} a true)
    (hk : 3 ≤ k) (tr : Tour D.Adj U) (sz : 2*(k-1)-2 ≤ U.card+1)
    (j : Joined D U W) (pos : Positive D true U W)
    (sub : X ⊆ active D true W) (many : 2 ≤ X.card)
    (complete : ∀ u ∈ Y, ∀ v ∈ X, D.Adj u v)
    (thin : ∀ u ∈ U, u ∉ Y → ∀ v ∈ X, ∀ w ∈ X, D.Adj u v → D.Adj u w → v = w) :
    ∃ r ≠ z, X.card ≤ (children T z r).card + 1 := by
  have activeOut (i) (hi : i ∈ X) : i ∉ U :=
    Finset.disjoint_left.mp j.1 (mem_filter.mp (sub hi)).1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < X.card by omega)
  have size : 2*(k-({z} : Set (Fin k)).ncard)-2 ≤ (insert c U).card := by
    rw [Set.ncard_singleton,card_insert_of_notMem (activeOut _ hc)]
    exact sz
  obtain ⟨g,q⟩ := forestCore ht (by rw [Set.ncard_singleton]; omega) size
    (ghostTour tr (activeOut _ hc) Y)
  have loc (i) (hi : i ≠ z) (e : g i ≠ c) : g i ∈ U :=
    (mem_insert.mp (q.loc i hi)).resolve_left e
  let t := if h : g a ∈ U then (pos _ h).choose else c
  have block (v) (hv : v ∈ X.erase t) :
      ∃ i ≠ z, g i ∈ U ∧ g i ∉ Y ∧ D.Adj (g i) v ∧ ∃ r ≠ z, g r = c ∧ T.Adj r i := by
    obtain ⟨nt,vx⟩ := mem_erase.mp hv
    by_contra! no
    let l (i) := if g i = c then v else g i
    have n := activeOut v vx
    have actual : Core D T {z} (insert v U) l := by
      refine ⟨?_,?_,?_⟩
      · intro i hi u hu h
        apply q.inj hi hu
        by_cases e : g i = c <;> by_cases f : g u = c <;> simp [l,e,f] at h
        · exact e.trans f.symm
        · exact (n (h.symm ▸ loc u hu f)).elim
        · exact (n (h ▸ loc i hi e)).elim
        exact h
      · intro i hi
        by_cases e : g i = c
        · simp [l,e]
        rw [show l i = g i from if_neg e]
        exact mem_insert.mpr (Or.inr (loc i hi e))
      intro i hi u hu e
      have edge := q.arcs i hi u hu e
      by_cases f : g i = c
      · simp [ghost,f] at edge
        have m := loc u hu edge.1
        have a' := j.2 _ m v (mem_filter.mp (sub vx)).1
        have b' : ¬D.Adj (g u) v := fun y => no u hu m edge.2 y i hi f e
        simpa [l,f,edge.1] using (a'.resolve_left b')
      by_cases h : g u = c
      · simp [ghost,f,h] at edge
        simpa [l,f,h] using complete _ edge _ vx
      simpa [l,f,h] using (show D.Adj (g i) (g u) by simpa [ghost,f,h] using edge)
    obtain ⟨u,p,_⟩ := forced ht o bad leaf j pos (sub vx) actual
    have d : g a ≠ c := by intro e; simp [l,e,n] at u
    have eql : l a = g a := if_neg d
    rw [eql] at u p
    have k' := (pos _ u).choose_spec
    exact nt (by unfold t; rw [dif_pos u]; exact ((p _ k'.1).mp k'.2).symm)
  have ns : X.card ≤ (X.erase t).card + 1 := by
    by_cases m : t ∈ X
    · rw [card_erase_of_mem m]; omega
    rw [erase_eq_of_notMem m]; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (X.erase t).card by omega)
  obtain ⟨_,_,_,_,_,r,n,e,_⟩ := block _ hv
  refine ⟨r,n,ns.trans (Nat.add_le_add_right ?_ _)⟩
  let b (w : V) := if m : w ∈ X.erase t then (block w m).choose else z
  have data (w) (m : w ∈ X.erase t) : b w ∈ children T z r ∧
      g (b w) ∈ U ∧ g (b w) ∉ Y ∧ D.Adj (g (b w)) w := by
    simp only [b,dif_pos m]
    obtain ⟨nz,u,h,a',r',n',e',y⟩ := (block w m).choose_spec
    obtain rfl := q.inj (show r ∈ ({z}ᶜ : Set (Fin k)) from n)
      (show r' ∈ ({z}ᶜ : Set (Fin k)) from n') (e.trans e'.symm)
    exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,y⟩,u,h,a'⟩
  apply card_le_card_of_injOn b (fun w m => (data w m).1)
  intro i hi w hw h
  obtain ⟨_,u,m,y⟩ := data i hi
  exact thin _ u m _ (mem_erase.mp hi).2 _ (mem_erase.mp hw).2 y
    (by rw [h]; exact (data _ hw).2.2.2)


omit [Fintype V] in
theorem edgeMap (o : ∀ i j, D.Adj i j → ¬D.Adj j i) {K : Finset (Fin k)}
    (nz : a ≠ z) (m : z ∈ K) (size : K.card = X.card)
    (arc : ∃ v ∈ X, ∃ w ∈ X, D.Adj v w) :
    ∃ h : ↥K ≃ ↥X, ∀ i j : ↥K, i.val = a → j.val = z → D.Adj (h i) (h j) := by
  obtain ⟨v,hv,w,hw,e⟩ := arc
  let f : ↥K ≃ ↥X := Fintype.equivOfCardEq (by simpa using size)
  let t : ↥K := ⟨z,m⟩
  let u : ↥X := ⟨v,hv⟩
  let y : ↥X := ⟨w,hw⟩
  let l := f.trans (Equiv.swap (f t) y)
  have ly : l t = y := Equiv.swap_apply_left _ _
  by_cases h : a ∈ K
  · let r : ↥K := ⟨a,h⟩
    refine ⟨l.trans (Equiv.swap (l r) u),?_⟩
    intro i j p q
    have ir : i = r := Subtype.ext p
    have jt : j = t := Subtype.ext q
    have n : l t ≠ l r := fun g => nz (congrArg Subtype.val (l.injective g)).symm
    have d : l t ≠ u := by
      rw [ly]
      intro d
      have wv : w = v := congrArg Subtype.val d
      exact o _ _ e (by rw [wv] at e ⊢; exact e)
    rw [ir,jt]
    change D.Adj (Equiv.swap (l r) u (l r)).val (Equiv.swap (l r) u (l t)).val
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne n d,ly]
    exact e
  exact ⟨f,fun i _ u _ => (h (u ▸ i.property)).elim⟩

omit [Fintype V] in
theorem terminal [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (leaf : Bundle T {z} a true) (tr : Tour D.Adj Y)
    (dis : Disjoint X Y) (complete : ∀ u ∈ Y, ∀ v ∈ X, D.Adj u v)
    (arc : ∃ v ∈ X, ∃ w ∈ X, D.Adj v w) (size : 2*(k-X.card)-2 ≤ Y.card)
    (ne : Y.Nonempty) (high : ∃ r ≠ z, X.card ≤ (children T z r).card+1) :
    ContainsSubdigraph D T := by
  obtain ⟨r,n,h⟩ := high
  have m : 2 ≤ X.card := by
    obtain ⟨v,u,w,t,e⟩ := arc
    have neq : v ≠ w := by rintro rfl; exact o _ _ e e
    have s : ({v,w} : Finset V) ⊆ X := insert_subset u (singleton_subset_iff.mpr t)
    simpa [neq] using card_le_card s
  obtain ⟨S,inc,sc⟩ := exists_subset_card_eq
    (show X.card - 1 ≤ _ from (Nat.sub_le_iff_le_add.mpr h).trans (sinkBudget ht n))
  have zz : z ∉ S := fun e => (mem_erase.mp (mem_filter.mp (inc e)).1).1 rfl
  have rr : r ∉ S := by
    intro e
    rw [(mem_filter.mp (inc e)).2,card_empty] at h; omega
  let K := insert z S
  have kc : K.card = X.card := by unfold K; rw [card_insert_of_notMem zz]; omega
  have ks : (↑K : Set (Fin k)).ncard = X.card := (Set.ncard_coe_finset K).trans kc
  have small : X.card < k := by
    have sub : K ⊂ (univ : Finset (Fin k)) :=
      ⟨subset_univ _,fun s => (mem_insert.mp (s (mem_univ r))).elim n rr⟩
    simpa [kc] using card_lt_card sub
  have get : ∃ g, Core D T (↑K) Y g := by
    by_cases p : 2 ≤ k-(↑K : Set (Fin k)).ncard
    · exact forestCore ht p (by rw [ks]; exact size) tr
    apply coreFrom ht (by omega)
    rw [show k - (↑K : Set (Fin k)).ncard = 1 by omega]
    exact BurrP1.universal_one D _ ne
  obtain ⟨f,q⟩ := get
  have za : z ≠ a := fun e => leaf.root e.symm
  have only (i) (hi : i ∈ K) (j) (e : T.Adj i j) : i = a ∧ j = z := by
    have eq : j = z := by
      rcases mem_insert.mp hi with rfl|m
      · have ja := (leaf.leaf i rfl j).mp (shadow ht e)
        subst j; exact (ht.1 _ _ e (leaf.sense i rfl)).elim
      by_contra nz
      have t : j ∈ children T z i := mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,e⟩
      rw [(mem_filter.mp (inc m)).2] at t
      exact notMem_empty _ t
    subst j; exact ⟨(leaf.leaf z rfl i).mp (shadow ht e).symm,rfl⟩
  obtain ⟨l,ok⟩ := edgeMap o za.symm (show z ∈ K from mem_insert_self ..) kc arc
  let v (i : Fin k) := if p : i ∈ K then (l ⟨i,p⟩).val else f i
  have diff (i) (hi : i ∈ K) (j) (hj : j ∉ K) : v i ≠ v j := by
    intro e
    rw [show v i = _ from dif_pos hi,show v j = _ from dif_neg hj] at e
    exact Finset.disjoint_left.mp dis (l ⟨i,hi⟩).property (e.symm ▸ q.loc j hj)
  refine ⟨v,?_,?_⟩
  · intro i j e
    by_cases hi : i ∈ K <;> by_cases hj : j ∈ K
    · simp only [v,dif_pos hi,dif_pos hj] at e
      exact congrArg Subtype.val (l.injective (Subtype.ext e))
    · exact (diff i hi j hj e).elim
    · exact (diff j hj i hi e.symm).elim
    simp only [v,dif_neg hi,dif_neg hj] at e
    exact q.inj hi hj e
  intro i j e
  by_cases hi : i ∈ K <;> by_cases hj : j ∈ K <;> simp only [v,hi,hj,dif_pos]
  · exact ok _ _ (only _ hi _ e).1 (only _ hi _ e).2
  · exact (hj ((only i hi j e).2.symm ▸ (show z ∈ K from mem_insert_self ..))).elim
  · exact complete _ (q.loc i hi) _ (l ⟨j,hj⟩).property
  exact q.arcs i hi j hj e


omit [Fintype V] in
theorem insideArc (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (ac : active D true W = W) (s : X ⊆ W) (q : X.Nonempty) (m : W.card ≤ X.card+1) :
    ∃ v ∈ X, ∃ w ∈ X, D.Adj v w := by
  have get (u) (h : u ∈ W) : ∃ v ∈ W, D.Adj u v :=
    (mem_filter.mp (show u ∈ active D true W by rw [ac]; exact h)).2
  have eq (u v) (hu : u ∈ W) (hv : v ∈ W) (p : u ∉ X) (d : v ∉ X) : u = v := by
    by_contra ne
    have l : ({u,v} : Finset V) ⊆ W \ X :=
      insert_subset (mem_sdiff.mpr ⟨hu,p⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,d⟩))
    have b : 2 ≤ (W \ X).card := by simpa [ne] using card_le_card l
    have t := card_sdiff_add_card_eq_card s
    omega
  obtain ⟨i,hi⟩ := q
  obtain ⟨u,hu,e⟩ := get i (s hi)
  by_cases a : u ∈ X
  · exact ⟨i,hi,u,a,e⟩
  obtain ⟨v,hv,f⟩ := get u hu
  have n : v ∈ X := by
    by_contra l
    obtain rfl := eq u v hu hv a l
    exact o _ _ f f
  obtain ⟨w,hw,g⟩ := get v hv
  refine ⟨v,n,w,?_,g⟩
  by_contra t
  obtain rfl := eq u w hu hw a t
  exact o _ _ f g

theorem thinLift [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (leaf : Bundle T {z} a true) (hk : 3 ≤ k) (tr : Tour D.Adj U)
    (sz : 2*(k-1)-2 ≤ U.card+1) (j : Joined D U W) (pos : Positive D true U W)
    (sub : X ⊆ active D true W) (many : 2 ≤ X.card) (small : Y ⊆ U)
    (complete : ∀ u ∈ Y, ∀ v ∈ X, D.Adj u v)
    (thin : ∀ u ∈ U, u ∉ Y → ∀ v ∈ X, ∀ w ∈ X, D.Adj u v → D.Adj u w → v = w)
    (arc : ∃ v ∈ X, ∃ w ∈ X, D.Adj v w) (size : 2*(k-X.card)-2 ≤ Y.card)
    (ne : Y.Nonempty) : ContainsSubdigraph D T := by
  by_contra bad
  have high := highRole ht o bad leaf hk tr sz j pos sub many complete thin
  exact bad (terminal ht o leaf (restrictTour tr small)
    (j.1.mono (sub.trans (filter_subset _ _)) small) complete arc size ne high)

omit [Fintype V] in
theorem unitMass (pos : Positive D b U W) (eq : (partials D b U W).card = mass D b U W)
    {u : V} (h : u ∈ partials D b U W) :
    min (degree (sign D b) W u) (W.card - degree (sign D b) W u) = 1 := by
  let p (v : V) := ∃ y ∈ W, ¬sign D b v y
  have e (v) (m : v ∈ U) : (if p v then 1 else 0) ≤
      min (degree (sign D b) W v) (W.card - degree (sign D b) W v) := by
    have q := partialBound (D := D) (b := b) (U := {v}) (W := W)
      (by intro i hi; obtain rfl := mem_singleton.mp hi; exact pos _ m)
    unfold partials mass at q
    rw [card_filter,sum_singleton,sum_singleton] at q
    exact q
  unfold partials mass at eq
  rw [card_filter] at eq
  have r := (sum_eq_sum_iff_of_le e).mp eq u (mem_filter.mp h).1
  rw [if_pos (show p u from (mem_filter.mp h).2)] at r
  exact r.symm

theorem six [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (leaf : Bundle T {z} a true) (hk : 6 ≤ k) (tr : Tour D.Adj U)
    (sz : 2*k-5 ≤ U.card) (j : Joined D U W) (pos : Positive D true U W)
    (wc : W.card = 5) (ac : active D true W = W) (low : mass D true U W ≤ 6) :
    ContainsSubdigraph D T := by
  by_contra bad
  have size : 2*(k-1)-2 ≤ U.card+1 := by omega
  obtain ⟨f,fi,fp⟩ := siteMatch ht o bad leaf (by omega) tr size j pos
  rw [ac] at fi fp
  let K := W.image f
  let Q := partials D true U W
  have k5 : K.card = 5 := (card_image_of_injOn fi).trans wc
  have s : K ⊆ Q := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (fp _ hv).1
  have q : Q ⊆ U := filter_subset _ _
  have small : Q.card ≤ mass D true U W := partialBound pos
  have nk : ∀ u ∈ K, ∀ v ∈ W, ∀ w ∈ W, D.Adj u v → D.Adj u w → v = w := by
    intro i hi v hv w hw a' d
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (((fp y hy).2 v hv).mp a').trans (((fp y hy).2 w hw).mp d).symm
  have full (i) (hi : i ∈ U \ Q) (v) (hv : v ∈ W) : D.Adj i v := by
    by_contra n
    obtain ⟨u,m⟩ := mem_sdiff.mp hi
    exact m (mem_filter.mpr ⟨u,v,hv,n⟩)
  have rest := card_sdiff_add_card_eq_card q
  have ne := card_pos.mp (show 0 < (U \ Q).card by omega)
  by_cases n : ∀ u ∈ Q, ∀ v ∈ W, ∀ w ∈ W, D.Adj u v → D.Adj u w → v = w
  · refine bad (thinLift ht o leaf (by omega) tr size j pos (X := W) (by rw [ac])
      (by omega) sdiff_subset full ?_ (insideArc o ac (Subset.refl _) (card_pos.mp (by omega))
        (by omega)) (by omega) ne)
    exact fun u hu no => n u (by by_contra p; exact no (mem_sdiff.mpr ⟨hu,p⟩))
  push Not at n
  obtain ⟨u,m,v,hv,w,hw,e,l,d⟩ := n
  have out : u ∉ K := fun h => d (nk u h v hv w hw e l)
  have kt : insert u K ⊆ Q := insert_subset m s
  have step := card_le_card kt
  rw [card_insert_of_notMem out] at step
  have all := eq_of_subset_of_card_le kt (by rw [card_insert_of_notMem out];omega)
  have u1 := unitMass pos (show Q.card = _ by omega) m
  let X := W.filter (D.Adj u)
  have h : 2 ≤ X.card := by
    have r : ({v,w} : Finset V) ⊆ X := insert_subset (mem_filter.mpr ⟨hv,e⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,l⟩))
    simpa [d] using card_le_card r
  change min X.card (W.card - X.card) = 1 at u1
  have sx : X ⊆ W := filter_subset _ _
  have ys : U \ K ⊆ U := sdiff_subset
  have y : (U \ K).card + K.card = U.card := card_sdiff_add_card_eq_card (s.trans q)
  refine bad (thinLift ht o leaf (by omega) tr size j pos (X := X) (by rw [ac]; exact sx)
    h ys ?_ ?_ (insideArc o ac sx (card_pos.mp (by omega)) (by omega))
    (by omega) (card_pos.mp (by omega)))
  · intro i hi j' hj
    by_cases p : i = u
    · subst i; exact (mem_filter.mp hj).2
    apply full _ _ _ (sx hj)
    obtain ⟨b,r⟩ := mem_sdiff.mp hi
    rw [← all]
    exact mem_sdiff.mpr ⟨b,fun t => r ((mem_insert.mp t).resolve_left p)⟩
  intro i hi p j' hj k' hk'
  exact nk i (by by_contra n; exact p (mem_sdiff.mpr ⟨hi,n⟩)) j' (sx hj) k' (sx hk')


end LowCost

/-- Reversing both signs only changes how the local test is read. -/
def turned (D : Digraph V) (b : Bool) : Digraph V := ⟨sign D b⟩

omit [Fintype V] in
theorem sameShadow (D : Digraph V) (b : Bool) :
    fromRel (turned D b).Adj = fromRel D.Adj := by
  ext i j
  cases b <;> simp [turned,fromRel_adj,sign,or_comm]

omit [Fintype V] in
theorem turnedAsym (o : ∀ i j, D.Adj i j → ¬D.Adj j i) (b : Bool) :
    ∀ i j, (turned D b).Adj i j → ¬ (turned D b).Adj j i := by
  cases b
  · exact fun i j => o j i
  exact o

theorem bothSix [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    {z a : Fin k} (leaf : Bundle T {z} a b) (hk : 6 ≤ k) (tr : Tour D.Adj U)
    (sz : 2*k-5 ≤ U.card) (j : Joined D U W) (pos : Positive D b U W)
    (wc : W.card = 5) (ac : active D b W = W) (low : mass D b U W ≤ 6) :
    ContainsSubdigraph D T := by
  have ht' : IsOrientedTree (turned T b) :=
    ⟨turnedAsym ht.1 b,by rw [sameShadow]; exact ht.2⟩
  have f : Bundle (turned T b) {z} a true :=
    ⟨leaf.ne,leaf.root,by rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  have joined : Joined (turned D b) U W := by
    refine ⟨j.1,?_⟩
    intro u hu v hv
    cases b
    · exact (j.2 u hu v hv).symm
    exact j.2 u hu v hv
  obtain ⟨g,gi,ge⟩ := six ht' (turnedAsym o b) f hk (reverseTour tr b) sz joined pos wc ac low
  refine ⟨g,gi,?_⟩
  cases b
  · exact fun i j => ge j i
  exact ge

def Windows (D : Digraph V) (T : Digraph (Fin k)) :=
  ∀ U W : Finset V, Tour D.Adj U → Joined D U W → 2*k-5 ≤ U.card →
    ∀ b, Positive D b U W →
      (∀ z a, Bundle T {z} a b → 6 ≤ k → W.card = 5 → active D b W = W →
        6 < mass D b U W) ∧
      (∀ (L : Set (Fin k)) (p : ↥L → Fin k), Family T L p (fun _ => b) →
        Function.Injective p → 2 ≤ L.ncard → 2 ≤ k-L.ncard → L.ncard ≤ W.card →
        (active D b W).card + 2*L.ncard - 3 < mass D b U W)

theorem windows [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (bad : ¬ContainsSubdigraph D T) : Windows D T := by
  intro U W tr j sz b pos
  refine ⟨fun _ _ e k' wc ac =>
    lt_of_not_ge (fun l => bad (bothSix ht o e k' tr sz j pos wc ac l)),?_⟩
  intro L p f pi two hk wide
  exact costFloor ht o bad f pi two hk tr sz j wide pos

def Forks (D : Digraph V) (T : Digraph (Fin k)) :=
  ∀ (z a j : Fin k) (b d : Bool), Bundle T {z} a b →
    sign T d j a → j ∉ ({a,z} : Set (Fin k)) →
    (∀ u, (fromRel T.Adj).Adj a u → u = z ∨ u = j) →
    4 ≤ k → ∀ U W : Finset V, Tour D.Adj U → 2*k-5 ≤ U.card → Disjoint W U →
      2 ≤ (trapped D d U (active D b W) ∅).card

def Stars (D : Digraph V) (T : Digraph (Fin k)) :=
  ∀ g : Fin k → V, ∀ c, Tests D T g c



end BurrGA.Gama
namespace BurrGA.Delta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U X Y : Finset V} {C : Fin 5 → V} {z p : Fin k}

noncomputable def sites (D : Digraph V) (C : Fin 5 → V) (u : V) :=
  univ.filter (fun i => D.Adj u (C i))

noncomputable def zeroes (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :=
  U.filter (fun u => down D C u = 0)

noncomputable def low (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :=
  U.filter (fun u => 0 < down D C u ∧ down D C u ≤ 2)

noncomputable def full (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :=
  U.filter (fun u => down D C u = 5)

noncomputable def top (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :=
  U.filter (fun u => 3 ≤ down D C u)

noncomputable def bill (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :=
  ∑ u ∈ U, defects D C u

theorem siteCard (D : Digraph V) (C : Fin 5 → V) (u : V) :
    (sites D C u).card = down D C u := rfl

theorem memSites (D : Digraph V) (C : Fin 5 → V) (u : V) (i : Fin 5) :
    i ∈ sites D C u ↔ D.Adj u (C i) := by simp [sites]

theorem downCap (D : Digraph V) (C : Fin 5 → V) (u : V) : down D C u ≤ 5 := by
  simpa [down] using (card_filter_le (univ : Finset (Fin 5)) (fun i => D.Adj u (C i)))

theorem siteFull {u : V} (m : u ∈ full D C U) (i : Fin 5) : D.Adj u (C i) := by
  have h := (mem_filter.mp m).2
  apply (memSites ..).mp
  rw [eq_of_subset_of_card_le (subset_univ (sites D C u))
    (by rw [card_univ,Fintype.card_fin,siteCard,h])]
  exact mem_univ _

theorem topCount (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    (top D C U).card + (low D C U).card + (zeroes D C U).card = U.card := by
  unfold top low zeroes
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  suffices (∑ u ∈ U, ((if 3 ≤ down D C u then 1 else 0) +
      (if 0 < down D C u ∧ down D C u ≤ 2 then 1 else 0) +
      (if down D C u = 0 then 1 else 0))) = ∑ _u ∈ U, (1 : ℕ) by simpa using this
  apply sum_congr rfl
  intro u _; split_ifs <;> omega

theorem fullCount (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    U.card ≤ (full D C U).card + bill D C U + (zeroes D C U).card := by
  unfold full bill zeroes defects
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  nth_rw 1 [show U.card = ∑ _u ∈ U, (1 : ℕ) by simp]
  apply sum_le_sum
  intro u _
  have := downCap D C u
  split_ifs <;> omega

theorem massEq (r : Ring D U C) : mass D true U (univ.image C) = bill D C U := by
  have size : (univ.image C).card = 5 := by rw [card_image_of_injective _ r.inj];simp
  unfold mass bill
  apply sum_congr rfl
  intro u _
  have eq : Beta.degree (sign D true) (univ.image C) u = down D C u := by
    unfold Beta.degree
    rw [filter_image, card_image_of_injective _ r.inj]
    rfl
  rw [size,eq]; rfl

theorem billEq (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    bill D C U = ∑ u : ↥U, defects D C u := sum_subtype U (fun _ => Iff.rfl) _

noncomputable def pair (C : Fin 5 → V) (U : Finset V) (i : Fin 5) := insert (C i) (insert (C (i+1)) U)

noncomputable def cov (D : Digraph V) (C : Fin 5 → V) (U : Finset V) (i : Fin 5) :=
  (low D C U).filter (fun u => sites D C u ⊆ {i,i+1})

noncomputable def first (D : Digraph V) (C : Fin 5 → V) (U : Finset V) (i : Fin 5) :=
  (cov D C U i).filter (fun u => D.Adj u (C i))

theorem distinctSites (i : Fin 5) : i ≠ i+1 ∧ i+1+1 ≠ i ∧ i+1+1 ≠ i+1 := by
  revert i; decide

theorem pairInfo (r : Ring D U C) (tr : Tour D.Adj U)
    (o : ∀ u v, D.Adj u v → ¬ D.Adj v u) (i : Fin 5) :
    Tour D.Adj (pair C U i) ∧ (pair C U i).card = U.card + 2 := by
  have ne := r.inj.ne (distinctSites i).1
  have t : Tour D.Adj (insert (C (i+1)) U) := Gama.siteTournament o tr
    (W := {C (i+1)}) ⟨Finset.disjoint_left.mpr (by
      intro u h; obtain rfl := mem_singleton.mp h; exact r.out _),by
      intro u m v h; obtain rfl := mem_singleton.mp h; exact r.join u m _⟩ (mem_singleton_self _)
  have out : C i ∉ insert (C (i+1)) U := by simp [ne,r.out]
  unfold pair
  refine ⟨Gama.siteTournament o t (W := {C i}) ⟨?_,?_⟩ (mem_singleton_self _),?_⟩
  · exact Finset.disjoint_left.mpr (by intro x h; obtain rfl := mem_singleton.mp h; exact out)
  · intro u m v h
    obtain rfl := mem_singleton.mp h
    rcases mem_insert.mp m with e|e
    · rw [e]; exact Or.inr (r.arc _)
    exact r.join u e _
  rw [card_insert_of_notMem out,card_insert_of_notMem (r.out _)]

variable [Fintype V]

theorem visible (ht : IsOrientedTree T)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true)
    (r : Ring D U C) (i : Fin 5) :
    parents D T {z} p (pair C U i) ⊆ insert (C i) (zeroes D C U ∪ cov D C U i) := by
  intro u h
  obtain ⟨m,g,q,rfl⟩ := mem_filter.mp h
  have lock (y) (e : D.Adj (g p) y) : y ∈ pair C U i := by
    by_contra n
    have a := vacant ht leaf bad q {y} (by
      intro w m; obtain rfl := mem_singleton.mp m
      rintro ⟨a,h,rfl⟩; exact n (q.loc a h))
    simp [sign,e] at a
  rcases mem_insert.mp m with a|a
  · exact mem_insert.mpr (Or.inl a)
  rcases mem_insert.mp a with e|t
  · have v := lock (C (i+1+1)) (by rw [e];exact r.arc _)
    have n := distinctSites i
    simp [pair,r.inj.ne n.2.1,r.inj.ne n.2.2,r.out] at v
  have sub : sites D C (g p) ⊆ {i,i+1} := by
    intro a h
    have l := lock _ ((memSites ..).mp h)
    simp [pair,r.inj.eq_iff,r.out] at l
    simpa using l
  apply mem_insert.mpr
  right
  by_cases e : down D C (g p) = 0
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨t,e⟩))
  have l := card_le_card sub
  rw [siteCard] at l
  have h : ({i,i+1} : Finset (Fin 5)).card = 2 := by simp [(distinctSites i).1]
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨t,by omega,by omega⟩,sub⟩))


theorem parentArc [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T)
    (leaf : Bundle T {z} p true) (hk : 3 ≤ k) (tr : Tour D.Adj X) (size : X.card = 2*k-3)
    (u : V) (hu : u ∈ X) : ∃ v ∈ parents D T {z} p X, D.Adj u v := by
  have q := parentCondition ht bad _ _ _ leaf
    (by rw [Set.ncard_singleton]; omega) X size tr
  obtain ⟨v,m,n,l⟩ := q.1 {u} (singleton_subset_iff.mpr hu) (by simp)
  have d := (tr.2 u hu v (mem_filter.mp m).1
    (fun h => n (mem_singleton.mpr h.symm)))
  refine ⟨v,m,d.resolve_right ?_⟩
  intro e
  rw [Set.ncard_singleton] at l
  exact (not_le_of_gt l) (card_pos.mpr
    ⟨u,mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_singleton_self _)),e⟩⟩)

omit [Fintype V] in
theorem three (o : ∀ u v, D.Adj u v → ¬D.Adj v u) (ne : X.Nonempty)
    (h : ∀ u ∈ X, ∃ v ∈ X, D.Adj u v) : 3 ≤ X.card := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,e⟩ := h a ha
  obtain ⟨c,hc,g⟩ := h b hb
  have ab : a ≠ b := by rintro rfl; exact o _ _ e e
  have bc : b ≠ c := by rintro rfl; exact o _ _ g g
  have ac : a ≠ c := by rintro rfl; exact o _ _ e g
  have sub : ({a,b,c} : Finset V) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  simpa [ab,bc,ac] using card_le_card sub

theorem pairFloor [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (r : Ring D U C) (tr : Tour D.Adj U) (size : U.card = 2*k-5) (i : Fin 5) :
    2 ≤ (zeroes D C U).card + (cov D C U i).card ∧
      ((first D C U i).card = 0 → 3 ≤ (zeroes D C U).card + (cov D C U i).card) := by
  obtain ⟨tour,sz⟩ := pairInfo r tr o i
  have l := (parentCondition ht bad _ _ _ leaf (by rw [Set.ncard_singleton];omega)
    _ (by omega : (pair C U i).card = 2*k-3) tour).2.1
  rw [Set.ncard_singleton] at l
  let A := zeroes D C U ∪ cov D C U i
  have sub : A ⊆ U := union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
  have n : C i ∉ A := fun m => r.out i (sub m)
  have h := l.trans (card_le_card (visible ht bad leaf r i))
  change 2 * 1 + 1 ≤ (insert (C i) A).card at h
  rw [card_insert_of_notMem n] at h
  have a : A.card ≤ _ := card_union_le (zeroes D C U) (cov D C U i)
  refine ⟨by omega,fun b => ?_⟩
  refine le_trans (three o (card_pos.mp (by omega : 0 < A.card)) ?_) a
  intro u m
  obtain ⟨v,vm,e⟩ := parentArc ht bad leaf hk tour (by omega) u
    (mem_insert_of_mem (mem_insert_of_mem (sub m)))
  refine ⟨v,(mem_insert.mp (visible ht bad leaf r i vm)).resolve_left ?_,e⟩
  rintro rfl
  rcases mem_union.mp m with g|g
  · have s : 0 < down D C u := card_pos.mpr ⟨i,(memSites ..).mpr e⟩
    exact (ne_of_gt s) (mem_filter.mp g).2
  exact (not_le_of_gt (card_pos.mpr (show (first D C U i).Nonempty from
    ⟨u,mem_filter.mpr ⟨g,e⟩⟩))) b.le

omit [Fintype V] in
theorem firstCharge (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    ∑ i, (first D C U i).card ≤ (low D C U).card := by
  have e : ∀ i, first D C U i = (low D C U).filter
      (fun u => sites D C u ⊆ {i,i+1} ∧ D.Adj u (C i)) := by
    intro i; simp [first,cov,filter_filter]
  simp_rw [e,card_filter]
  rw [sum_comm]
  apply le_trans (b := ∑ _u ∈ low D C U, (1 : ℕ)) _ (by simp)
  apply sum_le_sum
  intro u _
  rw [← card_filter]
  apply card_le_one.mpr
  intro i mi j mj
  obtain ⟨si,d⟩ := (mem_filter.mp mi).2
  obtain ⟨sj,q⟩ := (mem_filter.mp mj).2
  have a := si ((memSites ..).mpr q)
  have b := sj ((memSites ..).mpr d)
  exact (show ∀ i j : Fin 5, j ∈ ({i,i+1} : Finset (Fin 5)) →
    i ∈ ({j,j+1} : Finset (Fin 5)) → i = j by decide) i j a b

omit [Fintype V] in
theorem pairCharges (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    (∑ i, (cov D C U i).card) + (∑ u ∈ low D C U, down D C u) ≤
      3 * (low D C U).card := by
  unfold cov
  simp_rw [card_filter]
  rw [sum_comm,← sum_add_distrib]
  apply le_trans (b := ∑ _u ∈ low D C U, (3 : ℕ)) _ (by simp [Nat.mul_comm])
  apply sum_le_sum
  intro u m
  obtain ⟨l,h⟩ := (mem_filter.mp m).2
  rw [← card_filter,← siteCard]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (sites D C u).card from l)
  let A := univ.filter (fun i : Fin 5 => sites D C u ⊆ {i,i+1})
  have a : A ⊆ {x,x-1} := by
    intro i hi
    exact (show ∀ i x : Fin 5, x ∈ ({i,i+1} : Finset (Fin 5)) →
      i ∈ ({x,x-1} : Finset (Fin 5)) by decide) _ _ ((mem_filter.mp hi).2 hx)
  have t := card_le_card a
  have g : ({x,x-1} : Finset (Fin 5)).card = 2 := (show ∀ y : Fin 5, ({y,y-1} : Finset (Fin 5)).card = 2 by decide) _
  change A.card + (sites D C u).card ≤ 3
  by_cases d : (sites D C u).card = 1
  · omega
  have e : (sites D C u).card = 2 := by rw [siteCard] at d ⊢;omega
  obtain ⟨r,s,ne,q⟩ := card_eq_two.mp e
  have k' : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    have a := (mem_filter.mp mi).2
    have b := (mem_filter.mp mj).2
    rw [q] at a b
    have eq (i : Fin 5) (m : ({r,s} : Finset (Fin 5)) ⊆ {i,i+1}) :
        ({r,s} : Finset (Fin 5)) = {i,i+1} :=
      eq_of_subset_of_card_le m (by simp [ne,(distinctSites i).1])
    have eq' := (eq i a).symm.trans (eq j b)
    exact (show ∀ i j : Fin 5, ({i,i+1} : Finset (Fin 5)) = {j,j+1} → i = j by decide) i j eq'
  omega

omit [Fintype V] in
theorem fiveFirst (n : Fin 5 → ℕ) (pay : ∀ i, n i = 0 → 2 ≤ n (i+1)) :
    5 ≤ ∑ i, n i := by
  let d (i : Fin 5) : ℕ := if n i = 0 then 1 else 0
  have step (i : Fin 5) : 1 + d i ≤ n (i+1) + d (i+1) := by
    have := pay i; unfold d;split_ifs <;> omega
  have z := sum_le_sum (s := univ) (fun i _ => step i)
  have sh (f : Fin 5 → ℕ) : ∑ i, f (i+1) = ∑ i, f i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  rw [sum_add_distrib,sum_add_distrib,sh,sh] at z
  simpa using z

theorem lowFloor [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (r : Ring D U C) (tr : Tour D.Adj U) (size : U.card = 2*k-5)
    (small : (zeroes D C U).card ≤ 2) :
    3 ≤ (low D C U).card ∧ 5 + (∑ u ∈ low D C U, down D C u) ≤ 3 * (low D C U).card ∧
      ((zeroes D C U).card ≤ 1 → 5 ≤ (low D C U).card) := by
  have f := pairFloor ht o bad leaf hk r tr size
  have a (i) (_ : i ∈ (univ : Finset (Fin 5))) : 1 ≤ (cov D C U i).card := by
    have n := f i
    by_contra! m
    have z := card_le_card (show first D C U i ⊆ cov D C U i from filter_subset _ _)
    have := n.2 (by omega)
    omega
  have y : 5 ≤ ∑ i, (cov D C U i).card := by simpa using sum_le_sum a
  have l := pairCharges D C U
  have t : (low D C U).card ≤ ∑ u ∈ low D C U, down D C u := by
    simpa using (sum_le_sum (s := low D C U)
      (fun u h => (show 1 ≤ down D C u from (mem_filter.mp h).2.1)))
  refine ⟨by omega,by omega,?_⟩
  intro q
  apply le_trans _ (firstCharge D C U)
  apply fiveFirst
  intro i n
  have m := (f i).2 n
  have inc : cov D C U i ⊆ first D C U (i+1) := by
    intro u hu
    obtain ⟨a,s⟩ := mem_filter.mp hu
    have no : ¬ D.Adj u (C i) := fun e => (ne_of_gt (card_pos.mpr
      (show (first D C U i).Nonempty from ⟨u,mem_filter.mpr ⟨hu,e⟩⟩))) n
    have only (j) (h : j ∈ sites D C u) : j = i+1 :=
      mem_singleton.mp ((mem_insert.mp (s h)).resolve_left
        (fun e => no ((memSites ..).mp (e ▸ h))))
    obtain ⟨j,h⟩ := card_pos.mp (show 0 < (sites D C u).card from (mem_filter.mp a).2.1)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,fun t l => mem_insert.mpr (Or.inl (only t l))⟩,
      (memSites ..).mp ((only j h) ▸ h)⟩
  have := card_le_card inc; omega


section Graph
variable {A B : Finset (Fin k)}

noncomputable def arrows (T : Digraph (Fin k)) (A B : Finset (Fin k)) :=
  (A ×ˢ B).filter fun e => T.Adj e.1 e.2

noncomputable def ends (T : Digraph (Fin k)) :=
  univ.filter (fun i => ∀ j, ¬ T.Adj i j)

theorem memArrow (T : Digraph (Fin k)) (A B : Finset (Fin k)) (i j : Fin k) :
    (i,j) ∈ arrows T A B ↔ i ∈ A ∧ j ∈ B ∧ T.Adj i j := by simp [arrows,and_assoc]

theorem acyclic (ht : IsOrientedTree T) {E : Finset (Fin k × Fin k)}
    (ne : A.Nonempty) (keep : ∀ i j, (i,j) ∈ E → i ∈ A ∧ j ∈ A ∧ T.Adj i j) :
    E.card + 1 ≤ A.card := by
  apply forestBound ht id Function.injective_id A ne E Prod.fst Prod.snd
  · rintro ⟨i,j⟩ m
    obtain ⟨a,b,e⟩ := keep i j m
    exact ⟨a,b,Or.inl ⟨i,j,e,rfl,rfl⟩⟩
  rintro ⟨i,j⟩ m ⟨u,v⟩ h eq
  simp at eq ⊢
  rcases eq with f|⟨rfl,rfl⟩
  · exact f
  exact (ht.1 i j (keep _ _ m).2.2 (keep _ _ h).2.2).elim

theorem allArrows (ht : IsOrientedTree T) (pos : 0 < k) :
    (arrows T univ univ).card + 1 ≤ k := by
  have ne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  simpa using acyclic ht (E := arrows T univ univ) ne (fun i j => (memArrow ..).mp)

theorem originBound (ht : IsOrientedTree T) (pos : 0 < k)
    {f : Fin k → I} (inj : Function.Injective f)
    (B : Finset I) (E : Finset (Fin k × Fin k))
    (keep : ∀ i j, (i,j) ∈ E → T.Adj i j ∧ f i ∈ B) :
    E.card + 1 ≤ (ends T).card + B.card := by
  let R := arrows T univ univ \ E
  let L := univ.filter (fun i => f i ∈ B)
  have l : L.card ≤ B.card :=
    card_le_card_of_injOn f (fun _ m => (mem_filter.mp m).2) inj.injOn
  have sub : E ⊆ arrows T univ univ := by
    rintro ⟨i,j⟩ h
    exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,(keep i j h).1⟩
  have a : (univ : Finset (Fin k)) ⊆ ends T ∪ L ∪ R.image Prod.fst := by
    intro i _
    by_cases m : i ∈ ends T ∪ L
    · exact mem_union.mpr (Or.inl m)
    have n : ¬∀ j, ¬T.Adj i j :=
      fun n => m (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,n⟩)))
    push Not at n
    obtain ⟨j,e⟩ := n
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(i,j),mem_sdiff.mpr
      ⟨(memArrow ..).mpr ⟨mem_univ _,mem_univ _,e⟩,?_⟩,rfl⟩))
    exact fun h => m (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,(keep _ _ h).2⟩)))
  have h := (card_le_card a).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  have r : R.card + E.card = _ := card_sdiff_add_card_eq_card sub
  have := card_union_le (ends T) L
  have d : (R.image Prod.fst).card ≤ R.card := card_image_le
  have t := allArrows ht pos
  omega
end Graph

section Layers
variable {f : Fin k → Slots U} {Q : Finset ↥U} {J : Finset (Fin 3)}

noncomputable def used (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (Q : Finset ↥U) (J : Finset (Fin 3)) :=
  (∑ i ∈ J, (neighbors T f Q i).card) + (inner T f J).card

noncomputable def costArcs (T : Digraph (Fin k)) (f : Fin k → Slots U)
    (B : V → Prop) (Q : Finset ↥U) (J : Finset (Fin 3)) :=
  (arrows T univ univ).filter fun e =>
    f e.1 ∈ (Q.filter (fun u : ↥U => B u)).disjSum J ∧
    (f e.1 ∈ J.image Sum.inr ∨ f e.2 ∈ J.image Sum.inr)

omit [Fintype V] in
theorem usedBound {B : V → Prop} (h : Base D T U B f)
    (Q : Finset ↥U) (J : Finset (Fin 3)) :
    used T f Q J ≤ (costArcs T f B Q J).card := by
  let E := (J.sigma (neighbors T f Q)).disjSum (inner T f J)
  let a : ((Σ _ : Fin 3, ↥U) ⊕ (Fin 3 × Fin 3)) → Slots U :=
    Sum.elim (fun z => if B z.2 then .inl z.2 else .inr z.1) (fun e => .inr e.1)
  let b : ((Σ _ : Fin 3, ↥U) ⊕ (Fin 3 × Fin 3)) → Slots U :=
    Sum.elim (fun z => if B z.2 then .inr z.1 else .inl z.2) (fun e => .inr e.2)
  have g (w) (m : w ∈ E) : Req T f (a w) (b w) ∧
      a w ∈ (Q.filter (fun u : ↥U => B u)).disjSum J ∧
      (a w ∈ J.image Sum.inr ∨ b w ∈ J.image Sum.inr) := by
    rcases w with ⟨i,u⟩|⟨i,j⟩
    · simp [E,neighbors] at m
      obtain ⟨l,t,e⟩ := m
      rcases e with e|e
      · have z : ¬ B u := h.valid _ _ e
        simpa [a,b,z,l] using (show Req T f (.inr i) (.inl u) from e)
      have z : B u := h.valid _ _ e
      simpa [a,b,z,l,t] using (show Req T f (.inl u) (.inr i) from e)
    simp [E,inner] at m
    simpa [a,b,m.1.1] using (show Req T f (.inr i) (.inr j) from m.2)
  have inj : Function.Injective (fun e => (a e,b e)) := by
    rintro (⟨i,u⟩|⟨i,j⟩) (⟨l,v⟩|⟨l,t⟩) e <;>
      simp [a,b] at e ⊢ <;> first | exact e | (split_ifs at e <;> simp at e <;> grind)
  let lab (p : Fin k × Fin k) := (f p.1,f p.2)
  have sub : E.image (fun e => (a e,b e)) ⊆ (costArcs T f B Q J).image lab := by
    intro x hx
    obtain ⟨w,m,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨i,j,e,l,r⟩,u,v⟩ := g w m
    refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨(memArrow ..).mpr
      ⟨mem_univ _,mem_univ _,e⟩,?_⟩,?_⟩
    · simp only [l,r];exact ⟨u,v⟩
    exact Prod.ext l r
  have n := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj] at n
  simpa [E,used,card_sigma] using n

omit [Fintype V] in
theorem origins (ht : IsOrientedTree T) (pos : 0 < k) {B : V → Prop} (h : Base D T U B f)
    (Q : Finset ↥U) (J : Finset (Fin 3)) :
    used T f Q J + 1 ≤ (ends T).card + ((Q.filter (fun u : ↥U => B u)).card + J.card) := by
  have l := originBound ht pos h.inj ((Q.filter (fun u : ↥U => B u)).disjSum J)
    (costArcs T f B Q J) (by
      intro i j m
      obtain ⟨a,d⟩ := mem_filter.mp m
      exact ⟨((memArrow ..).mp a).2.2,d.1⟩)
  rw [card_disjSum] at l
  exact le_trans (Nat.add_le_add_right (usedBound h Q J) 1) l


omit [Fintype V] in
theorem burden (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (bad : ¬ContainsSubdigraph D T) (r : Ring D U C) (h : Base D T U (major D C) f) :
    let w (u : ↥U) := defects D C u
    let A := layer w 1
    let R := layer w 2
    ∃ J : Finset (Fin 3), J.Nonempty ∧
      5 + 2*J.card ≤ used T f A J + used T f R J + 2 := by
  intro w A R
  obtain ⟨row,col,arcs⟩ := pathData r
  have fail : ¬ Budget T f (lost D T f (major D C) (paths C)) :=
    fun z => bad (byLists h o (paths C) (fun _ _ => r.out _) row col arcs (by decide) z)
  unfold Budget at fail; push Not at fail
  obtain ⟨J,hn,c⟩ := fail
  have split := (layers w (fun u => (majorityCount r o u).2)).2
  have l := sum_le_sum (s := J) (fun i _ =>
    columnBound (D := D) (B := major D C) T f (paths C) i A R
      (fun u _ => (missBound _ _ _ _ _).trans (((majorityCount r o u).1.trans (split u)).le)))
  rw [sum_add_distrib] at l
  rw [Fintype.card_fin] at c
  exact ⟨J,hn,by unfold used; omega⟩

omit [Fintype V] in
theorem lowCount (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    let A := layer (fun u : ↥U => defects D C u) 1
    (A.filter (fun u : ↥U => major D C u)).card + (low D C U).card = A.card := by
  intro A
  rw [← card_filter_add_card_filter_not (s := A) (fun u : ↥U => major D C u)]
  congr 1
  have e : A.filter (fun u : ↥U => ¬major D C u) =
      univ.filter (fun u : ↥U => 0 < down D C u ∧ down D C u ≤ 2) := by
    ext u
    simp [A,layer,major,defects]
    omega
  rw [e]
  unfold low
  rw [card_filter,card_filter]
  exact sum_subtype U (fun _ => Iff.rfl) _

omit [Fintype V] in
theorem mixedCount (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    let A := layer (fun u : ↥U => defects D C u) 1
    (zeroes D C U).card + (full D C U).card + A.card = U.card := by
  intro A
  have e : A.card = (U.filter (fun u => 1 ≤ defects D C u)).card := by
    unfold A layer
    rw [card_filter,card_filter]; symm; exact sum_subtype U (fun _ => Iff.rfl) _
  rw [e]
  unfold zeroes full defects
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  nth_rw 1 [show U.card = ∑ _u ∈ U, (1 : ℕ) by simp]
  apply sum_congr rfl
  intro i _
  have := downCap D C i
  split_ifs <;> omega

omit [Fintype V] in
theorem sinks (ht : IsOrientedTree T) (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (bad : ¬ContainsSubdigraph D T) (r : Ring D U C) (h : Base D T U (major D C) f)
    (pos : 0 < k) :
    let w (u : ↥U) := defects D C u
    let A := layer w 1
    let R := layer w 2
    5 + (links T f A).card + (links T f R).card ≤ bill D C U ∧
    5 + (low D C U).card + (links T f R).card ≤ (ends T).card + bill D C U ∧
    ∃ J : Finset (Fin 3), J.Nonempty ∧ 5 + J.card ≤ used T f A J + 1 + R.card := by
  intro w A R
  obtain ⟨J,ne,b⟩ := burden o bad r h
  have a := layerSaving ht h A J ne
  have d := layerSaving ht h R J ne
  have c := origins ht pos h A J
  have e := lowCount D C U
  have s : A.card + R.card = bill D C U :=
    (layers w (fun u => (majorityCount r o u).2)).1.trans (billEq D C U).symm
  change 5 + 2*J.card ≤ used T f A J + used T f R J + 2 at b
  change (A.filter (fun u : ↥U => major D C u)).card + (low D C U).card = A.card at e
  unfold used at b c
  exact ⟨by omega,by omega,J,ne,by unfold used;omega⟩
end Layers


section Terminal
variable {A B : Finset (Fin k)}

theorem arrowRows (T : Digraph (Fin k)) (A B : Finset (Fin k)) :
    (arrows T A B).card = ∑ i ∈ A, (B.filter (T.Adj i)).card := by
  unfold arrows; simp only [card_filter,sum_product]

theorem arrowCols (T : Digraph (Fin k)) (A B : Finset (Fin k)) :
    (arrows T A B).card = ∑ j ∈ B, (A.filter fun i => T.Adj i j).card := by
  rw [arrowRows]
  simp only [card_filter]
  rw [sum_comm]

theorem notEnd {i j : Fin k} (e : T.Adj i j) : i ∉ ends T :=
  fun m => (mem_filter.mp m).2 j e

theorem memEnd {i : Fin k} (n : i ∉ ends T) : ∃ j, T.Adj i j := by
  by_contra! h
  exact n (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem branch (ht : IsOrientedTree T) (ne : A.Nonempty)
    (q : ∀ j ∈ B, 2 ≤ (A.filter (fun i => T.Adj i j)).card)
    (sep : Disjoint A B) :
    ∃ i ∈ A, (B.filter (T.Adj i)).card ≤ 1 ∧ ∀ j ∈ A, ¬T.Adj i j := by
  let R := A.filter (fun i => ∀ j ∈ A, ¬T.Adj i j)
  have left : A.card ≤ (arrows T A A).card + R.card := by
    rw [arrowRows,show R.card = _ from card_filter _ A,← sum_add_distrib]
    have lo (i) (_ : i ∈ A) : 1 ≤ (A.filter (T.Adj i)).card +
        (if ∀ j ∈ A, ¬T.Adj i j then 1 else 0) := by
      split
      · omega
      next h =>
        push Not at h
        obtain ⟨j,m,e⟩ := h
        rw [add_zero]
        exact card_pos.mpr ⟨j,mem_filter.mpr ⟨m,e⟩⟩
    simpa using sum_le_sum lo
  have right : 2*B.card ≤ (arrows T A B).card := by
    rw [arrowCols];simpa [Nat.mul_comm] using sum_le_sum q
  have dis : Disjoint (arrows T A A) (arrows T A B) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h t
    exact Finset.disjoint_left.mp sep ((memArrow ..).mp h).2.1 ((memArrow ..).mp t).2.1
  have cap : (arrows T A A ∪ arrows T A B).card + 1 ≤ (A ∪ B).card := by
    apply acyclic ht (ne.mono subset_union_left)
    intro i j e
    rcases mem_union.mp e with m|m
    · obtain ⟨a,b,d⟩ := (memArrow ..).mp m
      exact ⟨mem_union_left _ a,mem_union_left _ b,d⟩
    obtain ⟨a,b,d⟩ := (memArrow ..).mp m
    exact ⟨mem_union_left _ a,mem_union_right _ b,d⟩
  rw [card_union_of_disjoint dis] at cap
  have u := card_union_le A B
  have pos : R.Nonempty := card_pos.mp (by omega)
  by_contra! no
  have m (i) (h : i ∈ R) : 2 ≤ (B.filter (T.Adj i)).card := by
    by_contra! n
    obtain ⟨j,hj,e⟩ := no i (mem_filter.mp h).1 (by omega)
    exact (mem_filter.mp h).2 j hj e
  have hi : (arrows T R B).card + 1 ≤ (R ∪ B).card := by
    apply acyclic ht (pos.mono subset_union_left)
    intro i j e
    obtain ⟨a,b,d⟩ := (memArrow ..).mp e
    exact ⟨mem_union_left _ a,mem_union_right _ b,d⟩
  have lim : 2*R.card ≤ (arrows T R B).card := by
    rw [arrowRows];simpa [Nat.mul_comm] using sum_le_sum m
  have := card_union_le R B
  omega

structure Terminal (T : Digraph (Fin k)) (r w : Fin k) (L : Finset (Fin k)) : Prop where
  arc : T.Adj r w
  root : ∀ j, T.Adj r j → j ∈ ends T
  leaves : ∀ j, j ∈ L ↔ j ≠ w ∧ T.Adj r j
  sole : ∀ j ∈ L, ∀ i, T.Adj i j → i = r

theorem terminalStar (ht : IsOrientedTree T) (z : ∃ i j, T.Adj i j) :
    ∃ r w L, Terminal T r w L := by
  let A := univ \ ends T
  let B := (ends T).filter fun j => 2 ≤ (A.filter (fun i => T.Adj i j)).card
  obtain ⟨a,b,e⟩ := z
  have src (i j) (u : T.Adj i j) : i ∈ A := mem_sdiff.mpr ⟨mem_univ _,notEnd u⟩
  obtain ⟨r,m,s,rest⟩ := branch (B := B) ht ⟨a,src _ _ e⟩
    (fun _ n => (mem_filter.mp n).2)
    (Finset.disjoint_left.mpr (fun _ n h => (mem_sdiff.mp n).2 (mem_filter.mp h).1))
  have out (j) (h : T.Adj r j) : j ∈ ends T := by
    by_contra n
    exact rest _ (mem_sdiff.mpr ⟨mem_univ _,n⟩) h
  obtain ⟨w,edge,only⟩ : ∃ w, T.Adj r w ∧ ∀ j ∈ B, T.Adj r j → j = w := by
    by_cases h : (B.filter (T.Adj r)).Nonempty
    · obtain ⟨w,t⟩ := h
      exact ⟨w,(mem_filter.mp t).2,fun _ q d => card_le_one.mp s _
        (mem_filter.mpr ⟨q,d⟩) _ t⟩
    obtain ⟨w,d⟩ := memEnd (mem_sdiff.mp m).2
    exact ⟨w,d,fun j u g => (h ⟨j,mem_filter.mpr ⟨u,g⟩⟩).elim⟩
  refine ⟨r,w,univ.filter (fun j => j ≠ w ∧ T.Adj r j),edge,out,by simp,?_⟩
  intro j hj i ij
  obtain ⟨n,y⟩ := (mem_filter.mp hj).2
  by_contra ne
  have big : 2 ≤ (A.filter fun i => T.Adj i j).card := by
    by_contra! h
    exact ne (card_le_one.mp (show (A.filter (fun i => T.Adj i j)).card ≤ 1 by omega) i (mem_filter.mpr ⟨src _ _ ij,ij⟩) r
      (mem_filter.mpr ⟨m,y⟩))
  exact n (only j (mem_filter.mpr ⟨out _ y,big⟩) y)

theorem terminalSize {r w : Fin k} {L : Finset (Fin k)} (s : Terminal T r w L) :
    L.card + 1 ≤ (ends T).card := by
  have n : w ∉ L := fun m => ((s.leaves w).mp m).1 rfl
  rw [← card_insert_of_notMem n]
  exact card_le_card (insert_subset (s.root w s.arc)
    (fun j m => s.root j ((s.leaves j).mp m).2))
end Terminal


section Placement
variable {S A B : Finset (Fin k)} {F : Fin k → Finset V} {g : Fin k → V}

def Paint (F : Fin k → Finset V) (A : Finset (Fin k)) (X : Finset V) :=
  ∃ f : Fin k → V, Set.InjOn f A ∧ ∀ i ∈ A, f i ∈ X ∧ f i ∈ F i

omit [Fintype V] in
theorem paint (d : V) (size : A.card ≤ X.card)
    (ok : ∀ i ∈ A, ∀ x ∈ X, x ∈ F i) : Paint F A X := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card ↥X by simpa using size)
  let f (i) := if p : i ∈ A then (r ⟨i,p⟩).val else d
  refine ⟨f,?_,?_⟩
  · intro i hi j hj e
    simp only [f,dif_pos (show i ∈ A from hi),dif_pos (show j ∈ A from hj)] at e
    exact congrArg Subtype.val (r.injective (Subtype.ext e))
  intro i hi
  rw [show f i = _ from dif_pos hi]
  exact ⟨(r _).property,ok _ hi _ (r _).property⟩

omit [Fintype V] in
theorem paintUnion (a : Paint F A X) (b : Paint F B Y) (d : Disjoint X Y) :
    Paint F (A ∪ B) (X ∪ Y) := by
  obtain ⟨g,gi,gm⟩ := a
  obtain ⟨f,fi,fm⟩ := b
  let h (i) := if i ∈ A then g i else f i
  have diff (i) (m : i ∈ A) (j) (n : j ∈ B) : g i ≠ f j := by
    intro e
    exact Finset.disjoint_left.mp d (gm _ m).1 (e.symm ▸ (fm _ n).1)
  refine ⟨h,?_,?_⟩
  · intro i hi j hj e
    by_cases m : i ∈ A <;> by_cases n : j ∈ A <;> simp only [h,m,n,if_pos] at e
    · exact gi m n e
    · exact (diff i m j ((mem_union.mp hj).resolve_left n) e).elim
    · exact (diff j n i ((mem_union.mp hi).resolve_left m) e.symm).elim
    exact fi ((mem_union.mp hi).resolve_left m) ((mem_union.mp hj).resolve_left n) e
  intro i hi
  by_cases m : i ∈ A
  · rw [show h i = _ from if_pos m]
    exact ⟨mem_union_left _ (gm _ m).1,(gm _ m).2⟩
  rw [show h i = _ from if_neg m]
  have u := fm i ((mem_union.mp hi).resolve_left m)
  exact ⟨mem_union_right _ u.1,u.2⟩

noncomputable def lists (D : Digraph V) (T : Digraph (Fin k)) (S : Finset (Fin k))
    (g : Fin k → V) (i : Fin k) :=
  univ.filter fun x => x ∉ g '' (↑S : Set (Fin k))ᶜ ∧
    ∀ j ∉ S, (T.Adj i j → D.Adj x (g j)) ∧ (T.Adj j i → D.Adj (g j) x)

theorem finish (q : Core D T (↑S) Y g)
    (ind : Independent T S) (a : Paint (lists D T S g) S X) : ContainsSubdigraph D T := by
  obtain ⟨f,i,m⟩ := a
  have h : ∀ R : Finset ↥S, R.card ≤ (R.biUnion (BurrP1.free D T (↑S) g)).card := by
    apply (all_card_le_biUnion_card_iff_existsInjective' _).mpr
    exact ⟨fun z => f z,fun u v e => Subtype.ext (i u.property v.property e),fun z =>
      by simpa [lists,BurrP1.free] using (m z z.property).2⟩
  obtain ⟨l,li,le,_⟩ := (BurrP1.extend_iff_hall D T (↑S) g ind q.inj q.arcs).mpr h
  exact ⟨l,li,le⟩

theorem endOption (q : Core D T (↑S) Y g) {i : Fin k} (hi : i ∈ ends T)
    {x : V} (n : x ∉ Y) (e : ∀ j ∉ S, T.Adj j i → D.Adj (g j) x) :
    x ∈ lists D T S g i := by
  refine mem_filter.mpr ⟨mem_univ _,?_,fun j m => ⟨fun a => (notEnd a hi).elim,e _ m⟩⟩
  rintro ⟨j,m,rfl⟩;exact n (q.loc _ m)

omit [Fintype V] in
theorem kernel [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (tr : Tour D.Adj Y) (ne : Y.Nonempty)
    (size : 2*(k-S.card)-2 ≤ Y.card) (small : S.card ≤ k) :
    ∃ g, Core D T (↑S) Y g := by
  rw [← Set.ncard_coe_finset] at size small
  by_cases m : 2 ≤ k-(↑S : Set (Fin k)).ncard
  · exact forestCore ht m size tr
  by_cases a : (↑S : Set (Fin k)).ncard = k
  · have eq : S = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,← Set.ncard_coe_finset,a])
    obtain ⟨v,_⟩ := ne
    subst S;exact ⟨fun _ => v,by simp,by simp,by simp⟩
  apply coreFrom ht (by omega)
  rw [show k-(↑S : Set (Fin k)).ncard = 1 by omega]
  exact BurrP1.universal_one D _ ne

theorem fiveEnds [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (r : Ring D U C)
    (tr : Tour D.Adj U) (s : 5 ≤ (ends T).card)
    (size : 2*(k-5)-2 ≤ (full D C U).card) (ne : (full D C U).Nonempty) :
    ContainsSubdigraph D T := by
  obtain ⟨A,inc,m⟩ := exists_subset_card_eq s
  have sub : full D C U ⊆ U := filter_subset _ _
  obtain ⟨g,q⟩ := kernel ht (restrictTour tr sub) ne
    (S := A) (by rw [m];exact size) (by simpa using card_le_univ A)
  apply finish q (fun _ h _ _ e => notEnd e (inc h)) (X := univ.image C)
  apply paint (C 0) (by rw [card_image_of_injective _ r.inj,card_univ,Fintype.card_fin,m])
  intro i hi x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact endOption q (inc hi) (fun h => r.out j (sub h))
    (fun _ m _ => siteFull (q.loc _ m) j)
end Placement


section Lift
variable {r w : Fin k} {L : Finset (Fin k)} {g : Fin k → V}

def Ready (D : Digraph V) (T : Digraph (Fin k)) (C : Fin 5 → V)
    (g : Fin k → V) (r t : Fin k) (i : Fin 5) :=
  ∀ j ∉ insert r (ends T), T.Adj j t → D.Adj (g j) (C i)

theorem starFit (ht : IsOrientedTree T) (c : Ring D U C)
    (s : Terminal T r w L) (q : Core D T (↑(insert r (ends T) : Finset (Fin k))) Y g)
    (sub : Y ⊆ U) (i : Fin 5) (a : Ready D T C g r r i)
    (d : Ready D T C g r w (i+1))
    (X : Finset (Fin 5)) (u : i ∉ X) (v : i+1 ∉ X)
    (clear : ∀ x ∈ Y, ∀ j ∈ X, D.Adj x (C j))
    (size : (ends T).card ≤ 1 + L.card + X.card)
    (R : Finset V) (room : L.card ≤ R.card)
    (good : ∀ x ∈ R, x ∈ U ∧ x ∉ Y ∧ D.Adj (C i) x) :
    ContainsSubdigraph D T := by
  let E := ends T
  have rw' : w ∉ L := fun h => ((s.leaves _).mp h).1 rfl
  have le (j) (h : j ∈ L) := s.root j ((s.leaves j).mp h).2
  have ew := s.root w s.arc
  have sl : insert w L ⊆ E := insert_subset ew (fun j h => le j h)
  let g' := atCentre g r (C i)
  have fill : Core D T (↑E) (insert (C i) Y) g' := by
    rw [coe_insert] at q
    apply returnOne ht q (fun h => c.out i (sub h))
    intro j h
    exact ⟨fun e => (h (Set.mem_insert_of_mem _ (s.root j e))).elim,a j (by simpa using h)⟩
  have other (j) (m : j ≠ r) : g' j = g j := if_neg m
  have inside (j) (l : j ∈ X) : C j ∉ insert (C i) Y := by
    intro h
    exact (mem_insert.mp h).elim (fun e => u (c.inj e ▸ l)) (fun e => c.out j (sub e))
  let F := lists D T E g'
  have fL : Paint F L R := by
    apply paint (C i) room
    intro j m x hx
    obtain ⟨h,l,b⟩ := good x hx
    apply endOption fill (le j m) (by
      intro y
      exact (mem_insert.mp y).elim (fun e => c.out i (e ▸ h)) l)
    intro t _ e
    obtain rfl := s.sole j m t e
    simpa [g',atCentre] using b
  have fw : Paint F {w} {C (i+1)} := by
    apply paint (C i) (by simp)
    intro j m x hx
    obtain rfl := mem_singleton.mp m
    obtain rfl := mem_singleton.mp hx
    apply endOption fill ew (by
      intro h
      exact (mem_insert.mp h).elim (c.inj.ne (distinctSites i).1.symm)
        (fun e => c.out _ (sub e)))
    intro t h e
    by_cases m : t = r
    · simpa [m,g',atCentre] using c.arc i
    rw [other t m]
    exact d t (by simp [m];exact h) e
  have fx : Paint F (E \ insert w L) (X.image C) := by
    apply paint (C i)
    · rw [card_image_of_injective _ c.inj,card_sdiff_of_subset sl,card_insert_of_notMem rw']
      unfold E;omega
    intro j m x hx
    obtain ⟨jE,jL⟩ := mem_sdiff.mp m
    obtain ⟨t,tX,rfl⟩ := mem_image.mp hx
    apply endOption fill jE (inside t tX)
    intro b h e
    have nb : b ≠ r := by
      rintro rfl
      exact jL (mem_insert.mpr (or_iff_not_imp_left.mpr
        (fun z => (s.leaves j).mpr ⟨z,e⟩)))
    rw [other _ nb]
    exact clear _ (q.loc b (by simp [nb];exact h)) _ tX
  have sa := paintUnion fw fL (Finset.disjoint_left.mpr (by
    intro y h hy
    obtain rfl := mem_singleton.mp h
    exact c.out _ (good _ hy).1))
  have sb := paintUnion sa fx (Finset.disjoint_left.mpr (by
    intro y h hy
    obtain ⟨j,m,rfl⟩ := mem_image.mp hy
    exact (mem_union.mp h).elim (fun e => v (c.inj (mem_singleton.mp e) ▸ m))
      (fun e => c.out _ (good _ e).1)))
  have eq : ({w} ∪ L) ∪ (E \ insert w L) = E := by
    rw [singleton_union,union_sdiff_of_subset sl]
  rw [eq] at sb
  exact finish fill (fun _ h _ _ e => notEnd e h) sb
end Lift


noncomputable def afford (D : Digraph V) (C : Fin 5 → V) (U : Finset V) (i : Fin 5) :=
  (U \ top D C U).filter (D.Adj (C i))

omit [Fintype V] in
theorem affordAvg (c : Ring D U C) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (many : 5 ≤ (zeroes D C U).card + (low D C U).card) :
    ∃ i, 3 ≤ (afford D C U i).card := by
  let R := U \ top D C U
  have rsz : 5 ≤ R.card := by
    have e := topCount D C U
    have t : R.card + (top D C U).card = U.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have counts (u) (h : u ∈ R) : 3 ≤ (univ.filter (fun i => D.Adj (C i) u)).card := by
    obtain ⟨m,l⟩ := mem_sdiff.mp h
    have small : down D C u < 3 := lt_of_not_ge (fun e => l (mem_filter.mpr ⟨m,e⟩))
    have eq : univ.filter (fun i => D.Adj (C i) u) = univ \ sites D C u := by
      ext i
      simp [memSites]
      exact ⟨o _ _,fun n => (c.join _ m _).resolve_left n⟩
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,siteCard]
    omega
  by_contra! bad
  have high := sum_le_sum counts
  simp only [card_filter,sum_const,smul_eq_mul] at high
  rw [sum_comm] at high
  have small := sum_le_card_nsmul univ (fun i => (afford D C U i).card) 2
    (fun i _ => Nat.le_of_lt_succ (bad i))
  simp only [afford,card_filter,card_univ,Fintype.card_fin,smul_eq_mul] at small
  unfold R at high rsz; omega

theorem affordEach [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : U.card = 2*k-5)
    (zn : (zeroes D C U).card = 0 ∨ 2 ≤ (zeroes D C U).card) (i : Fin 5) :
    2 ≤ (afford D C U i).card := by
  rcases zn with n|q
  · let W := univ.image C
    have mem (t) : C t ∈ W := mem_image_of_mem _ (mem_univ _)
    have j : Joined D U W := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro x m
        obtain ⟨y,_,rfl⟩ := mem_image.mp m
        exact c.out _
      intro u m y h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact c.join _ m _
    have pos : Positive D true U W := by
      intro u m
      have d : 0 < down D C u := by
        by_contra! e
        have := card_pos.mpr (show (zeroes D C U).Nonempty from
          ⟨u,mem_filter.mpr ⟨m,by omega⟩⟩)
        omega
      obtain ⟨t,h⟩ := card_pos.mp (show 0 < (sites D C u).card from d)
      exact ⟨_,mem t,(memSites ..).mp h⟩
    obtain ⟨f,fi,fs⟩ := siteMatch ht o bad leaf hk tr (by omega) j pos
    have act (t) : C t ∈ active D true W :=
      mem_filter.mpr ⟨mem _,_,mem _,c.arc t⟩
    have keep (t) (ne : t ≠ i) : f (C t) ∈ afford D C U i := by
      obtain ⟨a,l⟩ := fs _ (act t)
      have fu := (mem_filter.mp a).1
      have h (v) (e : D.Adj (f (C t)) (C v)) := c.inj ((l _ (mem v)).mp e)
      have small : down D C (f (C t)) ≤ 1 :=
        card_le_one.mpr (fun x m y n => (h x ((memSites ..).mp m)).trans
          (h y ((memSites ..).mp n)).symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨fu,fun u => (by
        have := (mem_filter.mp u).2;omega)⟩,
        (c.join _ fu _).resolve_left (fun e => ne (h i e).symm)⟩
    by_contra! l
    have r := distinctSites i
    have d := card_le_one.mp (show (afford D C U i).card ≤ 1 by omega)
      _ (keep _ r.1.symm) _ (keep _ r.2.1)
    exact r.2.2.symm (c.inj (fi (act _) (act _) d))
  apply q.trans
  apply card_le_card
  intro u m
  obtain ⟨a,e⟩ := mem_filter.mp m
  have no : ¬D.Adj u (C i) := fun d =>
    (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from ⟨i,(memSites ..).mpr d⟩))) e
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,fun h => (by have := (mem_filter.mp h).2;omega)⟩,
    (c.join _ a _).resolve_left no⟩

omit [Fintype V] in
theorem chargeHigh (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    (∑ u ∈ top D C U, (5-down D C u)) + (∑ u ∈ low D C U, down D C u) = bill D C U := by
  unfold top low bill defects
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have := downCap D C u
  split_ifs <;> omega

omit [Fintype V] in
theorem offTop (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    ∑ i, ((top D C U).filter (fun u => ¬D.Adj u (C i))).card =
    ∑ u ∈ top D C U, (5-down D C u) := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← card_filter]
  have eq := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
    (fun i => D.Adj u (C i))
  rw [card_univ,Fintype.card_fin] at eq
  unfold down;omega

theorem firstOpen (S : Finset (Fin 5)) (m : 3 ≤ S.card) :
    ∃ i ∈ S, i+1 ∈ S := by
  by_contra! h
  have n := card_le_card_of_injOn (s := S) (t := univ \ S) (fun i => i+1)
    (fun i hi => mem_sdiff.mpr ⟨mem_univ _,h i hi⟩)
    (fun _ _ _ _ e => add_right_cancel e)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at n
  omega


noncomputable def clear (D : Digraph V) (C : Fin 5 → V) (Y : Finset V) :=
  univ.filter fun i => ∀ u ∈ Y, D.Adj u (C i)

theorem clearBill (D : Digraph V) (C : Fin 5 → V) (Y : Finset V) :
    let F (i : Fin 5) := Y.filter (fun u => ¬D.Adj u (C i))
    5 ≤ (clear D C Y).card + ∑ i, (F i).card ∧
    (5 = (clear D C Y).card + ∑ i, (F i).card → ∀ i, (F i).card ≤ 1) := by
  intro F
  let p (i : Fin 5) := ∀ u ∈ Y, D.Adj u (C i)
  have lo (i) (_ : i ∈ (univ : Finset (Fin 5))) :
      1 ≤ (if p i then 1 else 0) + (F i).card := by
    split
    · omega
    next h =>
      unfold p at h;push Not at h
      obtain ⟨u,m,n⟩ := h
      rw [zero_add]; exact (card_pos.mpr (show (F i).Nonempty from
        ⟨u,mem_filter.mpr ⟨m,n⟩⟩))
  have eq : 5 = ∑ _i : Fin 5, (1 : ℕ) := by simp
  change 5 ≤ (univ.filter p).card + _ ∧ (5 = (univ.filter p).card + _ → _)
  rw [card_filter,← sum_add_distrib]
  refine ⟨eq.le.trans (sum_le_sum lo),fun h i => ?_⟩
  have := (sum_eq_sum_iff_of_le lo).mp (eq.symm.trans h) i (mem_univ _)
  omega

theorem consecutive (A B : Fin 5 → Prop) (S : Finset (Fin 5))
    (m : S.card = 3) (both : ∀ i ∈ S, A i ∧ B i) (one : ∀ i, A i ∨ B i) :
    ∃ i, A i ∧ B (i+1) ∧ (i ∉ S ∨ i+1 ∉ S) := by
  have sz : (univ \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,m]
  obtain ⟨a,b,n,e⟩ := card_eq_two.mp sz
  have get : ∃ i ∉ S, i-1 ∈ S := by
    have un (j : Fin 5) : j ∉ S ↔ j = a ∨ j = b := by
      simpa using (show j ∈ univ \ S ↔ j ∈ ({a,b} : Finset (Fin 5)) by rw [e])
    by_contra! l
    have f := (un _).mp (l a ((un _).mpr (Or.inl rfl)))
    have g := (un _).mp (l b ((un _).mpr (Or.inr rfl)))
    exact (show ∀ a b : Fin 5, a ≠ b → (a-1 = a ∨ a-1 = b) →
      (b-1 = a ∨ b-1 = b) → False by decide) a b n f g
  obtain ⟨i,hi,h⟩ := get
  by_cases bi : B i
  · exact ⟨i-1,(both _ h).1,by simpa,Or.inr (by simpa)⟩
  have ai := (one i).resolve_right bi
  by_cases v : B (i+1)
  · exact ⟨i,ai,v,Or.inl hi⟩
  have ni : i+1 ∉ S := fun m => v (both _ m).2
  have u : i+1+1 ∈ S := by
    by_contra no
    have d := distinctSites i
    have s : ({i,i+1,i+1+1} : Finset (Fin 5)) ⊆ univ \ S :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
        (insert_subset (mem_sdiff.mpr ⟨mem_univ _,ni⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,no⟩)))
    have := card_le_card s
    simp [d.1,d.2.1.symm,d.2.2.symm,sz] at this
  exact ⟨i+1,(one _).resolve_right v,(both _ u).2,Or.inl ni⟩

theorem chooseArc {r w : Fin k} {g : Fin k → V}
    (ht : IsOrientedTree T) (e : T.Adj r w)
    (q : Core D T (↑(insert r (ends T) : Finset (Fin k))) Y g)
    (bound : (∑ i, (Y.filter (fun u => ¬D.Adj u (C i))).card) ≤ 2) :
    ∃ i, Ready D T C g r r i ∧ Ready D T C g r w (i+1) ∧
      2 ≤ (clear D C Y \ {i,i+1}).card := by
  let S := clear D C Y
  have d := clearBill D C Y
  dsimp only at d
  have large : 3 ≤ S.card := by unfold S;have := d.1;omega
  have ok (a) (i) (m : i ∈ S) : Ready D T C g r a i :=
    fun j h _ => (mem_filter.mp m).2 _ (q.loc j h)
  by_cases h : 4 ≤ S.card
  · obtain ⟨i,m,n⟩ := firstOpen S large
    have f : ({i,i+1} : Finset (Fin 5)).card = 2 := by simp [(distinctSites i).1]
    exact ⟨i,ok _ _ m,ok _ _ n,by
      change 2 ≤ (S \ _).card
      rw [card_sdiff_of_subset (insert_subset m (singleton_subset_iff.mpr n))];omega⟩
  have m : S.card = 3 := by omega
  have one (i) := d.2 (by unfold S at m; have := d.1;omega) i
  have either (i) : Ready D T C g r r i ∨ Ready D T C g r w i := by
    by_contra! n
    unfold Ready at n;push Not at n
    obtain ⟨⟨a,ha,t,u⟩,j,hj,l,v⟩ := n
    have eq := card_le_one.mp (one i) _
      (mem_filter.mpr ⟨q.loc _ ha,u⟩) _ (mem_filter.mpr ⟨q.loc _ hj,v⟩)
    obtain rfl := q.inj ha hj eq
    exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _
      (is3Clique_triple_iff.mpr ⟨shadow ht t,shadow ht l,shadow ht e⟩)
  obtain ⟨i,a,l,miss⟩ := consecutive _ _ S m (fun j t => ⟨ok _ _ t,ok _ _ t⟩) either
  refine ⟨i,a,l,?_⟩
  change 2 ≤ (S \ _).card
  have g := card_sdiff_add_card_inter S {i,i+1}
  have y : (S ∩ {i,i+1}).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp at hx hy
    grind
  omega


theorem fourEnds [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (c : Ring D U C) (tr : Tour D.Adj U) (arc : ∃ i j, T.Adj i j)
    (s : (ends T).card = 4)
    (size : 2*(k-5)-2 ≤ (full D C U).card) (ne : (full D C U).Nonempty)
    (many : 5 ≤ (zeroes D C U).card + (low D C U).card) : ContainsSubdigraph D T := by
  obtain ⟨r,w,L,a⟩ := terminalStar ht arc
  have kc : (insert r (ends T)).card = 5 := by rw [card_insert_of_notMem (notEnd a.arc),s]
  have sub : full D C U ⊆ U := filter_subset _ _
  obtain ⟨g,q⟩ := kernel ht (restrictTour tr sub) ne
    (S := insert r (ends T)) (by rw [kc];exact size) (by simpa using card_le_univ (insert r (ends T)))
  obtain ⟨i,hi⟩ := affordAvg c o many
  let X := (univ : Finset (Fin 5)) \ {i,i+1}
  have xc : X.card = 3 := by
    unfold X;rw [card_sdiff_of_subset (subset_univ _)];simp [(distinctSites i).1]
  have ul := terminalSize a
  refine starFit ht c a q sub i (fun j h _ => siteFull (q.loc _ h) _)
    (fun j h _ => siteFull (q.loc _ h) _) X (by simp [X]) (by simp [X])
    (fun _ m _ _ => siteFull m _) (by omega) _ (le_trans (by omega) hi) ?_
  intro u hu
  obtain ⟨m,h⟩ := mem_filter.mp hu
  obtain ⟨d,t⟩ := mem_sdiff.mp m
  exact ⟨d,fun w => t (mem_filter.mpr ⟨d,by have := (mem_filter.mp w).2;omega⟩),h⟩

theorem threeEnds [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (c : Ring D U C) (tr : Tour D.Adj U)
    (arc : ∃ i j, T.Adj i j) (s : (ends T).card = 3)
    (size : 2*(k-4)-2 ≤ (top D C U).card) (ne : (top D C U).Nonempty)
    (small : (∑ i, ((top D C U).filter (fun u => ¬D.Adj u (C i))).card) ≤ 2)
    (room : ∀ i, 2 ≤ (afford D C U i).card) : ContainsSubdigraph D T := by
  obtain ⟨r,w,L,a⟩ := terminalStar ht arc
  have kc : (insert r (ends T)).card = 4 := by rw [card_insert_of_notMem (notEnd a.arc),s]
  have sub : top D C U ⊆ U := filter_subset _ _
  obtain ⟨g,q⟩ := kernel ht (restrictTour tr sub) ne
    (S := insert r (ends T)) (by rw [kc];exact size) (by simpa using card_le_univ (insert r (ends T)))
  obtain ⟨i,u,v,xc⟩ := chooseArc ht a.arc q small
  have l := terminalSize a
  refine starFit ht c a q sub i u v (clear D C (top D C U) \ {i,i+1}) ?_ ?_ ?_ (by omega) _
    (le_trans (by omega) (room i)) ?_
  · simp
  · simp
  · exact fun j m b h => (mem_filter.mp (mem_sdiff.mp h).1).2 j m
  intro t h
  obtain ⟨x,y⟩ := mem_filter.mp h
  exact ⟨(mem_sdiff.mp x).1,(mem_sdiff.mp x).2,y⟩


def Central (T : Digraph (Fin k)) (i : Fin k) :=
  ∀ a b, T.Adj a b → a = i ∨ b = i

omit [Fintype V] in
theorem centralSix (ht : IsOrientedTree T) (hk : k = 6) {B : V → Prop}
    {f : Fin k → Slots U} (h : Base D T U B f) (Q : Finset ↥U)
    (J : Finset (Fin 3)) (ne : J.Nonempty) (b : 5 + J.card ≤ used T f Q J + 1) :
    ∃ i, Central T i := by
  have u := usedBound h Q J
  have s : costArcs T f B Q J ⊆ arrows T univ univ := filter_subset _ _
  have v := card_le_card s
  have a := allArrows ht (by omega)
  have q := card_pos.mpr ne
  have eq := eq_of_subset_of_card_le s (by omega)
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show J.card = 1 by omega)
  have fnd (x y) (e : T.Adj x y) :
      f x = Sum.inr j ∨ f y = Sum.inr j := by
    have t : (x,y) ∈ costArcs T f B Q {j} := by
      rw [eq]
      exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,e⟩
    simpa using (mem_filter.mp t).2.2
  obtain ⟨⟨x,y⟩,m⟩ := card_pos.mp (show 0 < (arrows T univ univ).card by omega)
  have hit : ∃ i, f i = Sum.inr j :=
    (fnd _ _ ((memArrow ..).mp m).2.2).elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
  obtain ⟨i,hi⟩ := hit
  exact ⟨i,fun x y e => (fnd x y e).imp
    (fun t => h.inj (t.trans hi.symm)) (fun t => h.inj (t.trans hi.symm))⟩

omit [Fintype V] in
theorem fourth (c : Ring D U C) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (many : 5 ≤ (zeroes D C U).card + (low D C U).card)
    (units : ∀ u ∈ U, defects D C u ≤ 1) :
    ∃ i, 4 ≤ (afford D C U i).card := by
  let R := U \ top D C U
  have rsz : 5 ≤ R.card := by
    have e := topCount D C U
    have t : R.card + (top D C U).card = U.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have counts (u) (h : u ∈ R) : 4 ≤ (univ.filter (fun i => D.Adj (C i) u)).card := by
    obtain ⟨m,l⟩ := mem_sdiff.mp h
    have small : down D C u < 3 := lt_of_not_ge (fun e => l (mem_filter.mpr ⟨m,e⟩))
    have eq : univ.filter (fun i => D.Adj (C i) u) = univ \ sites D C u := by
      ext i
      simp [memSites]
      exact ⟨o _ _,fun n => (c.join _ m _).resolve_left n⟩
    have cap := units u m
    unfold defects at cap
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,siteCard]
    omega
  by_contra! bad
  have high := sum_le_sum counts
  simp only [card_filter,sum_const,smul_eq_mul] at high
  rw [sum_comm] at high
  have small := sum_le_card_nsmul univ (fun i => (afford D C U i).card) 3
    (fun i _ => Nat.le_of_lt_succ (bad i))
  simp only [afford,card_filter,card_univ,Fintype.card_fin,smul_eq_mul] at small
  unfold R at high rsz; omega

theorem starSix (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x) (big : 5 ≤ (arrows T univ univ).card) (hk : k = 6) {i : Fin k} (h : Central T i)
    (s : 4 ≤ (ends T).card) (c : Ring D U C) {t : Fin 5} (d : 4 ≤ (afford D C U t).card) :
    ContainsSubdigraph D T := by
  let S := (univ : Finset (Fin k)).erase i
  let E := ends T ∩ S
  let F := lists D T S (fun _ => C t)
  have m (j) (a : j ∉ S) : j = i := by by_contra n; exact a (mem_erase.mpr ⟨n,mem_univ _⟩)
  have q : Core D T (↑S) {C t} (fun _ => C t) := by
    refine ⟨fun x hx y hy _ => (m x hx).trans (m y hy).symm,fun _ _ => mem_singleton_self _,?_⟩
    intro x hx y hy e
    exact ((shadow ht e).ne ((m x hx).trans (m y hy).symm)).elim
  have ind : Independent T S :=
    fun x hx y hy e => (h x y e).elim (mem_erase.mp hx).1 (mem_erase.mp hy).1
  have pos : i ∉ ends T := by
    intro n
    have l : (arrows T univ univ).card ≤ (univ \ ends T).card := by
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨x,y⟩ b
        exact mem_sdiff.mpr ⟨mem_univ _,notEnd ((memArrow ..).mp b).2.2⟩
      rintro ⟨x,y⟩ a ⟨u,v⟩ b e
      have second (x y) (m : (x,y) ∈ arrows T univ univ) : y = i := by
        have r := ((memArrow ..).mp m).2.2
        exact (h _ _ r).resolve_left (fun e => notEnd r (e.symm ▸ n))
      exact Prod.ext e ((second _ _ a).trans (second _ _ b).symm)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at l
    omega
  have eq : E = ends T := inter_eq_left.mpr
    (fun j g => mem_erase.mpr ⟨fun e => pos (e ▸ g),mem_univ _⟩)
  have sc : S.card = 5 := by
    unfold S;rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,hk]
  have inc : E ⊆ S := inter_subset_right
  have A : Paint F E (insert (C (t+1)) (afford D C U t)) := by
    have out : C (t+1) ∉ afford D C U t :=
      fun e => c.out _ (mem_sdiff.mp (mem_filter.mp e).1).1
    apply paint (C t) (by rw [card_insert_of_notMem out];have := card_le_card inc;omega)
    intro j hj x hx
    have e : D.Adj (C t) x := (mem_insert.mp hx).elim
      (fun a => a.symm ▸ c.arc _) (fun b => (mem_filter.mp b).2)
    exact endOption q (mem_inter.mp hj).1 (fun g => by
      obtain rfl := mem_singleton.mp g;exact o _ _ e e) (fun _ _ _ => e)
  have pred : D.Adj (C (t-1)) (C t) := by simpa using c.arc (t-1)
  have B : Paint F (S \ E) {C (t-1)} := by
    apply paint (C t) (by rw [card_singleton,card_sdiff_of_subset inc,eq];omega)
    intro j hj x hx
    obtain rfl := mem_singleton.mp hx
    have ns : j ∉ ends T := by rw [← eq];exact (mem_sdiff.mp hj).2
    obtain ⟨u,e⟩ := memEnd ns
    have ueq := (h _ _ e).resolve_left (mem_erase.mp (mem_sdiff.mp hj).1).1
    refine mem_filter.mpr ⟨mem_univ _,?_,fun l hl => ⟨fun _ => pred,?_⟩⟩
    · rintro ⟨l,_,ne⟩
      have nt : t ≠ t-1 := (show ∀ a : Fin 5, a ≠ a-1 by decide) t
      exact nt (c.inj ne)
    intro y
    have le := (m l hl).trans ueq.symm
    exact (ht.1 _ _ e (le ▸ y)).elim
  have dis : Disjoint (insert (C (t+1)) (afford D C U t)) {C (t-1)} := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain rfl := mem_singleton.mp hy
    exact (mem_insert.mp hx).elim
      (c.inj.ne ((show ∀ a : Fin 5, a-1 ≠ a+1 by decide) t))
      (fun e => c.out _ (mem_sdiff.mp (mem_filter.mp e).1).1)
  have b := paintUnion A B dis
  rw [union_sdiff_of_subset inc] at b
  exact finish q ind b


theorem fiveUniform [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : U.card = 2*k-5)
    (n : (zeroes D C U).card = 0) :
    5 ≤ (U.filter (fun u => down D C u = 1)).card := by
  let W := univ.image C
  have mem (t) : C t ∈ W := mem_image_of_mem _ (mem_univ _)
  have j : Joined D U W := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro x m
      obtain ⟨y,_,rfl⟩ := mem_image.mp m
      exact c.out _
    intro u m y h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact c.join _ m _
  have pos : Positive D true U W := by
    intro u m
    have d : 0 < down D C u := by
      by_contra! e
      have := card_pos.mpr (show (zeroes D C U).Nonempty from
        ⟨u,mem_filter.mpr ⟨m,by omega⟩⟩)
      omega
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < (sites D C u).card from d)
    exact ⟨_,mem t,(memSites ..).mp h⟩
  obtain ⟨f,fi,fs⟩ := siteMatch ht o bad leaf hk tr (by omega) j pos
  have act (t) : C t ∈ active D true W :=
    mem_filter.mpr ⟨mem _,_,mem _,c.arc t⟩
  suffices (univ : Finset (Fin 5)).card ≤ (U.filter (fun u => down D C u = 1)).card by simpa using this
  apply card_le_card_of_injOn (fun i => f (C i))
  · intro i _
    obtain ⟨a,b⟩ := fs _ (act i)
    have eq : sites D C (f (C i)) = {i} := by
      ext v
      rw [memSites,mem_singleton]
      exact (b _ (mem v)).trans c.inj.eq_iff
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,by rw [← siteCard,eq,card_singleton]⟩
  exact fun _ _ _ _ e => c.inj (fi (act _) (act _) e)

theorem sevenExact [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : U.card = 2*k-5)
    (cheap : bill D C U + (zeroes D C U).card ≤ 7) : ContainsSubdigraph D T := by
  by_contra bad
  have edge : T.Adj p z := leaf.sense _ rfl
  have arc : ∃ i j, T.Adj i j := ⟨p,z,edge⟩
  have lt : (ends T).card < k := by
    have l : ends T ⊂ univ := ⟨subset_univ _,fun h => notEnd edge (h (mem_univ _))⟩
    simpa using card_lt_card l
  obtain ⟨f,h⟩ := getBase (by omega) ht o (U := U) (by omega)
    (fun i m j n e => (fromRel_adj ..).mpr ⟨e,tr.2 _ m _ n e⟩) (major D C)
  let w (u : ↥U) := defects D C u
  let A := layer w 1
  let R := layer w 2
  obtain ⟨d,a,J,jn,b⟩ := sinks ht o bad c h (by omega)
  have dl : 5 ≤ bill D C U := by omega
  obtain ⟨m,lowh,extra⟩ := lowFloor ht o bad leaf hk c tr sz (by omega)
  have eq := topCount D C U
  have high := chargeHigh D C U
  have lo : (low D C U).card ≤ ∑ u ∈ low D C U, down D C u := by
    simpa using (sum_le_sum (s := low D C U)
      (fun u h => (show 1 ≤ down D C u from (mem_filter.mp h).2.1)))
  have many : 5 ≤ (zeroes D C U).card + (low D C U).card := by omega
  have large : 6 ≤ k := by
    by_contra! q
    have t : top D C U = ∅ := card_eq_zero.mp (by omega)
    rw [t,sum_empty] at high
    have n : (zeroes D C U).card = 0 := by omega
    have un := fiveUniform ht o bad leaf hk c tr sz n
    have same := eq_of_subset_of_card_le
      (show U.filter (fun u => down D C u = 1) ⊆ U from filter_subset _ _) (by omega)
    have cost : bill D C U ≤ U.card := by
      have y := sum_le_card_nsmul U (defects D C) 1 (by
        intro u hu
        have := (mem_filter.mp (show u ∈ U.filter (fun t => down D C t = 1) by
          rw [same];exact hu)).2
        unfold defects;omega)
      simpa [bill] using y
    omega
  have floor : 3 ≤ (ends T).card := by omega
  by_cases three : (ends T).card = 3
  · apply bad
    apply threeEnds ht c tr arc three (by omega) (card_pos.mp (by omega))
    · rw [offTop];omega
    exact affordEach ht o bad leaf hk c tr sz (by omega)
  have cap := fullCount D C U
  by_cases n : (full D C U).Nonempty
  · by_cases u : (ends T).card = 4
    · exact bad (fourEnds ht o c tr arc u (by omega) n many)
    exact bad (fiveEnds ht c tr (by omega) (by omega) n)
  have y : (full D C U).card = 0 := by by_contra! g; exact n (card_pos.mp (by omega))
  have k6 : k = 6 := by omega
  have size : A.card + R.card = bill D C U :=
    (layers w (fun u => (majorityCount c o u).2)).1.trans (billEq D C U).symm
  have mc : (zeroes D C U).card + (full D C U).card + A.card = U.card := mixedCount D C U
  have zero : R.card = 0 := by omega
  have small (u) (m : u ∈ U) : defects D C u ≤ 1 := by
    by_contra! no
    have e : R.Nonempty := ⟨⟨u,m⟩,mem_filter.mpr ⟨mem_univ _,no⟩⟩
    exact (ne_of_gt (card_pos.mpr e)) zero
  change 5 + J.card ≤ used T f A J + 1 + R.card at b
  rw [zero,add_zero] at b
  obtain ⟨i,e⟩ := centralSix ht k6 h A J jn b
  have sub : costArcs T f (major D C) A J ⊆ arrows T univ univ := filter_subset _ _
  have l := (usedBound h A J).trans (card_le_card sub)
  obtain ⟨u,out⟩ := fourth c o many small
  have := card_pos.mpr jn
  exact bad (starSix ht o (by omega) k6 e (by omega) c out)


theorem seven [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (leaf : Bundle T {z} p true) (hk : 2 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (cheap : bill D C U + (zeroes D C U).card ≤ 7) : ContainsSubdigraph D T := by
  obtain ⟨X,sub,b⟩ := exists_subset_card_eq sz
  have h : Ring D X C := ⟨c.inj,fun i m => c.out i (sub m),c.arc,fun _ m => c.join _ (sub m)⟩
  by_cases small : k = 2
  · obtain ⟨q,t⟩ := pairInfo h (restrictTour tr sub) o 0
    obtain ⟨f,i,_,e⟩ := place hk ht (by omega : (pair C X 0).card = 2*k-2) q
    exact ⟨f,i,e⟩
  apply sevenExact ht o leaf (by omega) h (restrictTour tr sub) b
  exact le_trans (Nat.add_le_add (sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _))
    (card_le_card (filter_subset_filter _ sub))) cheap

theorem bothSeven [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    {b : Bool} (leaf : Bundle T {z} p b) (hk : 2 ≤ k)
    (c : Ring (turned D b) U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (cheap : bill (turned D b) C U + (zeroes (turned D b) C U).card ≤ 7) :
    ContainsSubdigraph D T := by
  have ht' : IsOrientedTree (turned T b) :=
    ⟨turnedAsym ht.1 b,by rw [sameShadow];exact ht.2⟩
  have f : Bundle (turned T b) {z} p true :=
    ⟨leaf.ne,leaf.root,by rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  obtain ⟨g,gi,ge⟩ := seven ht' (turnedAsym o b) f hk c (reverseTour tr b) sz cheap
  refine ⟨g,gi,?_⟩
  cases b
  · exact fun i j => ge j i
  exact ge

theorem confined [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (r : Ring D U C) (tr : Tour D.Adj U) (size : U.card = 2*k-5) (i : Fin 5)
    (sub : X ⊆ pair C U i)
    (closed : ∀ u ∈ X, ∀ v ∈ insert (C i) (zeroes D C U ∪ cov D C U i),
      D.Adj u v → v ∈ X) (u : V) (m : u ∈ X) :
    ∃ v ∈ X, v ∈ parents D T {z} p (pair C U i) ∧ D.Adj u v := by
  obtain ⟨tour,sz⟩ := pairInfo r tr o i
  obtain ⟨v,h,e⟩ := parentArc ht bad leaf hk tour (by omega) u (sub m)
  exact ⟨v,closed u m v (visible ht bad leaf r i h) e,h,e⟩

omit [Fintype V] in
theorem cycleThree (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (size : X.card = 3) (h : ∀ u ∈ X, ∃ v ∈ X, D.Adj u v) :
    ∃ a b c, X = {a,b,c} ∧ D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨b,hb,e⟩ := h a ha
  obtain ⟨c,hc,g⟩ := h b hb
  have ab : a ≠ b := by rintro rfl;exact o _ _ e e
  have bc : b ≠ c := by rintro rfl;exact o _ _ g g
  have ac : a ≠ c := by rintro rfl;exact o _ _ e g
  have eq : X = {a,b,c} := (eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) (by simp [size,ab,bc,ac])).symm
  refine ⟨a,b,c,eq,e,g,?_⟩
  obtain ⟨d,hd,t⟩ := h c hc
  rw [eq] at hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact t
  · exact (o _ _ g t).elim
  exact (o _ _ t t).elim

theorem trio [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (bad : ¬ContainsSubdigraph D T) (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (r : Ring D U C) (tr : Tour D.Adj U) (size : U.card = 2*k-5) (i : Fin 5)
    (none : (first D C U i).card = 0) (eq : (zeroes D C U ∪ cov D C U i).card = 3) :
    ∃ a b c, zeroes D C U ∪ cov D C U i = {a,b,c} ∧
      D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  apply cycleThree o eq
  let X := zeroes D C U ∪ cov D C U i
  have sub : X ⊆ U := union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
  have cl (u) (m : u ∈ X) (v) (n : v ∈ insert (C i) X) (e : D.Adj u v) : v ∈ X := by
    refine (mem_insert.mp n).resolve_left ?_
    rintro rfl
    rcases mem_union.mp m with g|g
    · have s : 0 < down D C u := card_pos.mpr ⟨i,(memSites ..).mpr e⟩
      exact (ne_of_gt s) (mem_filter.mp g).2
    exact (not_le_of_gt (card_pos.mpr (show (first D C U i).Nonempty from
      ⟨u,mem_filter.mpr ⟨g,e⟩⟩))) none.le
  intro u m
  obtain ⟨v,n,_,a⟩ := confined ht o bad leaf hk r tr size i
    (fun _ h => mem_insert_of_mem (mem_insert_of_mem (sub h))) cl u m
  exact ⟨v,n,a⟩

def Screen (D : Digraph V) (T : Digraph (Fin k)) :=
  ∀ (b : Bool) (z p : Fin k), Bundle T {z} p b → ∀ U : Finset V, ∀ C : Fin 5 → V,
    Ring (turned D b) U C → Tour D.Adj U → 2*k-5 ≤ U.card →
    8 ≤ bill (turned D b) C U + (zeroes (turned D b) C U).card

theorem screen [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (hk : 2 ≤ k) (o : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (bad : ¬ContainsSubdigraph D T) : Screen D T := by
  intro b z p l U C r t sz
  by_contra! n
  exact bad (bothSeven ht o l hk r t sz (by omega))


theorem twoGood (ht : IsOrientedTree T) (bad : ¬ContainsSubdigraph D T)
    (leaf : Bundle T {z} p true) (c : Ring D U C) {i j : Fin 5} (diff : i ≠ j)
    {g h : Fin k → V} (a : Core D T {z} (insert (C i) U) g)
    (b : Core D T {z} (insert (C j) U) h) (same : g p = h p) :
    g p ∈ zeroes D C U := by
  have lock (t : Fin 5) (f : Fin k → V) (q : Core D T {z} (insert (C t) U) f)
      (u : V) (e : D.Adj (f p) u) : u ∈ insert (C t) U := by
    by_contra n
    have z' := vacant ht leaf bad q {u} (by
      intro x m; obtain rfl := mem_singleton.mp m
      rintro ⟨a,h,rfl⟩;exact n (q.loc a h))
    simp [sign,e] at z'
  have both (x : V) (m : x ∈ insert (C i) U) (n : x ∈ insert (C j) U) : x ∈ U := by
    by_contra e
    exact c.inj.ne diff (((mem_insert.mp m).resolve_right e).symm.trans
      ((mem_insert.mp n).resolve_right e))
  refine mem_filter.mpr ⟨both _ (a.loc p leaf.root) (same.symm ▸ b.loc p leaf.root),?_⟩
  rw [← siteCard,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro t m
  have e := (memSites ..).mp m
  exact c.out t (both _ (lock i g a _ e) (lock j h b _ (same ▸ e)))

section ManyLeaves
variable {L : Set (Fin k)} {a : ↥L → Fin k} {H : Finset V}

theorem openLeaves [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (f : Family T L a (fun _ => true))
    (hk : 2 ≤ k-L.ncard) (tr : Tour D.Adj H) (size : 2*(k-L.ncard)-2 ≤ H.card)
    (room : ∀ u ∈ H, ∃ X : Finset V, L.ncard ≤ X.card ∧ ∀ v ∈ X, v ∉ H ∧ D.Adj u v) :
    ContainsSubdigraph D T := by
  by_contra bad
  obtain ⟨g,q⟩ := forestCore ht hk size tr
  obtain ⟨S,m,B,_,l,h⟩ := familyCut ht bad f q (W := univ \ H) (Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
  obtain ⟨z,n⟩ := m
  obtain ⟨X,xc,x⟩ := room _ (q.loc _ (f.parent z))
  have sub : X ⊆ B := fun v b =>
    h z n v (mem_sdiff.mpr ⟨mem_univ _,(x _ b).1⟩) (x _ b).2
  have p' : S.card ≤ L.ncard := by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]; exact card_le_univ S
  exact (not_le_of_gt l) (p'.trans (xc.trans (card_le_card sub)))

theorem pairLeaves [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (f : Family T L a (fun _ => true)) (hk : 2 ≤ k-L.ncard)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (R : Finset V) (sub : R ⊆ U) (small : R.card+1 ≤ 2*L.ncard)
    (enough : L.ncard ≤ (zeroes D C U).card)
    (many : ∀ u ∈ U, u ∉ R → L.ncard + 2 ≤ down D C u) : ContainsSubdigraph D T := by
  let H := pair C U 0 \ R
  obtain ⟨t,h⟩ := pairInfo c tr o 0
  have b : zeroes D C U ⊆ R := by
    intro u m
    obtain ⟨v,l⟩ := mem_filter.mp m
    by_contra n
    have := many u v n
    omega
  have rh : R ⊆ pair C U 0 := fun _ m => mem_insert_of_mem (mem_insert_of_mem (sub m))
  have sc : 2*(k-L.ncard)-2 ≤ H.card := by
    rw [show H = pair C U 0 \ R from rfl,card_sdiff_of_subset rh]
    omega
  apply openLeaves ht f hk (restrictTour t sdiff_subset) sc
  intro u m
  obtain ⟨u',out⟩ := mem_sdiff.mp m
  by_cases n : u ∈ U
  · let I := sites D C u \ {0,0+1}
    refine ⟨I.image C,?_,?_⟩
    · rw [card_image_of_injective _ c.inj]
      have := many u n out
      rw [← siteCard] at this
      have z := le_card_sdiff ({0,0+1} : Finset (Fin 5)) (sites D C u)
      unfold I
      simp at z ⊢
      omega
    intro v y
    obtain ⟨j,hj,rfl⟩ := mem_image.mp y
    obtain ⟨l,g⟩ := mem_sdiff.mp hj
    refine ⟨fun z => g ?_,(memSites ..).mp l⟩
    simpa [pair,c.inj.eq_iff,c.out] using (mem_sdiff.mp z).1
  refine ⟨zeroes D C U,enough,?_⟩
  intro v y
  refine ⟨fun l => (mem_sdiff.mp l).2 (b y),?_⟩
  obtain ⟨m',zero⟩ := mem_filter.mp y
  have all (i : Fin 5) : D.Adj (C i) v := by
    apply (c.join v m' i).resolve_left
    intro e
    have a' : 0 < down D C v := card_pos.mpr ⟨i,(memSites ..).mpr e⟩
    omega
  simp [pair,n] at u'
  rcases u' with rfl|rfl <;> exact all _
end ManyLeaves



end BurrGA.Delta
namespace BurrGA.Epsilon
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}

def fee (n : ℕ) := max 1 (2*n-2)

def Apart (T : Digraph (Fin k)) (A B : Finset (Fin k)) :=
  ∀ i ∈ A, ∀ j ∈ B, ¬T.Adj i j ∧ ¬T.Adj j i

def Split (T : Digraph (Fin k)) (S : Finset (Fin k)) :=
  ∃ A B : Finset (Fin k), A.Nonempty ∧ B.Nonempty ∧ B.card ≤ A.card ∧
    A ∪ B = S ∧ Disjoint A B ∧ Apart T A B

structure Part (D : Digraph V) (T : Digraph (Fin k)) (A : Finset (Fin k))
    (X : Finset V) (f : Fin k → V) : Prop where
  inj : Set.InjOn f A
  loc : ∀ i ∈ A, f i ∈ X
  arcs : ∀ i ∈ A, ∀ j ∈ A, T.Adj i j → D.Adj (f i) (f j)

theorem corePart (h : Part D T (univ \ K) X f) : Core D T (↑K) X f := by
  have e (i) (n : i ∉ K) : i ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _,n⟩
  exact ⟨fun _ a _ b => h.inj (e _ a) (e _ b),fun _ a => h.loc _ (e _ a),
    fun _ a _ b => h.arcs _ (e _ a) _ (e _ b)⟩

theorem onPart [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (tr : Tour D.Adj X) (sz : fee A.card ≤ X.card) :
    ∃ f, Part D T A X f := by
  let S := univ \ A
  have e : S.card = k-A.card := by simp [S,card_sdiff_of_subset]
  unfold fee at sz
  obtain ⟨g,h⟩ := kernel ht tr (card_pos.mp (by omega))
    (S := S) (by omega) (by omega)
  have m (i) (a : i ∈ A) : i ∉ S := fun n => (mem_sdiff.mp n).2 a
  exact ⟨g,fun _ a _ b => h.inj (m _ a) (m _ b),
    fun _ a => h.loc _ (m _ a),fun _ a _ b => h.arcs _ (m _ a) _ (m _ b)⟩

theorem splice (h : Part D T A X f) (q : Part D T B (X \ A.image f) g)
    (sep : Apart T A B) : ∃ l, Part D T (A ∪ B) X l := by
  have diff (i) (a : i ∈ A) (j) (b : j ∈ B) : f i ≠ g j := fun e =>
    (mem_sdiff.mp (q.loc j b)).2 (mem_image.mpr ⟨i,a,e⟩)
  refine ⟨fun i => if i ∈ A then f i else g i,?_,?_,?_⟩
  · intro i hi j hj e
    by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp only [a,b,if_pos] at e
    · exact h.inj a b e
    · exact (diff i a j ((mem_union.mp hj).resolve_left b) e).elim
    · exact (diff j b i ((mem_union.mp hi).resolve_left a) e.symm).elim
    exact q.inj ((mem_union.mp hi).resolve_left a) ((mem_union.mp hj).resolve_left b) e
  · intro i m;split
    · exact h.loc _ ‹_›
    next n => exact (mem_sdiff.mp (q.loc _ ((mem_union.mp m).resolve_left n))).1
  intro i hi j hj e
  by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp only [a,b,if_pos]
  · exact h.arcs _ a _ b e
  · exact ((sep i a j ((mem_union.mp hj).resolve_left b)).1 e).elim
  · exact ((sep j b i ((mem_union.mp hi).resolve_left a)).2 e).elim
  exact q.arcs _ ((mem_union.mp hi).resolve_left a) _ ((mem_union.mp hj).resolve_left b) e

theorem twoParts [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (tr : Tour D.Adj X) (sep : Apart T A B)
    (size : max (fee A.card) (A.card + fee B.card) ≤ X.card) :
    ∃ l, Part D T (A ∪ B) X l := by
  obtain ⟨f,h⟩ := onPart ht tr (A := A) (by omega)
  have z := le_card_sdiff (A.image f) X
  have : (A.image f).card ≤ A.card := card_image_le
  obtain ⟨g,q⟩ := onPart ht (restrictTour tr sdiff_subset) (A := B)
    (by omega : fee B.card ≤ (X \ A.image f).card)
  exact splice h q sep

theorem save [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (tr : Tour D.Adj X) (split : Split T (univ \ K))
    (sz : max 2 (2*(k-K.card)-4) ≤ X.card) (tri : k-K.card = 3 → 3 ≤ X.card) :
    ∃ f, Core D T (↑K) X f := by
  obtain ⟨A,B,a,b,ord,u,d,w⟩ := split
  have h := card_union_of_disjoint d
  rw [u,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
  have := card_pos.mpr a
  have := card_pos.mpr b
  obtain ⟨l,q⟩ := twoParts ht tr w (by unfold fee; omega)
  rw [u] at q
  exact ⟨l,corePart q⟩

theorem cutCount (ns : ¬ Split T S) (ne : S.Nonempty) :
    S.card ≤ (arrows T S S).card + 1 := by
  let score (A : Finset (Fin k)) := A ⊆ S ∧ A.card ≤ (arrows T A A).card + 1
  let F := S.powerset.filter score
  obtain ⟨v,m⟩ := ne
  have q : {v} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
    singleton_subset_iff.mpr m,by simp⟩
  obtain ⟨A,ha,big⟩ := exists_max_image F card ⟨_,q⟩
  obtain ⟨_,sub,sz⟩ := mem_filter.mp ha
  by_cases a : A = S
  · exact a ▸ sz
  have p : A.Nonempty := card_pos.mp (by simpa using big _ q)
  have b : (S \ A).Nonempty := sdiff_nonempty.mpr (fun t => a (Subset.antisymm sub t))
  have d : Disjoint A (S \ A) := disjoint_left.mpr (fun _ h l => (mem_sdiff.mp l).2 h)
  have e := union_sdiff_of_subset sub
  exfalso
  apply ns
  have cut : Apart T A (S \ A) := by
    intro i hi j hj
    obtain ⟨l,n⟩ := mem_sdiff.mp hj
    let B := insert j A
    have more (x y : Fin k) (tx : x ∈ B) (ty : y ∈ B)
        (ne : x ∉ A ∨ y ∉ A) (arc : T.Adj x y) : False := by
      have gt : arrows T A A ⊂ arrows T B B := by
        constructor
        · rintro ⟨u,v⟩ z
          obtain ⟨r,s,t⟩ := (memArrow ..).mp z
          exact (memArrow ..).mpr ⟨mem_insert_of_mem r,mem_insert_of_mem s,t⟩
        intro c
        obtain ⟨r,s,_⟩ := (memArrow ..).mp (c ((memArrow ..).mpr ⟨tx,ty,arc⟩))
        exact ne.elim (fun a => a r) (fun a => a s)
      have cnt := card_lt_card gt
      have bs : B ⊆ S := insert_subset l sub
      have bc : B.card = A.card+1 := card_insert_of_notMem n
      have := big B (mem_filter.mpr ⟨mem_powerset.mpr bs,bs,by omega⟩)
      omega
    exact ⟨more i j (mem_insert_of_mem hi) (mem_insert_self _ _) (.inr n),
      more j i (mem_insert_self _ _) (mem_insert_of_mem hi) (.inl n)⟩
  rcases le_total (S \ A).card A.card with h|h
  · exact ⟨_,_,p,b,h,e,d,cut⟩
  exact ⟨_,_,b,p,h,(union_comm ..).trans e,d.symm,fun i hi j hj => (cut j hj i hi).symm⟩


theorem tallyOutside (ht : IsOrientedTree T) (small : K.card < k)
    (ns : ¬Split T (univ \ K)) :
    (arrows T univ K).card + (arrows T K (univ \ K)).card ≤ K.card := by
  let A := univ \ K
  have ca : A.card = k-K.card := by simp [A,card_sdiff_of_subset]
  have n := cutCount ns (card_pos.mp (by omega : 0 < A.card))
  let R := arrows T univ K
  let B := arrows T K A
  let E := arrows T A A
  have d : Disjoint R B := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ x y
    exact (mem_sdiff.mp ((memArrow ..).mp y).2.1).2 ((memArrow ..).mp x).2.1
  have e : Disjoint (R ∪ B) E := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ x y
    obtain ⟨a,b,_⟩ := (memArrow ..).mp y
    rcases mem_union.mp x with h|h
    · exact (mem_sdiff.mp b).2 ((memArrow ..).mp h).2.1
    exact (mem_sdiff.mp a).2 ((memArrow ..).mp h).1
  have h : R ∪ B ∪ E ⊆ arrows T univ univ := by
    rintro ⟨i,j⟩ h
    refine (memArrow ..).mpr ⟨mem_univ _,mem_univ _,?_⟩
    simp only [mem_union] at h
    rcases h with (h|h)|h <;> exact ((memArrow ..).mp h).2.2
  have q := card_le_card h
  rw [card_union_of_disjoint e,card_union_of_disjoint d] at q
  have t := allArrows ht (by omega)
  change E.card + 1 ≥ A.card at n
  change R.card + B.card ≤ K.card
  omega

noncomputable def preds (T : Digraph (Fin k)) (i : Fin k) :=
  univ.filter (fun j => T.Adj j i)

theorem someIn (ht : IsOrientedTree T) (hk : 2 ≤ k) (m : i ∈ ends T) :
    (preds T i).Nonempty := by
  have ex : ∃ j : Fin k, i ≠ j := by
    by_contra! h
    have e : (univ : Finset (Fin k)) ⊆ {i} := fun j _ => mem_singleton.mpr (h j).symm
    have := card_le_card e
    simp at this
    omega
  obtain ⟨j,l⟩ := ex
  obtain ⟨v,h⟩ := Reachable.nonempty_neighborSet_left l (ht.2.1 i j)
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,((fromRel_adj ..).mp h).2.resolve_left
    ((mem_filter.mp m).2 v)⟩⟩

theorem endsSplit (ht : IsOrientedTree T) (hk : 2 ≤ k) (small : K.card < k)
    (sub : K ⊆ ends T) (m : i ∈ K) (g : 2 ≤ (preds T i).card) :
    Split T (univ \ K) := by
  by_contra h
  have q := tallyOutside ht small h
  rw [arrowCols] at q
  have t (j) (a : j ∈ K) : 1 ≤ (preds T j).card := card_pos.mpr (someIn ht hk (sub a))
  have u := sum_lt_sum t (show ∃ j ∈ K, 1 < (preds T j).card from ⟨i,m,g⟩)
  simp only [sum_const,smul_eq_mul,mul_one,preds] at u
  omega

noncomputable def dues (D : Digraph V) (C : Fin 5 → V) (v : V) :=
  defects D C v + if down D C v = 0 then 1 else 0

theorem fees (D : Digraph V) (C : Fin 5 → V) (U : Finset V) :
    (∑ u ∈ U, dues D C u) = bill D C U + (zeroes D C U).card := by
  simp only [dues,sum_add_distrib,bill,zeroes,card_filter]

theorem chooseStock (D : Digraph V) (C : Fin 5 → V) (U : Finset V) {a : ℕ}
    (sz : a ≤ (top D C U).card)
    {t : ℕ} (price : bill D C U + (zeroes D C U).card + a ≤ U.card + t) :
    ∃ X ⊆ top D C U, a ≤ X.card ∧
      (∑ i, (X.filter (fun u => ¬D.Adj u (C i))).card) ≤ t := by
  by_cases n : a ≤ (full D C U).card
  · refine ⟨full D C U,fun u m => mem_filter.mpr ⟨(mem_filter.mp m).1,?_⟩,n,?_⟩
    · have := (mem_filter.mp m).2;omega
    have e (i : Fin 5) : (full D C U).filter (fun u => ¬D.Adj u (C i)) = ∅ :=
      eq_empty_of_forall_notMem (fun u m => (mem_filter.mp m).2 (siteFull (mem_filter.mp m).1 i))
    simp [e]
  have sub : full D C U ⊆ top D C U := by
    intro u m
    obtain ⟨b,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨b,by omega⟩
  obtain ⟨X,h,m,z⟩ := exists_subsuperset_card_eq sub (le_of_not_ge n) sz
  refine ⟨X,m,z.ge,?_⟩
  have xu : X ⊆ U := m.trans (filter_subset _ _)
  have q : top D C X = X := filter_eq_self.mpr (fun u hu => (mem_filter.mp (m hu)).2)
  have g := offTop D C X
  rw [q] at g
  rw [g]
  have a' : (∑ u ∈ X, (5-down D C u)) = ∑ u ∈ X, dues D C u := by
    apply sum_congr rfl
    intro u b
    have := (mem_filter.mp (m b)).2
    unfold dues defects;split_ifs <;> omega
  rw [a']
  have d (u) (b : u ∈ U \ X) : 1 ≤ dues D C u := by
    obtain ⟨v,w⟩ := mem_sdiff.mp b
    have e : down D C u ≠ 5 := fun e => w (h (mem_filter.mpr ⟨v,e⟩))
    have := downCap D C u
    unfold dues defects;split_ifs <;> omega
  have y := sum_le_sum d
  simp only [sum_const,smul_eq_mul,mul_one] at y
  have := sum_sdiff xu (f := dues D C)
  rw [fees D C U] at this
  have := card_sdiff_add_card_eq_card xu
  omega


variable [Fintype V]
structure Frame (D : Digraph V) (T : Digraph (Fin k)) (U : Finset V) (C : Fin 5 → V) : Prop where
  ht : IsOrientedTree T
  o : ∀ x y, D.Adj x y → ¬ D.Adj y x
  bad : ¬ContainsSubdigraph D T
  c : Ring D U C
  tr : Tour D.Adj U
  sz : U.card = 2*k-5
  leaf : ∃ z p, Bundle T {z} p true
  price : bill D C U + (zeroes D C U).card ≤ 8
  hk : 3 ≤ k

theorem facts [keyTour : Fact TournamentInput] (h : Frame D T U C) :
    5 ≤ bill D C U ∧ (zeroes D C U).card ≤ 3 ∧
    5 + (low D C U).card ≤ (ends T).card + bill D C U ∧
    (2 ≤ (zeroes D C U).card ∨ 5 ≤ (low D C U).card) ∧
    (3 ≤ (zeroes D C U).card ∨ 3 ≤ (low D C U).card) ∧
    6 ≤ k := by
  have hk := h.hk
  have sz := h.sz
  have price := h.price
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨f,a⟩ := getBase (by omega) h.ht h.o (U := U) (by omega)
    (fun i m j n ne => (fromRel_adj ..).mpr ⟨ne,h.tr.2 _ m _ n ne⟩) (major D C)
  obtain ⟨d,s,_⟩ := sinks h.ht h.o h.bad h.c a (by omega)
  have l := lowFloor h.ht h.o h.bad e hk h.c h.tr sz
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  by_contra! small
  have tc := topCount D C U
  have deal : 8 ≤ bill D C U + (zeroes D C U).card := by
    by_contra! n
    exact h.bad (sevenExact h.ht h.o e hk h.c h.tr sz (by omega))
  have short : (zeroes D C U).card ≠ 3 := by
    intro b
    · have q : bill D C U ≤ 2 * (U.card - (zeroes D C U).card) := by
        have sub : zeroes D C U ⊆ U := filter_subset _ _
        have a := sum_sdiff sub (f := defects D C)
        have n : (∑ u ∈ zeroes D C U, defects D C u) = 0 :=
          sum_eq_zero (fun u m => by simp [defects,(mem_filter.mp m).2])
        have t := sum_le_card_nsmul (U \ zeroes D C U) (defects D C) 2 (by
          intro i _;unfold defects;omega)
        rw [n,add_zero] at a
        rw [a,card_sdiff_of_subset sub,smul_eq_mul] at t
        unfold bill;omega
      omega
  have topEq : top D C U = ∅ := card_eq_zero.mp (by omega)
  have high := chargeHigh D C U
  rw [topEq,sum_empty] at high
  have z' : (zeroes D C U).card = 0 := by omega
  have m := fiveUniform h.ht h.o h.bad e hk h.c h.tr sz z'
  have same := eq_of_subset_of_card_le
    (show U.filter (fun u => down D C u = 1) ⊆ U from filter_subset _ _) (by omega)
  have cost : bill D C U ≤ U.card := by
    have q := sum_le_card_nsmul U (defects D C) 1 (by
      intro u hu
      have := (mem_filter.mp (show u ∈ U.filter (fun t => down D C t = 1) by
        rw [same];exact hu)).2
      unfold defects;omega)
    simpa [bill] using q
  omega

theorem affordAll [keyTour : Fact TournamentInput] (h : Frame D T U C) (i : Fin 5) : 3 ≤ (afford D C U i).card := by
  obtain ⟨z,p,e⟩ := h.leaf
  let j := i+1
  let l := i+1+1+1
  have f := pairFloor h.ht h.o h.bad e h.hk h.c h.tr h.sz
  have n (x) : 1 ≤ (cov D C U x).card ∨ 3 ≤ (zeroes D C U).card := by
    have r := f x
    have := card_le_card (show first D C U x ⊆ cov D C U x from filter_subset _ _)
    omega
  have a : i ∉ ({j,j+1} : Finset (Fin 5)) ∧ i ∉ ({l,l+1} : Finset (Fin 5)) ∧
      Disjoint ({j,j+1} : Finset (Fin 5)) {l,l+1} := by
    unfold j l; revert i;decide
  have dis : Disjoint (cov D C U j) (cov D C U l) := by
    apply Finset.disjoint_left.mpr
    intro x m t
    obtain ⟨b,q⟩ := mem_filter.mp m
    obtain ⟨v,d⟩ := card_pos.mp (show 0 < (sites D C x).card from (mem_filter.mp b).2.1)
    exact Finset.disjoint_left.mp a.2.2 (q d) ((mem_filter.mp t).2 d)
  let A := cov D C U j ∪ cov D C U l
  have inc (x) (m : x ∈ A) : x ∈ low D C U ∧ i ∉ sites D C x := by
    rcases mem_union.mp m with q|q
    · exact ⟨(mem_filter.mp q).1,fun r => a.1 ((mem_filter.mp q).2 r)⟩
    exact ⟨(mem_filter.mp q).1,fun r => a.2.1 ((mem_filter.mp q).2 r)⟩
  have sep : Disjoint (zeroes D C U) A := Finset.disjoint_left.mpr (fun x b m =>
    (ne_of_gt (mem_filter.mp (inc x m).1).2.1) (mem_filter.mp b).2)
  have sub : zeroes D C U ∪ A ⊆ afford D C U i := by
    intro u m
    have q : u ∈ U ∧ down D C u ≤ 2 ∧ ¬ D.Adj u (C i) := by
      rcases mem_union.mp m with t|t
      · obtain ⟨b,r⟩ := mem_filter.mp t
        exact ⟨b,r.le.trans (by decide),fun y =>
          (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from ⟨i,(memSites ..).mpr y⟩))) r⟩
      obtain ⟨g,k'⟩ := inc u t
      exact ⟨(mem_filter.mp g).1,(mem_filter.mp g).2.2,fun y => k' ((memSites ..).mpr y)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨q.1,fun t =>
      (not_le_of_gt (mem_filter.mp t).2) q.2.1⟩,(h.c.join u q.1 i).resolve_left q.2.2⟩
  have cnt := card_le_card sub
  rw [card_union_of_disjoint sep,show A.card = _ from card_union_of_disjoint dis] at cnt
  have := n j
  have := n l
  have := (f j).1
  have := (f l).1
  omega


omit [Fintype V] in
theorem manyOutside (h : Frame D T U C) (a : X ⊆ U) {t : ℕ}
    (cost : X.card*(X.card-1) + 2*(∑ x ∈ X, down D C x) > 2*(X.card*(t-1))) :
    ∃ u ∈ X, t ≤ (X.filter (D.Adj u)).card + down D C u := by
  by_contra! m
  have d := tally (restrictTour h.tr a)
  have q := sum_le_card_nsmul X (fun u => Beta.degree D.Adj X u + down D C u) (t-1)
    (fun u b => Nat.le_sub_one_of_lt (m u b))
  rw [sum_add_distrib,smul_eq_mul] at q
  rw [sum_const,smul_eq_mul] at d
  omega

theorem manyLeaves [keyTour : Fact TournamentInput] (h : Frame D T U C) {L : Set (Fin k)} {a : ↥L → Fin k}
    (family : Family T L a (fun _ => true)) (hk : 2 ≤ k-L.ncard)
    (size : 2*(k-L.ncard)-2 ≤ (full D C U).card + 1) (t : L.ncard ≤ 5)
    (high : ∃ u ∈ U \ full D C U,
      L.ncard ≤ ((U \ full D C U).filter (D.Adj u)).card + down D C u) : False := by
  let Y := full D C U
  let A := U \ Y
  obtain ⟨u,m,g⟩ := high
  have sub : Y ⊆ U := filter_subset _ _
  have big : 2*(k-L.ncard)-2 ≤ (insert u Y).card := by
    rw [card_insert_of_notMem (mem_sdiff.mp m).2];exact size
  apply h.bad
  apply openLeaves h.ht family hk (restrictTour h.tr (insert_subset (mem_sdiff.mp m).1 sub)) big
  intro v hv
  have out (i) : C i ∉ insert u Y :=
    fun b => h.c.out i (insert_subset (mem_sdiff.mp m).1 sub b)
  rcases mem_insert.mp hv with rfl|b
  · let B := A.filter (D.Adj v)
    let W := (sites D C v).image C
    have d : Disjoint B W := Finset.disjoint_left.mpr (by
      intro x a z
      obtain ⟨i,_,rfl⟩ := mem_image.mp z
      exact h.c.out i (mem_sdiff.mp (mem_filter.mp a).1).1)
    refine ⟨B ∪ W,?_,?_⟩
    · rw [card_union_of_disjoint d,show W.card = down D C v from
        (card_image_of_injective _ h.c.inj).trans (siteCard ..)]
      exact g
    intro y q
    rcases mem_union.mp q with n|n
    · obtain ⟨s,e⟩ := mem_filter.mp n
      exact ⟨fun b => (mem_insert.mp b).elim
        (fun f => by subst y;exact h.o _ _ e e) (mem_sdiff.mp s).2,e⟩
    obtain ⟨i,a,rfl⟩ := mem_image.mp n
    exact ⟨out _,(memSites ..).mp a⟩
  refine ⟨univ.image C,by rw [card_image_of_injective _ h.c.inj,card_univ,Fintype.card_fin];exact t,?_⟩
  intro y q
  obtain ⟨i,_,rfl⟩ := mem_image.mp q
  exact ⟨out _,siteFull b _⟩

theorem fiveLeaves [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (inc : K ⊆ ends T)
    (cnt : K.card = 5) (easy : ∀ i ∈ K, (preds T i).card ≤ 1) : False := by
  have fullcap := fullCount D C U
  have sz := h.sz
  have price := h.price
  by_cases small : 2*(k-5)-2 ≤ (full D C U).card
  · exact h.bad (fiveEnds h.ht h.c h.tr (cnt.ge.trans (card_le_card inc)) small
      (card_pos.mp (by omega)))
  let A := U \ full D C U
  have cnt' : A.card = 8 := by
    unfold A
    rw [card_sdiff_of_subset (show full D C U ⊆ U from filter_subset _ _)]
    omega
  have lo : 5 ≤ ∑ u ∈ A, down D C u := by
    have d := (facts h).1
    have s := sum_sdiff (show full D C U ⊆ U from filter_subset _ _) (f := defects D C)
    have z : (∑ u ∈ full D C U, defects D C u) = 0 := sum_eq_zero
      (fun _ m => by simp [defects,(mem_filter.mp m).2])
    rw [z,add_zero] at s
    unfold bill at d
    rw [← s] at d
    exact d.trans (sum_le_sum (fun u _ => min_le_left ..))
  have high := manyOutside h (show A ⊆ U from sdiff_subset) (t := 5) (by rw [cnt'];omega)
  have edge (i : ↥K) : ∃ p, T.Adj p i := by
    obtain ⟨p,m⟩ := someIn h.ht (by omega) (inc i.property)
    exact ⟨p,(mem_filter.mp m).2⟩
  choose a ha using edge
  have fam : Family T (↑K) a (fun _ => true) := by
    refine ⟨fun i b => notEnd (ha i) (inc b),?_,ha⟩
    intro i j
    constructor
    · intro e
      have d := ((fromRel_adj ..).mp e).2.resolve_left ((mem_filter.mp (inc i.property)).2 _)
      exact card_le_one.mp (easy i i.property) _
        (mem_filter.mpr ⟨mem_univ _,d⟩) _ (mem_filter.mpr ⟨mem_univ _,ha i⟩)
    rintro rfl
    exact (shadow h.ht (ha i)).symm
  have t : (↑K : Set (Fin k)).ncard = 5 := (Set.ncard_coe_finset _).trans cnt
  apply manyLeaves h fam (by omega) (by omega) (by omega)
  rw [t];exact high

theorem manyEnds [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 8 ≤ k) (s : 5 ≤ (ends T).card) : False := by
  obtain ⟨K,inc,cnt⟩ := exists_subset_card_eq s
  by_cases l : ∀ i ∈ K, (preds T i).card ≤ 1
  · exact fiveLeaves h (by omega) inc cnt l
  push Not at l
  obtain ⟨i,m,u⟩ := l
  have sp := endsSplit h.ht (by omega) (by omega) inc m u
  have sz := h.sz
  have price := h.price
  have q := fullCount D C U
  have sub : full D C U ⊆ U := filter_subset _ _
  obtain ⟨g,b⟩ := save h.ht (restrictTour h.tr sub) sp (by omega) (by omega)
  apply h.bad
  apply finish b (fun _ a _ _ e => notEnd e (inc a)) (X := univ.image C)
  apply paint (C 0) (by rw [card_image_of_injective _ h.c.inj,card_univ,Fintype.card_fin,cnt])
  intro i a x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact endOption b (inc a) (fun m => h.c.out j (sub m))
    (fun _ y _ => siteFull (b.loc _ y) j)


theorem soloArc {r : Fin k} (ht : IsOrientedTree T)
    (e : T.Adj r w) (q : Core D T (↑(insert r (ends T) : Finset (Fin k))) X f)
    (bound : (∑ i, (X.filter (fun u => ¬D.Adj u (C i))).card) ≤ 1) :
    ∃ i, Ready D T C f r r i ∧ Ready D T C f r w (i+1) ∧
      3 ≤ (clear D C X \ {i,i+1}).card := by
  let S := clear D C X
  have d := clearBill D C X
  dsimp only at d
  have large : 4 ≤ S.card := by unfold S;have := d.1;omega
  have ok (a) (i) (m : i ∈ S) : Ready D T C f r a i :=
    fun j h _ => (mem_filter.mp m).2 _ (q.loc j h)
  have sz (i : Fin 5) : ({i,i+1} : Finset (Fin 5)).card = 2 := by simp [(distinctSites i).1]
  by_cases h : 5 ≤ S.card
  · obtain ⟨i,m,n⟩ := firstOpen S (by omega)
    exact ⟨i,ok _ _ m,ok _ _ n,by
      change 3 ≤ (S \ _).card
      have := le_card_sdiff ({i,i+1} : Finset (Fin 5)) S;rw [sz] at this;omega⟩
  have m : S.card = 4 := by omega
  obtain ⟨i,eq⟩ := card_eq_one.mp (show (univ \ S).card = 1 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,m])
  have clear' (j) (n : j ≠ i) : j ∈ S := by
    by_contra l
    have u := mem_sdiff.mpr ⟨mem_univ _,l⟩
    rw [eq] at u
    exact n (mem_singleton.mp u)
  have xi : i ∉ S := (mem_sdiff.mp (show i ∈ univ \ S by rw [eq];simp)).2
  have rem (j : Fin 5) : 3 ≤ (S \ {i,j}).card := by
    have a : S \ {i,j} = S \ {j} := by
      ext v; simp;grind
    rw [a];have := le_card_sdiff ({j} : Finset (Fin 5)) S;rw [card_singleton] at this;omega
  by_cases a : Ready D T C f r r i
  · exact ⟨i,a,ok _ _ (clear' _ (distinctSites i).1.symm),rem _⟩
  have b : Ready D T C f r w i := by
    by_contra n
    unfold Ready at a n;push Not at a n
    obtain ⟨j,hj,l,v⟩ := a
    obtain ⟨u,hu,t,y⟩ := n
    have one := d.2 (by unfold S at m;have := d.1;omega) i
    have same := card_le_one.mp one _
      (mem_filter.mpr ⟨q.loc _ hu,y⟩) _ (mem_filter.mpr ⟨q.loc _ hj,v⟩)
    obtain rfl := q.inj hu hj same
    exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _
      (is3Clique_triple_iff.mpr ⟨shadow ht l,shadow ht t,shadow ht e⟩)
  have ne := (show ∀ j : Fin 5, j-1 ≠ j by decide) i
  refine ⟨i-1,ok _ _ (clear' _ ne),by simpa using b,?_⟩
  rw [sub_add_cancel,pair_comm]
  exact rem _

theorem useStar [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)} (h : Frame D T U C)
    (t : Terminal T r w L) (q : Core D T (↑(insert r (ends T) : Finset (Fin k))) X f)
    (sub : X ⊆ top D C U) (sc : (ends T).card ≤ 4)
    (arc : ∃ i, Ready D T C f r r i ∧ Ready D T C f r w (i+1) ∧
      (ends T).card ≤ 1 + L.card + (clear D C X \ {i,i+1}).card) : False := by
  obtain ⟨i,u,v,b⟩ := arc
  have z := terminalSize t
  apply h.bad
  refine starFit h.ht h.c t q (sub.trans (filter_subset _ _)) i u v
    (clear D C X \ {i,i+1}) (by simp) (by simp)
    (fun j m a g => (mem_filter.mp (mem_sdiff.mp g).1).2 j m) b _
    (le_trans (by omega) (affordAll h i)) ?_
  intro x m
  obtain ⟨l,y⟩ := mem_filter.mp m
  exact ⟨(mem_sdiff.mp l).1,fun e => (mem_sdiff.mp l).2 (sub e),y⟩

theorem four [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card = 4) : False := by
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨r,w,L,t⟩ := terminalStar h.ht ⟨p,z,e.sense _ rfl⟩
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have size := h.sz
  have b := h.price
  obtain ⟨X,sub,x,m⟩ := chooseStock D C U (a := 2*(k-5)-2) (t := 1) (by omega) (by omega)
  have card : (insert r (ends T)).card = 5 := by rw [card_insert_of_notMem (notEnd t.arc),s]
  obtain ⟨f,q⟩ := kernel h.ht (restrictTour h.tr (sub.trans (filter_subset _ _)))
    (card_pos.mp (by omega)) (S := insert r (ends T)) (by omega) (by omega)
  obtain ⟨i,a,y,d⟩ := soloArc h.ht t.arc q m
  exact useStar h t q sub s.le ⟨i,a,y,by omega⟩

theorem threeSplit [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)}
    (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card = 3) (t : Terminal T r w L)
    (sp : Split T (univ \ insert r (ends T))) : False := by
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have size := h.sz
  have b := h.price
  obtain ⟨X,sub,x,m⟩ := chooseStock D C U (a := 2*k-11) (t := 2) (by omega) (by omega)
  have card : (insert r (ends T)).card = 4 := by rw [card_insert_of_notMem (notEnd t.arc),s]
  obtain ⟨f,q⟩ := save h.ht (restrictTour h.tr (sub.trans (filter_subset _ _))) sp (by omega) (by omega)
  obtain ⟨i,a,y,d⟩ := chooseArc h.ht t.arc q m
  exact useStar h t q sub (by omega) ⟨i,a,y,by omega⟩


theorem last (ht : IsOrientedTree T) (n : A.Nonempty) :
    ∃ i ∈ A, ∀ j ∈ A, ¬T.Adj i j := by
  by_contra! h
  have d (i) (m : i ∈ A) : 1 ≤ (A.filter (T.Adj i)).card := by
    obtain ⟨j,u,e⟩ := h i m
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨u,e⟩⟩
  have l := acyclic ht (E := arrows T A A) n (fun i j => (memArrow ..).mp)
  rw [arrowRows] at l
  have := sum_le_sum d
  simp only [sum_const,smul_eq_mul,mul_one] at this
  omega

theorem termInput (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (few : (arrows T univ (ends T)).card + 1 < k) :
    ∃ i ∉ ends T, (preds T i).Nonempty ∧ ∀ j, T.Adj i j → j ∈ ends T := by
  have total : k ≤ (arrows T univ univ).card + 1 := by
    by_contra! n
    have sp : Split T univ := by
      by_contra l
      have := cutCount l (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
      rw [card_univ,Fintype.card_fin] at this;omega
    obtain ⟨A,B,⟨i,a⟩,⟨j,b⟩,_,eq,d,s⟩ := sp
    have keep (u v) (m : u ∈ A) (e : (fromRel T.Adj).Adj u v) : v ∈ A := by
      have t : v ∈ A ∪ B := by rw [eq];exact mem_univ _
      exact (mem_union.mp t).resolve_right (fun x =>
        ((fromRel_adj ..).mp e).2.elim (s u m v x).1 (s u m v x).2)
    have q (u v) (p : (fromRel T.Adj).Walk u v) : u ∈ A → v ∈ A := by
      induction p with
      | nil => exact id
      | cons e _ ih => exact fun m => ih (keep _ _ m e)
    exact Finset.disjoint_left.mp d (q i j (Classical.choice (ht.2.1 i j)) a) b
  let P := (univ \ ends T).filter fun j => (preds T j).Nonempty
  have non : P.Nonempty := by
    by_contra l
    have sub : arrows T univ univ ⊆ arrows T univ (ends T) := by
      rintro ⟨i,j⟩ m
      obtain ⟨a,b,e⟩ := (memArrow ..).mp m
      refine (memArrow ..).mpr ⟨a,?_,e⟩
      by_contra n
      exact l ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨b,n⟩,i,mem_filter.mpr ⟨a,e⟩⟩⟩
    have := card_le_card sub
    omega
  obtain ⟨i,p,n⟩ := last ht non
  obtain ⟨a,m⟩ := mem_filter.mp p
  refine ⟨i,(mem_sdiff.mp a).2,m,?_⟩
  intro j e
  by_contra b
  exact n j (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,b⟩,i,mem_filter.mpr ⟨mem_univ _,e⟩⟩) e

theorem threeCap [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)}
    (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card = 3) (t : Terminal T r w L) :
    (preds T r).card + (arrows T univ (ends T)).card ≤ 4 := by
  have card : (insert r (ends T)).card = 4 := by rw [card_insert_of_notMem (notEnd t.arc),s]
  have d := tallyOutside h.ht (K := insert r (ends T)) (by omega) (threeSplit h hk s t)
  rw [arrowCols,sum_insert (notEnd t.arc),card] at d
  rw [arrowCols];unfold preds;omega

theorem threeLight [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card = 3) :
    (∀ j ∈ ends T, (preds T j).card ≤ 1) ∧
    ∃ r w L, Terminal T r w L ∧ (preds T r).card = 1 := by
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨r,w,L,t⟩ := terminalStar h.ht ⟨p,z,e.sense _ rfl⟩
  have a := threeCap h hk s t
  obtain ⟨x,b,m,d⟩ := termInput h.ht (by omega) (by omega)
  have one (j) (q : j ∈ ends T) : 1 ≤ (preds T j).card := card_pos.mpr (someIn h.ht (by omega) q)
  have count : (∑ j ∈ ends T, (preds T j).card) ≤ 4 := by
    rw [arrowCols] at a;exact (Nat.le_add_left _ _).trans a
  have small : ∀ i ∈ ends T, ∀ j ∈ ends T, 1 < (preds T i).card → 1 < (preds T j).card → i = j := by
    intro i u j v t t'
    by_contra n
    have eq : ({i,j} : Finset (Fin k)) ⊆ ends T := insert_subset u (singleton_subset_iff.mpr v)
    have sum := sum_sdiff eq (f := fun u => (preds T u).card)
    rw [sum_pair n] at sum
    have l := sum_le_sum (s := ends T \ {i,j}) (fun u m => one u (mem_sdiff.mp m).1)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset eq,s] at l
    simp [n] at l
    omega
  obtain ⟨y,ex,all⟩ : ∃ y, T.Adj x y ∧ ∀ j, T.Adj x j → 1 < (preds T j).card → j = y := by
    by_cases f : ∃ y, T.Adj x y ∧ 1 < (preds T y).card
    · obtain ⟨y,m,n⟩ := f
      exact ⟨y,m,fun j q l => small j (d _ q) y (d _ m) l n⟩
    obtain ⟨y,p⟩ := memEnd b
    exact ⟨y,p,fun j q l => (f ⟨j,q,l⟩).elim⟩
  let I := univ.filter fun j => j ≠ y ∧ T.Adj x j
  have term : Terminal T x y I := by
    refine ⟨ex,d,by simp [I],?_⟩
    intro j hj i ij
    obtain ⟨n,q⟩ := (mem_filter.mp hj).2
    have v : (preds T j).card ≤ 1 := le_of_not_gt (fun l => n (all j q l))
    exact card_le_one.mp v _ (mem_filter.mpr ⟨mem_univ _,ij⟩) _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  have l := threeCap h hk s term
  rw [arrowCols] at l
  have pos := card_pos.mpr m
  have v := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_one,s] at v
  unfold preds at l pos v one ⊢
  refine ⟨?_,x,y,I,term,by omega⟩
  intro j q
  by_contra! large
  have n := sum_lt_sum one ⟨j,q,large⟩
  rw [sum_const,smul_eq_mul,mul_one,s] at n
  omega


theorem sinkFamily (ht : IsOrientedTree T) (hk : 2 ≤ k)
    (all : ∀ j ∈ ends T, (preds T j).card ≤ 1) :
    ∃ a, Family T (↑(ends T)) a (fun _ => true) := by
  have edge (i : ↥(ends T)) : ∃ p, T.Adj p i := by
    obtain ⟨p,m⟩ := someIn ht hk i.property
    exact ⟨p,(mem_filter.mp m).2⟩
  choose a ha using edge
  refine ⟨a,fun i => notEnd (ha i),?_,ha⟩
  intro i j
  constructor
  · intro e
    have d := ((fromRel_adj ..).mp e).2.resolve_left ((mem_filter.mp i.property).2 _)
    exact card_le_one.mp (all i i.property) _
      (mem_filter.mpr ⟨mem_univ _,d⟩) _ (mem_filter.mpr ⟨mem_univ _,ha i⟩)
  rintro rfl
  exact (shadow ht (ha i)).symm

omit [Fintype V] in
theorem dominant (tr : Tour D.Adj X) (sub : Y ⊆ X)
    (sz : 3 ≤ Y.card) (bad : ∀ y ∈ Y, (X.filter (D.Adj y)).card ≤ 1) :
    Y.card = 3 ∧ ∀ x ∈ X, x ∉ Y → ∀ y ∈ Y, D.Adj x y := by
  have b (y) (m : y ∈ Y) : Beta.degree D.Adj Y y ≤ 1 :=
    (card_le_card (filter_subset_filter _ sub)).trans (bad _ m)
  have t := tally (restrictTour tr sub)
  rw [sum_const,smul_eq_mul] at t
  have v := sum_le_sum b
  rw [sum_const,smul_eq_mul,mul_one] at v
  have high := Nat.le_of_mul_le_mul_left
    (show Y.card*(Y.card-1) ≤ Y.card*2 by omega) (by omega : 0 < Y.card)
  have eq : Y.card = 3 := by omega
  rw [eq] at t v
  refine ⟨eq,?_⟩
  intro x m n y a
  apply (tr.2 _ m _ (sub a) (fun e => n (e.symm ▸ a))).resolve_right
  intro p
  have u : Y.filter (D.Adj y) ⊂ X.filter (D.Adj y) := by
    refine ⟨filter_subset_filter _ sub,fun w =>
      n (mem_filter.mp (w (mem_filter.mpr ⟨m,p⟩))).1⟩
  have l : Beta.degree D.Adj Y y < 1 := (card_lt_card u).trans_le (bad _ a)
  have := sum_lt_sum b ⟨y,a,l⟩
  rw [sum_const,smul_eq_mul,mul_one,eq] at this
  omega

theorem threeStock [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card = 3) :
    ∃ X ⊆ U, 2*(k-4)-2 ≤ X.card ∧ (X \ top D C U).card ≤ 1 ∧
    ∀ u ∈ X, 1 ≤ down D C u ∧
      (3 ≤ down D C u ∨ 2 ≤ ((U \ X).filter (D.Adj u)).card) := by
  let B := U \ top D C U
  let M := low D C U
  have sz := h.sz
  have price := h.price
  have z := topCount D C U
  obtain ⟨_,q,t,_,_,_⟩ := facts h
  have a : M ⊆ B := by
    intro u m
    obtain ⟨e,_,r⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨e,fun y => (not_le_of_gt (mem_filter.mp y).2) r⟩
  have sub : top D C U ⊆ U := filter_subset _ _
  by_cases l : 2*(k-4)-2 ≤ (top D C U).card
  · refine ⟨_,sub,l,by simp,?_⟩
    intro u m
    have d := (mem_filter.mp m).2
    exact ⟨by omega,Or.inl d⟩
  by_cases b : ∃ u ∈ M, 2 ≤ (B.filter (D.Adj u)).card
  · obtain ⟨u,m,e⟩ := b
    obtain ⟨i,n⟩ := mem_sdiff.mp (a m)
    refine ⟨insert u (top D C U),insert_subset i sub,by rw [card_insert_of_notMem n];omega,
      by simp [n],?_⟩
    intro v x
    rcases mem_insert.mp x with rfl|y
    · refine ⟨(mem_filter.mp m).2.1,Or.inr (e.trans (card_le_card ?_))⟩
      intro r d
      obtain ⟨k',o⟩ := mem_filter.mp d
      obtain ⟨j,w⟩ := mem_sdiff.mp k'
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨j,fun p => (mem_insert.mp p).elim
        (fun y => by subst r;exact h.o _ _ o o) w⟩,o⟩
    exact ⟨by have := (mem_filter.mp y).2;omega,Or.inl (mem_filter.mp y).2⟩
  push Not at b
  obtain ⟨cm,dom⟩ := dominant (restrictTour h.tr (show B ⊆ U from sdiff_subset)) a
    (by unfold M;omega) (fun u m => Nat.le_of_lt_succ (b u m))
  have inc : M ⊆ U := filter_subset _ _
  obtain ⟨d,f⟩ := sinkFamily h.ht (by omega) (threeLight h hk s).1
  have y : (↑(ends T) : Set (Fin k)).ncard = 3 := (Set.ncard_coe_finset _).trans s
  exfalso
  apply h.bad
  apply openLeaves h.ht f (by omega) (restrictTour h.tr (show U \ M ⊆ U from sdiff_subset))
    (by rw [card_sdiff_of_subset inc];omega)
  intro u m
  obtain ⟨r,c⟩ := mem_sdiff.mp m
  by_cases e : u ∈ top D C U
  · refine ⟨(sites D C u).image C,?_,?_⟩
    · rw [card_image_of_injective _ h.c.inj,siteCard,y]
      exact (mem_filter.mp e).2
    intro v i
    obtain ⟨j,m,rfl⟩ := mem_image.mp i
    exact ⟨fun w => h.c.out _ (mem_sdiff.mp w).1,(memSites ..).mp m⟩
  exact ⟨M,by omega,fun v l =>
    ⟨fun w => (mem_sdiff.mp w).2 l,dom u (mem_sdiff.mpr ⟨r,e⟩) c _ l⟩⟩


theorem oneMore {L : Set (Fin k)} {a : ↥L → Fin k}
    (ht : IsOrientedTree T) (fam : Family T L a (fun _ => true)) (q : Core D T L X g)
    (room : ∀ i : ↥L, ∃ R : Finset V, L.ncard ≤ R.card + 1 ∧
      ∀ v ∈ R, v ∉ X ∧ D.Adj (g (a i)) v)
    (extra : ∃ i : ↥L, ∃ R : Finset V, L.ncard ≤ R.card ∧
      ∀ v ∈ R, v ∉ X ∧ D.Adj (g (a i)) v) : ContainsSubdigraph D T := by
  by_contra bad
  obtain ⟨S,ne,A,_,l,h⟩ := familyCut ht bad fam q (W := univ \ X)
    (Finset.disjoint_left.mpr (fun _ b => (mem_sdiff.mp b).2))
  have bound (i) (n : i ∈ S) (R : Finset V) (r : ∀ v ∈ R, v ∉ X ∧ D.Adj (g (a i)) v) :
      R.card ≤ A.card :=
    card_le_card (fun v b => h i n v (mem_sdiff.mpr ⟨mem_univ _,(r _ b).1⟩) (r _ b).2)
  obtain ⟨i,b⟩ := ne
  obtain ⟨R,d,e⟩ := room i
  have := bound i b R e
  have cnt : (univ : Finset ↥L).card = L.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_univ]
  have eq := eq_of_subset_of_card_le (subset_univ S) (by omega)
  obtain ⟨j,Q,c,w⟩ := extra
  have := bound j (by rw [eq];exact mem_univ _) Q w
  have := card_le_card (subset_univ S)
  omega

theorem triple [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card = 3) : False := by
  obtain ⟨easy,r,w,L,t,y⟩ := threeLight h hk s
  obtain ⟨a,fam⟩ := sinkFamily h.ht (by omega) easy
  obtain ⟨X,sub,sz,thin,wide⟩ := threeStock h hk s
  have card : (insert r (ends T)).card = 4 := by rw [card_insert_of_notMem (notEnd t.arc),s]
  obtain ⟨g,q⟩ := kernel h.ht (restrictTour h.tr sub)
    (card_pos.mp (by omega)) (S := insert r (ends T)) (by omega) (by omega)
  rw [coe_insert] at q
  obtain ⟨v,eq⟩ := card_eq_one.mp y
  have e : T.Adj v r := (mem_filter.mp (show v ∈ preds T r by rw [eq];simp)).2
  have j : v ∉ insert r (↑(ends T) : Set (Fin k)) := by
    simp [(shadow h.ht e).ne,notEnd e]
  obtain ⟨i,d⟩ := card_pos.mp (show 0 < (sites D C (g v)).card from (wide _ (q.loc _ j)).1)
  have out (l) : C l ∉ X := fun m => h.c.out _ (sub m)
  have b := returnOne h.ht q (out i) (by
    intro u hu
    refine ⟨fun e => (hu (Set.mem_insert_of_mem _ (t.root _ e))).elim,?_⟩
    intro z
    have m : u ∈ preds T r := mem_filter.mpr ⟨mem_univ _,z⟩
    rw [eq,mem_singleton] at m
    rw [m]
    exact (memSites ..).mp d)
  let R := afford D C U i \ X
  have room : 2 ≤ R.card := by
    have e : afford D C U i ∩ X ⊆ X \ top D C U :=
      fun _ m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        (mem_sdiff.mp (mem_filter.mp (mem_inter.mp m).1).1).2⟩
    have := card_le_card e
    have := affordAll h i
    have := card_sdiff_add_card_inter (afford D C U i) X
    unfold R;omega
  let J := insert (C (i+1)) R
  have jm (x) (m : x ∈ J) : x ∉ insert (C i) X ∧ D.Adj (C i) x := by
    rcases mem_insert.mp m with rfl|m
    · exact ⟨by simp [h.c.inj.ne (distinctSites i).1.symm,out],h.c.arc _⟩
    obtain ⟨u,l⟩ := mem_sdiff.mp m
    obtain ⟨z,t⟩ := mem_filter.mp u
    exact ⟨fun w => (mem_insert.mp w).elim
      (fun e => h.c.out _ (e ▸ (mem_sdiff.mp z).1)) l,t⟩
  have jc : 3 ≤ J.card := by
    have n : C (i+1) ∉ R := fun m =>
      h.c.out _ (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp m).1).1).1
    unfold J;rw [card_insert_of_notMem n];omega
  have y : (↑(ends T) : Set (Fin k)).ncard = 3 := (Set.ncard_coe_finset _).trans s
  have yes (x : ↥(ends T)) (e : a x = r) (v) (m : v ∈ J) :
      v ∉ insert (C i) X ∧ D.Adj (atCentre g r (C i) (a x)) v := by
    simpa [e,atCentre] using jm v m
  apply h.bad
  apply oneMore h.ht fam b
  · intro x
    by_cases l : a x = r
    · exact ⟨J,by omega,yes x l⟩
    have m := q.loc (a x) (by simp [l];exact fam.parent x)
    rw [show atCentre g r (C i) (a x) = g (a x) from if_neg l]
    rcases (wide _ m).2 with p|p
    · refine ⟨((sites D C (g (a x))).erase i).image C,?_,?_⟩
      · rw [card_image_of_injective _ h.c.inj]
        have := pred_card_le_card_erase (s := sites D C (g (a x))) (a := i)
        rw [siteCard] at this;omega
      intro u n
      obtain ⟨z,zz,rfl⟩ := mem_image.mp n
      obtain ⟨ne,r⟩ := mem_erase.mp zz
      exact ⟨by simp [h.c.inj.ne ne,out],(memSites ..).mp r⟩
    refine ⟨(U \ X).filter (D.Adj (g (a x))),by omega,?_⟩
    intro u n
    obtain ⟨a,t⟩ := mem_filter.mp n
    obtain ⟨b,c⟩ := mem_sdiff.mp a
    exact ⟨fun w => (mem_insert.mp w).elim (fun e => h.c.out i (e ▸ b)) c,t⟩
  let x : ↥(ends T) := ⟨w,t.root _ t.arc⟩
  have v : a x = r := ((fam.only x r).mp (shadow h.ht t.arc).symm).symm
  exact ⟨x,J,by omega,yes x v⟩


omit [Fintype V] in
theorem patch (q : Core D T (↑K) X g) (u : Part D T K Y f)
    (sep : ∀ i ∈ K, f i ∉ X) (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K)
    (arcs : ∀ j ∉ K, ∀ i ∈ K, T.Adj j i → D.Adj (g j) (f i)) :
    ContainsSubdigraph D T := by
  refine ⟨fun i => if i ∈ K then f i else g i,?_,?_⟩
  · intro i j e
    by_cases m : i ∈ K <;> by_cases n : j ∈ K <;> simp only [m,n,if_pos] at e
    · exact u.inj m n e
    · exact (sep _ m (e.symm ▸ q.loc j n)).elim
    · exact (sep _ n (e ▸ q.loc i m)).elim
    exact q.inj m n e
  intro i j e
  by_cases m : i ∈ K <;> by_cases n : j ∈ K <;> simp only [m,n,if_pos]
  · exact u.arcs _ m _ n e
  · exact (n (sink _ m j e)).elim
  · exact arcs _ m _ n e
  exact q.arcs _ m _ n e

def Fits (D : Digraph V) (T : Digraph (Fin k)) (C : Fin 5 → V)
    (K A : Finset (Fin k)) (g : Fin k → V) (d : Fin k → Fin 5) (i : Fin 5) :=
  ∀ j ∉ K, ∀ x ∈ A, T.Adj j x → D.Adj (g j) (C (i + d x))

omit [Fintype V] in
theorem shifts (q : Core D T (↑K) X g)
    (one : ∀ j ∉ K, ∀ x ∈ A, ∀ y ∈ A, T.Adj j x → T.Adj j y → x = y)
    (d : Fin k → Fin 5) :
    5 ≤ (univ.filter (Fits D T C K A g d)).card +
      ∑ i, (X.filter (fun u => ¬D.Adj u (C i))).card := by
  let loss (u : V) := univ.filter (fun i : Fin 5 =>
    ∃ j ∉ K, g j = u ∧ ∃ a ∈ A, T.Adj j a ∧ ¬D.Adj u (C (i + d a)))
  have sub : univ ⊆ univ.filter (Fits D T C K A g d) ∪ X.biUnion loss := by
    intro i _
    by_cases b : Fits D T C K A g d i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,b⟩)
    unfold Fits at b;push Not at b
    obtain ⟨j,m,x,n,e,l⟩ := b
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨_,q.loc _ m,mem_filter.mpr ⟨mem_univ _,j,m,rfl,x,n,e,l⟩⟩)
  have counts (u) (_ : u ∈ X) :
      (loss u).card ≤ (univ.filter (fun i => ¬D.Adj u (C i))).card := by
    by_cases b : (loss u).Nonempty
    · obtain ⟨i,m⟩ := b
      obtain ⟨j,h,t,x,n,e,_⟩ := (mem_filter.mp m).2
      apply card_le_card_of_injOn (fun i => i + d x)
      · intro v a
        obtain ⟨r,k,l,y,p,b,f⟩ := (mem_filter.mp a).2
        obtain rfl := q.inj h k (t.trans l.symm)
        obtain rfl := one _ h _ n _ p e b
        exact mem_filter.mpr ⟨mem_univ _,f⟩
      exact fun _ _ _ _ e => add_right_cancel e
    rw [not_nonempty_iff_eq_empty.mp b,card_empty];omega
  have c := sum_le_sum counts
  simp_rw [card_filter] at c ⊢
  rw [sum_comm (s := X)] at c
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin,card_filter] at a
  have f := card_biUnion_le (s := X) (t := loss)
  omega

omit [Fintype V] in
theorem singleHit (ht : IsOrientedTree T) (sub : A ⊆ K)
    (cnt : A.card = (arrows T A A).card + 1) :
    ∀ j ∉ K, ∀ x ∈ A, ∀ y ∈ A, T.Adj j x → T.Adj j y → x = y := by
  intro j n x m y l e t
  by_contra ne
  have d : j ∉ A := fun p => n (sub p)
  have r := acyclic ht (A := insert j A) (E := insert (j,x) (insert (j,y) (arrows T A A)))
    (insert_nonempty ..) (by
      intro a b z
      simp only [mem_insert,Prod.mk.injEq,memArrow] at z
      rcases z with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨u,v,w⟩
      · exact ⟨mem_insert_self ..,mem_insert_of_mem m,e⟩
      · exact ⟨mem_insert_self ..,mem_insert_of_mem l,t⟩
      exact ⟨mem_insert_of_mem u,mem_insert_of_mem v,w⟩)
  have z (a) : (j,a) ∉ arrows T A A := fun p => d ((memArrow ..).mp p).1
  rw [card_insert_of_notMem (by simp [ne,z]),card_insert_of_notMem (z _),
    card_insert_of_notMem d] at r
  omega


theorem takeOne [keyTour : Fact TournamentInput] (h : Frame D T U C) :
    ∃ X ⊆ U, U.card ≤ X.card + 3 ∧ (∀ u ∈ X, 1 ≤ down D C u) ∧
      ∀ i, ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  obtain ⟨_,z,_,_⟩ := facts h
  by_cases b : (zeroes D C U).Nonempty
  · refine ⟨U \ zeroes D C U,sdiff_subset,?_,?_,?_⟩
    · rw [card_sdiff_of_subset (show zeroes D C U ⊆ U from filter_subset _ _)];omega
    · intro u m
      obtain ⟨p,q⟩ := mem_sdiff.mp m
      by_contra! t
      exact q (mem_filter.mpr ⟨p,by omega⟩)
    intro i
    obtain ⟨u,a⟩ := b
    obtain ⟨x,y⟩ := mem_filter.mp a
    refine ⟨u,x,fun m => (mem_sdiff.mp m).2 a,(h.c.join _ x _).resolve_left ?_⟩
    intro d
    exact (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from
      ⟨i,(memSites ..).mpr d⟩))) y
  obtain ⟨a,p,l⟩ := h.leaf
  have f := pairFloor h.ht h.o h.bad l h.hk h.c h.tr h.sz
  have get (i) : (cov D C U i).Nonempty :=
    card_pos.mp (by have := (f i).1;have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp b);omega)
  obtain ⟨u,x⟩ := get 0
  obtain ⟨v,y⟩ := get 2
  have s : ({u,v} : Finset V) ⊆ U := insert_subset (mem_filter.mp (mem_filter.mp x).1).1
    (singleton_subset_iff.mpr (mem_filter.mp (mem_filter.mp y).1).1)
  refine ⟨U \ {u,v},sdiff_subset,?_,?_,?_⟩
  · rw [card_sdiff_of_subset s];have := card_insert_le u {v};rw [card_singleton] at this;omega
  · intro w m
    by_contra! p
    exact b ⟨w,mem_filter.mpr ⟨(mem_sdiff.mp m).1,by omega⟩⟩
  intro i
  by_contra! n
  have a (w) (m : w ∈ ({u,v} : Finset V)) : i ∈ sites D C w :=
    (memSites ..).mpr ((h.c.join _ (s m) i).resolve_right (n _ (s m) (fun e => (mem_sdiff.mp e).2 m)))
  have ku := (mem_filter.mp x).2 (a u (by simp))
  have kv := (mem_filter.mp y).2 (a v (by simp))
  exact (show ∀ i : Fin 5, i ∈ ({0,0+1} : Finset (Fin 5)) →
    i ∈ ({2,2+1} : Finset (Fin 5)) → False by decide) i ku kv

theorem threeConnected [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 6 ≤ k) (n : K.card = 3)
    (sp : ¬Split T (univ \ K)) (cnt : 2 ≤ (arrows T K K).card)
    (A : Finset (Fin k)) (inc : A ⊆ K) (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K A g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  have b := tallyOutside h.ht (by omega) sp
  have sub : arrows T K K ⊆ arrows T univ K := by
    rintro ⟨i,j⟩ m
    obtain ⟨_,q,e⟩ := (memArrow ..).mp m
    exact (memArrow ..).mpr ⟨mem_univ _,q,e⟩
  let F := arrows T univ K \ arrows T K K
  have cap : F.card ≤ 1 := by unfold F;rw [card_sdiff_of_subset sub];omega
  obtain ⟨X,s,l,a,p⟩ := takeOne h
  have sz := h.sz
  obtain ⟨g,q⟩ := kernel h.ht (restrictTour h.tr s) (card_pos.mp (by omega))
    (S := K) (by omega) (by omega)
  refine ⟨_,s,_,q,?_⟩
  have good (j) (m : j ∉ K) (x) (k : x ∈ K) (e : T.Adj j x) : (j,x) ∈ F :=
    mem_sdiff.mpr ⟨(memArrow ..).mpr ⟨mem_univ _,k,e⟩,fun t => m ((memArrow ..).mp t).1⟩
  by_cases ne : F.Nonempty
  · obtain ⟨⟨j,x⟩,w⟩ := ne
    obtain ⟨l,n⟩ := mem_sdiff.mp w
    have out : j ∉ K := fun u =>
      n ((memArrow ..).mpr ⟨u,((memArrow ..).mp l).2⟩)
    obtain ⟨v,e⟩ := card_pos.mp (show 0 < (sites D C (g j)).card from a _ (q.loc _ out))
    refine ⟨v-d x,?_,p _⟩
    intro y hy i m t
    have z := card_le_one.mp cap _ w _ (good y hy i (inc m) t)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    rw [sub_add_cancel]
    exact (memSites ..).mp e
  exact ⟨0,fun y hy i m t => (ne ⟨_,good y hy i (inc m) t⟩).elim,p _⟩


theorem splitStock [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : K.card = 3) (sp : Split T (univ \ K)) :
    ∃ X ⊆ top D C U, (∑ i, (X.filter (fun u => ¬D.Adj u (C i))).card) ≤ 3 ∧
    ∃ g, Core D T (↑K) X g := by
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have size := h.sz
  have b := h.price
  obtain ⟨X,sub,x,m⟩ := chooseStock D C U (a := 2*k-10) (t := 3) (by omega) (by omega)
  exact ⟨X,sub,m,save h.ht (restrictTour h.tr (sub.trans (filter_subset _ _))) sp
    (by omega) (by omega)⟩

theorem turns [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : K.card = 3) (cnt : 2 ≤ (arrows T K K).card)
    (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  by_cases sp : Split T (univ \ K)
  · obtain ⟨X,sub,c,g,q⟩ := splitStock h hk s n sp
    have a := acyclic h.ht (A := K) (E := arrows T K K)
      (card_pos.mp (by omega)) (fun _ _ => (memArrow ..).mp)
    have b := shifts (C := C) q (singleHit h.ht (Subset.refl K) (by omega)) d
    obtain ⟨i,t⟩ := card_pos.mp (show 0 < (univ.filter (Fits D T C K K g d)).card by omega)
    obtain ⟨u,m⟩ := card_pos.mp (show 0 < (afford D C U i).card from
      lt_of_lt_of_le (by decide) (affordAll h i))
    obtain ⟨l,y⟩ := mem_filter.mp m
    obtain ⟨u',v⟩ := mem_sdiff.mp l
    exact ⟨X,sub.trans (filter_subset _ _),g,q,i,(mem_filter.mp t).2,u,u',fun e => v (sub e),y⟩
  exact threeConnected h (by omega) n sp cnt _ (Subset.refl _) _

def Sole (T : Digraph (Fin k)) (i j : Fin k) :=
  T.Adj i j ∧ ∀ v, T.Adj i v → v = j

theorem straight [keyTour : Fact TournamentInput] {x a b : Fin k} (h : Frame D T U C) (hk : 7 ≤ k)
    (s : (ends T).card ≤ 2) (e : Sole T x a) (p : Sole T a b) (l : b ∈ ends T) : False := by
  have xa := (shadow h.ht e.1).ne
  have ab := (shadow h.ht p.1).ne
  have xb : x ≠ b := fun m => notEnd e.1 (m.symm ▸ l)
  let K : Finset (Fin k) := {x,a,b}
  have cnt : 2 ≤ (arrows T K K).card := by
    have q : ({(x,a),(a,b)} : Finset (Fin k × Fin k)) ⊆ arrows T K K :=
      insert_subset ((memArrow ..).mpr ⟨by simp [K],by simp [K],e.1⟩)
      (singleton_subset_iff.mpr ((memArrow ..).mpr ⟨by simp [K],by simp [K],p.1⟩))
    simpa [xa] using card_le_card q
  let d (j : Fin k) : Fin 5 := if j = x then 0 else if j = a then 1 else 1+1
  obtain ⟨X,sub,g,q,i,v,_⟩ := turns h hk s (by simp [K,xa,ab,xb]) cnt d
  let f j := C (i+d j)
  have xi : f x = C i := by simp [f,d]
  have ai : f a = C (i+1) := by simp [f,d,xa.symm]
  have bi : f b = C (i+1+1) := by simp [f,d,xb.symm,ab.symm,add_assoc]
  have ne := distinctSites i
  apply h.bad
  apply patch q (f := f) (Y := univ) _ (fun _ _ n => h.c.out _ (sub n)) _ v
  · refine ⟨?_,fun _ _ => mem_univ _,?_⟩
    · intro u m y n eq
      simp only [K,mem_coe,mem_insert,mem_singleton] at m n
      rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;>
        simp only [xi,ai,bi,h.c.inj.eq_iff] at eq <;> grind
    intro u m y _ t
    simp only [K,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · rw [e.2 _ t,xi,ai];exact h.c.arc _
    · rw [p.2 _ t,ai,bi];exact h.c.arc _
    exact (notEnd t l).elim
  intro u m y t
  simp only [K,mem_insert,mem_singleton] at m ⊢
  rcases m with rfl|rfl|rfl
  · exact Or.inr (Or.inl (e.2 _ t))
  · exact Or.inr (Or.inr (p.2 _ t))
  exact (notEnd t l).elim


theorem turnArms [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : 3 ≤ K.card) (m : K.card ≤ 5)
    (tree : K.card ≤ (arrows T K K).card + 1)
    (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u ∧
      (4 ≤ K.card → ∃ v ∈ U, v ∉ X ∧ D.Adj u v) := by
  by_cases p : K.card = 3
  · obtain ⟨X,sub,g,q,i,z,u,l,a,b⟩ := turns h hk s p (by omega) d
    exact ⟨_,sub,_,q,i,z,u,l,a,b,by omega⟩
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have size := h.sz
  have b := h.price
  obtain ⟨X,sub,x,r⟩ := chooseStock D C U (a := 2*k-10) (t := 3) (by omega) (by omega)
  obtain ⟨f,q⟩ := kernel h.ht (restrictTour h.tr (sub.trans (filter_subset _ _)))
    (card_pos.mp (by omega)) (S := K) (by omega) (by omega)
  have a := acyclic h.ht (A := K) (E := arrows T K K)
    (card_pos.mp (by omega)) (fun _ _ => (memArrow ..).mp)
  have e := shifts (C := C) q (singleHit h.ht (Subset.refl K) (by omega)) d
  obtain ⟨i,z⟩ := card_pos.mp (show 0 < (univ.filter (Fits D T C K K f d)).card by omega)
  obtain ⟨u,l,v,g,ne⟩ := one_lt_card.mp (show 1 < (afford D C U i).card from
    lt_of_lt_of_le (by decide) (affordAll h i))
  have keep (w) (m : w ∈ afford D C U i) : w ∈ U ∧ w ∉ X ∧ D.Adj (C i) w := by
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact ⟨(mem_sdiff.mp a).1,fun d => (mem_sdiff.mp a).2 (sub d),b⟩
  obtain ⟨u1,u2,u3⟩ := keep u l
  obtain ⟨v1,v2,v3⟩ := keep v g
  refine ⟨_,sub.trans (filter_subset _ _),_,q,i,(mem_filter.mp z).2,?_⟩
  rcases h.tr.2 _ u1 _ v1 ne with t|t
  · exact ⟨u,u1,u2,u3,fun _ => ⟨v,v1,v2,t⟩⟩
  exact ⟨v,v1,v2,v3,fun _ => ⟨u,u1,u2,t⟩⟩

def Arm (T : Digraph (Fin k)) (a b : Fin k) :=
  b ∈ ends T ∧ (a = b ∨ Sole T a b)

theorem forkShape [keyTour : Fact TournamentInput] {x a b c : Fin k} (h : Frame D T U C) (hk : 7 ≤ k)
    (s : (ends T).card ≤ 2)
    (left : Arm T a b) (right : Arm T c z)
    (xa : T.Adj x a) (xc : T.Adj x c)
    (only : ∀ y, T.Adj x y → y = a ∨ y = c)
    (ne : a ≠ c) (yz : b ≠ z) (az : a ≠ z) (bc : b ≠ c)
    (pc : ∀ y, T.Adj y c → y = x)
    (pz : ∀ y, T.Adj y z → y = x ∨ y = c) : False := by
  have x1 := (shadow h.ht xa).ne
  have x2 := (shadow h.ht xc).ne
  have x3 : x ≠ b := fun y => notEnd xa (y.symm ▸ left.1)
  have x4 : x ≠ z := fun y => notEnd xa (y.symm ▸ right.1)
  let K : Finset (Fin k) := {x,a,b,c,z}
  have cnt : K.card = 3 + (if a = b then 0 else 1) + (if c = z then 0 else 1) := by
    by_cases l : a = b <;> by_cases r : c = z <;>
      simp [K,l,r,x1,x2,x3,x4,ne,yz,az,bc]
  have conn : K.card ≤ (arrows T K K).card + 1 := by
    have one (j l) (e : T.Adj j l) (m : l ∈ K) : 1 ≤ (K.filter (T.Adj j)).card :=
      card_pos.mpr ⟨l,mem_filter.mpr ⟨m,e⟩⟩
    have start : 2 ≤ (K.filter (T.Adj x)).card := by
      have sub : ({a,c} : Finset (Fin k)) ⊆ K.filter (T.Adj x) :=
        insert_subset (mem_filter.mpr ⟨by simp [K],xa⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [K],xc⟩))
      simpa [ne] using card_le_card sub
    have oneA : (if a = b then 0 else 1) ≤ (K.filter (T.Adj a)).card := by
      split
      · omega
      next n => exact one _ b (left.2.resolve_left n).1 (by simp [K])
    have oneC : (if c = z then 0 else 1) ≤ (K.filter (T.Adj c)).card := by
      split
      · omega
      next n => exact one _ z (right.2.resolve_left n).1 (by simp [K])
    have sub : ({x,a,c} : Finset (Fin k)) ⊆ K := by simp [K]
    have l := sum_le_sum_of_subset_of_nonneg (f := fun j => (K.filter (T.Adj j)).card)
      sub (fun i _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [x1,x2]),sum_pair ne] at l
    rw [arrowRows];omega
  let d (j : Fin k) : Fin 5 := if j = x then 0 else if j = a then 1 else 1+1
  obtain ⟨X,sub,g,q,i,v,u,hu,un,e,r⟩ :=
    turnArms h hk s (by omega) (by split_ifs at cnt <;> omega) conn d
  obtain ⟨t,ht,tn,f⟩ : ∃ t ∈ U, t ∉ X ∧ (c ≠ z → D.Adj u t) := by
    by_cases l : c = z
    · exact ⟨u,hu,un,fun n => (n l).elim⟩
    obtain ⟨t,b,w,g⟩ := r (by rw [if_neg l] at cnt;omega)
    exact ⟨t,b,w,fun _ => g⟩
  let F j := if j = c then u else if j = z then t else C (i+d j)
  have xi : F x = C i := by simp [F,d,x2,x4]
  have ai : F a = C (i+1) := by simp [F,d,x1.symm,ne,az]
  have bi (n : a ≠ b) : F b = C (i+1+1) := by simp [F,d,n.symm,x3.symm,bc,yz,add_assoc]
  have ci : F c = u := by simp [F]
  have zi (n : c ≠ z) : F z = t := by simp [F,n.symm]
  have shape (j) (m : j ∈ K) (l) (a' : T.Adj j l) :
      l ∈ K ∧ D.Adj (F j) (F l) := by
    simp only [K,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · rcases only l a' with rfl|rfl
      · rw [xi,ai];exact ⟨by simp [K],h.c.arc _⟩
      rw [xi,ci];exact ⟨by simp [K],e⟩
    · have n : j ≠ b := fun l => notEnd a' (l.symm ▸ left.1)
      rw [(left.2.resolve_left n).2 _ a',ai,bi n];exact ⟨by simp [K],h.c.arc _⟩
    · exact (notEnd a' left.1).elim
    · have n : j ≠ z := fun l => notEnd a' (l.symm ▸ right.1)
      rw [(right.2.resolve_left n).2 _ a',ci,zi n];exact ⟨by simp [K],f n⟩
    exact (notEnd a' right.1).elim
  have outside (j) : F j ∉ X := by
    unfold F;split_ifs <;> first | exact un | exact tn | exact fun m => h.c.out _ (sub m)
  apply h.bad
  refine patch q (f := F) (Y := univ)
    ⟨?_,fun _ _ => mem_univ _,fun j m l _ y => (shape j m l y).2⟩
    (fun j _ => outside j) (fun j m l y => (shape j m l y).1) ?_
  · have clear (j) (b : j ∈ U) (l) : C l ≠ j := fun w => h.c.out l (w.symm ▸ b)
    have cu := clear u hu
    have ct := clear t ht
    have ut (n : c ≠ z) : u ≠ t := fun e => h.o _ _ (f n) (by simpa [e] using f n)
    have inj := h.c.inj
    have sites := distinctSites i
    intro j m l n eq
    simp only [K,mem_coe,mem_insert,mem_singleton] at m n
    by_cases b1 : a = b <;> by_cases b2 : c = z <;> grind
  intro y m l n a'
  have no : y ≠ x ∧ y ≠ c := by simp [K] at m;tauto
  have lc : l ≠ c := fun d => no.1 (pc y (d ▸ a'))
  have lz : l ≠ z := fun d => (pz y (d ▸ a')).elim no.1 no.2
  simp only [F,if_neg lc,if_neg lz]
  exact v _ m _ n a'


noncomputable def kids (T : Digraph (Fin k)) (j : Fin k) := univ.filter (T.Adj j)

theorem fewBuds (ht : IsOrientedTree T) (hk : 0 < k) (s : (ends T).card ≤ 2)
    (B : Finset (Fin k)) : (∑ i ∈ B, (kids T i).card) ≤ B.card + 1 := by
  have p := originBound ht hk Function.injective_id B (arrows T B univ)
    (fun i j m => ⟨((memArrow ..).mp m).2.2,((memArrow ..).mp m).1⟩)
  rw [arrowRows] at p;unfold kids;omega

theorem buds {x a c : Fin k} (ht : IsOrientedTree T) (hk : 0 < k) (s : (ends T).card ≤ 2)
    (e : T.Adj x a) (l : T.Adj x c) (n : a ≠ c) :
    (∀ y, T.Adj x y → y = a ∨ y = c) ∧
    (∀ j ≠ x, ∀ v, T.Adj j v → Sole T j v) := by
  have nx : ({a,c} : Finset (Fin k)) ⊆ kids T x := by
    exact insert_subset (mem_filter.mpr ⟨mem_univ _,e⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,l⟩))
  have t := fewBuds ht hk s {x}
  simp at t
  have eq := eq_of_subset_of_card_le nx (by simpa [n])
  constructor
  · intro y p
    have m : y ∈ kids T x := mem_filter.mpr ⟨mem_univ _,p⟩
    simpa [← eq] using m
  intro j m v z
  have y := fewBuds ht hk s {j,x}
  simp [m,← eq,n] at y
  exact ⟨z,fun b q => card_le_one.mp (by omega : (kids T j).card ≤ 1) _
    (mem_filter.mpr ⟨mem_univ _,q⟩) _ (mem_filter.mpr ⟨mem_univ _,z⟩)⟩

theorem armShort [keyTour : Fact TournamentInput] {x a : Fin k} (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (xa : T.Adj x a) (only : ∀ j ≠ x, ∀ v, T.Adj j v → Sole T j v) :
    ∃ b, Arm T a b := by
  by_cases g : a ∈ ends T
  · exact ⟨a,g,Or.inl rfl⟩
  obtain ⟨b,ab⟩ := memEnd g
  have u := only a (shadow h.ht xa).ne.symm b ab
  refine ⟨b,?_,Or.inr u⟩
  by_contra f
  let A := insert x (univ.filter (fun i => ∃ j ∉ ends T, T.Adj i j))
  obtain ⟨j,m,no⟩ := last h.ht (show A.Nonempty from insert_nonempty ..)
  by_cases eq : j = x
  · subst j
    exact no _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,b,f,ab⟩)) xa
  obtain ⟨v,vn,e⟩ := (mem_filter.mp ((mem_insert.mp m).resolve_left eq)).2
  have n : v ≠ x := fun t => no _ (mem_insert.mpr (Or.inl t)) e
  obtain ⟨r,p⟩ := memEnd vn
  have t : r ∈ ends T := by
    by_contra y
    exact no _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,r,y,p⟩)) e
  exact straight h hk s (only j eq _ e) (only v n _ p) t

theorem separate (ht : IsOrientedTree T) (hk : 3 ≤ k)
    (p : Fin k) (z : Fin k) (e : Sole T p z) (leaf : Bundle T {z} p true) :
    ∃ j, T.Adj j p := by
  have ne := (shadow ht e.1).ne
  let K : Finset (Fin k) := {p,z}
  have c : K.card = 2 := by simp [K,ne]
  obtain ⟨j,t⟩ := card_pos.mp (show 0 < (univ \ K).card by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c];omega)
  have n := (mem_sdiff.mp t).2
  by_contra! no
  have go (i j) (q : (fromRel T.Adj).Walk i j) : i ∈ K → j ∈ K := by
    induction q with
    | nil => exact id
    | cons h _ ih =>
      intro m
      apply ih
      simp only [K,mem_insert,mem_singleton] at m ⊢
      rcases m with rfl|rfl
      · exact Or.inr (e.2 _ (((fromRel_adj ..).mp h).2.resolve_right (no _)))
      exact Or.inl ((leaf.leaf _ rfl _).mp h)
  exact n (go p j (Classical.choice (ht.2.1 p j)) (by simp [K]))

theorem few [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2) : False := by
  obtain ⟨z,p,leaf⟩ := h.leaf
  have e : T.Adj p z := leaf.sense _ rfl
  have only (j) (a : T.Adj j z) : j = p := (leaf.leaf _ rfl _).mp (shadow h.ht a).symm
  have endz : z ∈ ends T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j b
    obtain rfl := (leaf.leaf _ rfl _).mp (shadow h.ht b)
    exact h.ht.1 _ _ b e
  by_cases sp : Sole T p z
  · obtain ⟨x,xp⟩ := separate h.ht (by omega) p z sp leaf
    obtain ⟨a,xa,n⟩ : ∃ a, T.Adj x a ∧ a ≠ p := by
      by_contra! r
      exact straight h hk s ⟨xp,r⟩ sp endz
    obtain ⟨shape,one⟩ := buds h.ht (by omega) s xa xp n
    obtain ⟨b,arm⟩ := armShort h hk s xa one
    have az : a ≠ z := fun r => (shadow h.ht xp).ne (only _ (r ▸ xa))
    have bz : b ≠ z := by
      rintro rfl
      exact n (only _ (arm.2.resolve_left az).1)
    have bp : b ≠ p := fun y => notEnd e (y ▸ arm.1)
    have pc (j) (t : T.Adj j p) : j = x := by
      by_contra r
      exact straight h hk s (one _ r _ t) sp endz
    exact forkShape h hk s arm ⟨endz,Or.inr sp⟩ xa xp shape n bz az bp pc
      (fun y t => Or.inr (only _ t))
  obtain ⟨a,xa,n⟩ : ∃ a, T.Adj p a ∧ a ≠ z := by
    by_contra! r
    exact sp ⟨e,r⟩
  obtain ⟨shape,one⟩ := buds h.ht (by omega) s xa e n
  obtain ⟨b,arm⟩ := armShort h hk s xa one
  have bz : b ≠ z := by
    rintro rfl
    exact (shadow h.ht xa).ne.symm (only _ (arm.2.resolve_left n).1)
  exact forkShape h hk s arm ⟨endz,Or.inl rfl⟩ xa e shape n bz n bz only
    (fun y t => Or.inl (only _ t))


theorem outsideScore (T : Digraph (Fin k)) :
    (arrows T univ univ).card =
      (arrows T (univ \ ends T) (univ \ ends T)).card + (arrows T univ (ends T)).card := by
  have d : Disjoint (arrows T (univ \ ends T) (univ \ ends T)) (arrows T univ (ends T)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ a b
    exact (mem_sdiff.mp ((memArrow ..).mp a).2.1).2 ((memArrow ..).mp b).2.1
  rw [← card_union_of_disjoint d]
  apply congrArg Finset.card
  ext ⟨i,j⟩
  simp only [memArrow,mem_sdiff,mem_univ,mem_union,true_and]
  by_cases e : T.Adj i j
  · simp [e,notEnd e];tauto
  simp [e]

theorem twoCenters {x y : Fin k} {u v : V}
    (h : Frame D T U C) (pair : univ \ ends T = {x,y}) (xy : x ≠ y)
    (uv : u ≠ v) (arc : T.Adj y x → D.Adj v u) (rev : ¬T.Adj x y)
    (Hi Lo : Finset V)
    (hi : ∀ w ∈ Hi, w ∉ ({u,v} : Finset V) ∧ D.Adj u w)
    (lo : ∀ w ∈ Lo, w ∉ ({u,v} : Finset V) ∧ D.Adj v w)
    (hc : (ends T).card ≤ Hi.card)
    (lc : ((ends T).filter (T.Adj y)).card ≤ Lo.card)
    (common : (∀ w, T.Adj y w → ¬T.Adj x w) ∨ ∃ w ∈ Hi, w ∈ Lo) : False := by
  let f (j : Fin k) := if j = x then u else v
  have where' (j) (m : j ∉ ends T) : j = x ∨ j = y := by
    have := mem_sdiff.mpr (show j ∈ univ ∧ j ∉ ends T from ⟨mem_univ _,m⟩)
    simpa [pair] using this
  have q : Core D T (↑(ends T)) {u,v} f := by
    refine ⟨?_,fun i _ => by unfold f;split <;> simp,?_⟩
    · intro i a j b g
      unfold f at g
      have := where' i a
      have := where' j b
      split_ifs at g <;> grind
    intro i a j b e
    have l := (shadow h.ht e).ne
    rcases where' i a with rfl|rfl <;> rcases where' j b with rfl|rfl
    · contradiction
    · contradiction
    · simpa [f,xy.symm] using arc e
    contradiction
  let L := (↑(ends T) : Set (Fin k))
  let F := BurrP1.free D T L f
  have add (j : ↥L) (w : V) (n : w ∉ ({u,v} : Finset V))
      (a : T.Adj x j → D.Adj u w) (b : T.Adj y j → D.Adj v w) : w ∈ F j := by
    simp only [F,BurrP1.free,mem_filter,mem_univ,true_and]
    refine ⟨?_,?_⟩
    · rintro ⟨i,m,rfl⟩;exact n (q.loc _ m)
    intro i m
    refine ⟨fun e => (notEnd e j.property).elim,?_⟩
    rcases where' i m with rfl|rfl
    · simpa [f] using a
    simpa [f,xy.symm] using b
  apply h.bad
  suffices ∀ S : Finset ↥L, S.card ≤ (S.biUnion F).card by
    obtain ⟨a,b,c,_⟩ := (BurrP1.extend_iff_hall D T L f
      (fun _ m _ _ e => notEnd e m) q.inj q.arcs).mpr this
    exact ⟨a,b,c⟩
  intro S
  by_cases all : ∀ i ∈ S, T.Adj y i.val
  · have size : S.card ≤ Lo.card := le_trans (card_le_card_of_injOn Subtype.val
      (fun i m => mem_filter.mpr ⟨i.property,all i m⟩) Subtype.val_injective.injOn) lc
    by_cases z : ∃ i ∈ S, ¬T.Adj x i.val
    · obtain ⟨i,m,n⟩ := z
      apply size.trans
      apply card_le_card
      intro w b
      exact mem_biUnion.mpr ⟨i,m,add i w (lo w b).1 (fun e => (n e).elim) (fun _ => (lo w b).2)⟩
    push Not at z
    have cnt : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro i a j b
      apply Subtype.ext
      by_contra ne
      let K := ({x,y,i.val,j.val} : Finset (Fin k))
      have four : K.card ≤ 4 := by
        have := card_insert_le x ({y,i.val,j.val} : Finset (Fin k))
        have := card_insert_le y ({i.val,j.val} : Finset (Fin k))
        have := card_insert_le i.val ({j.val} : Finset (Fin k))
        unfold K;rw [card_singleton] at this;omega
      have up := acyclic h.ht (A := K) (E := arrows T K K) (insert_nonempty ..)
        (fun _ _ => (memArrow ..).mp)
      have sub : ({(x,i.val),(x,j.val),(y,i.val),(y,j.val)} : Finset (Fin k × Fin k)) ⊆ arrows T K K := by
        intro r q
        simp only [mem_insert,mem_singleton] at q
        rcases q with rfl|rfl|rfl|rfl <;> rw [memArrow] <;> simp only [K,mem_insert,mem_singleton] <;> grind
      have low := card_le_card sub
      simp [ne,xy] at low
      omega
    rcases S.eq_empty_or_nonempty with t|⟨i,m⟩
    · simp [t]
    apply cnt.trans
    rcases common with n|⟨w,a,b⟩
    · exact (n _ (all i m) (z i m)).elim
    exact card_pos.mpr ⟨w,mem_biUnion.mpr ⟨i,m,add i w (lo _ b).1
      (fun _ => (hi _ a).2) (fun _ => (lo _ b).2)⟩⟩
  push Not at all
  obtain ⟨i,m,n⟩ := all
  have size : S.card ≤ (ends T).card := by
    exact card_le_card_of_injOn Subtype.val (fun i _ => i.property) Subtype.val_injective.injOn
  apply (size.trans hc).trans
  apply card_le_card
  intro w b
  exact mem_biUnion.mpr ⟨i,m,add i w (hi _ b).1 (fun _ => (hi _ b).2) (fun e => (n e).elim)⟩


theorem twoSeven [keyTour : Fact TournamentInput] {x y : Fin k} (h : Frame D T U C) (hk : k = 7) (s : (ends T).card = 5)
    (pair : univ \ ends T = {x,y}) (xy : x ≠ y)
    (lc : ((ends T).filter (T.Adj y)).card ≤ 3) : False := by
  by_cases l : ∀ j ∈ ends T, (preds T j).card ≤ 1
  · exact fiveLeaves h (by omega) (Subset.refl _) s l
  push Not at l
  obtain ⟨j,m,z⟩ := l
  have sp := endsSplit h.ht (by omega) (by omega) (Subset.refl _) m z
  rw [pair] at sp
  have sep (i a : Fin k) (n : i ≠ a) (q : Split T {i,a}) : ¬T.Adj i a := by
    obtain ⟨A,B,⟨u,v⟩,⟨r,t⟩,_,e,d,w⟩ := q
    have u' : u ∈ ({i,a} : Finset (Fin k)) := e ▸ mem_union_left B v
    have r' : r ∈ ({i,a} : Finset (Fin k)) := e ▸ mem_union_right A t
    have n' : u ≠ r := fun g => Finset.disjoint_left.mp d v (g.symm ▸ t)
    have g := w u v r t
    simp only [mem_insert,mem_singleton] at u' r'
    grind
  have b := fullCount D C U
  have p := h.price
  have sz := h.sz
  by_cases u : 2 ≤ (full D C U).card
  · exact h.bad (fiveEnds h.ht h.c h.tr s.ge (by omega) (card_pos.mp (by omega)))
  obtain ⟨w,fw⟩ := card_pos.mp (show 0 < (full D C U).card by omega)
  have wu := (mem_filter.mp fw).1
  let A := (U \ full D C U) \ zeroes D C U
  have sub : A ⊆ U := sdiff_subset.trans sdiff_subset
  have a : 5 ≤ A.card := by
    have d := le_card_sdiff (zeroes D C U) (U \ full D C U)
    rw [card_sdiff_of_subset (show full D C U ⊆ U from filter_subset _ _)] at d
    have := (facts h).1;unfold A;omega
  have pos (v) (m : v ∈ A) : 1 ≤ down D C v := by
    by_contra! n
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨sub m,by omega⟩)
  have avg := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one] at avg
  have co : A.card * (A.card-1) + 2*(∑ x ∈ A, down D C x) > 2*(A.card*(3-1)) := by
    have l := Nat.mul_le_mul_left A.card (by omega : 4 ≤ A.card-1)
    omega
  obtain ⟨v,va,count⟩ := manyOutside h sub (t := 3) co
  have no : w ∉ A := fun t => (mem_sdiff.mp (mem_sdiff.mp t).1).2 fw
  have ne : w ≠ v := fun y => no (y.symm ▸ va)
  let B := A.filter (D.Adj v)
  let P := (sites D C v).image C
  have dis : Disjoint B P := Finset.disjoint_left.mpr (by
    intro z m a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact h.c.out _ (sub (mem_filter.mp m).1))
  have out (i) : C i ∉ ({w,v} : Finset V) := fun m =>
    h.c.out _ (insert_subset wu (singleton_subset_iff.mpr (sub va)) m)
  apply twoCenters h pair xy ne (fun e => (sep y x xy.symm (by rw [pair_comm];exact sp) e).elim)
    (sep x y xy sp) (univ.image C) (B ∪ P)
  · intro y m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact ⟨out _,siteFull fw _⟩
  · intro z m
    rcases mem_union.mp m with a|a
    · obtain ⟨m,t⟩ := mem_filter.mp a
      exact ⟨fun n => (mem_insert.mp n).elim (fun g => no (g ▸ m))
        (fun g => by obtain rfl := mem_singleton.mp g;exact h.o _ _ t t),t⟩
    obtain ⟨i,g,rfl⟩ := mem_image.mp a
    exact ⟨out _,(memSites ..).mp g⟩
  · rw [card_image_of_injective _ h.c.inj,card_univ,Fintype.card_fin,s]
  · rw [card_union_of_disjoint dis,show P.card = down D C v from
      (card_image_of_injective _ h.c.inj).trans (siteCard ..)]
    exact lc.trans count
  obtain ⟨i,g⟩ := card_pos.mp (show 0 < (sites D C v).card from pos v va)
  exact Or.inr ⟨_,mem_image_of_mem _ (mem_univ i),mem_union_right _ (mem_image_of_mem _ g)⟩

theorem sevenLarge [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 7) (s : 5 ≤ (ends T).card) : False := by
  obtain ⟨K,sub,cnt⟩ := exists_subset_card_eq s
  by_cases l : ∀ i ∈ K, (preds T i).card ≤ 1
  · exact fiveLeaves h (by omega) sub cnt l
  push Not at l
  obtain ⟨i,m,g⟩ := l
  have u := allArrows h.ht (by omega)
  have b := outsideScore T
  have a (j) (l : j ∈ ends T) : 1 ≤ (preds T j).card := card_pos.mpr (someIn h.ht (by omega) l)
  have q := sum_lt_sum a ⟨i,sub m,g⟩
  rw [sum_const,smul_eq_mul,mul_one] at q
  rw [arrowCols T univ (ends T)] at b
  unfold preds at q
  have e : (ends T).card = 5 := by omega
  obtain ⟨x,y,ne,p⟩ := card_eq_two.mp (show (univ \ ends T).card = 2 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,e,hk])
  have r : (arrows T {x,y} (ends T)).card ≤ (arrows T univ univ).card := by
    apply card_le_card
    rintro ⟨i,j⟩ l
    exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,((memArrow ..).mp l).2.2⟩
  rw [arrowRows,sum_pair ne] at r
  by_cases w : ((ends T).filter (T.Adj y)).card ≤ 3
  · exact twoSeven h hk e p ne w
  exact twoSeven h hk e (p.trans (pair_comm ..)) ne.symm (by omega)


noncomputable def room (D : Digraph V) (u : V) := univ.filter (D.Adj u)

theorem memRoom (D : Digraph V) (x y : V) : y ∈ room D x ↔ D.Adj x y := by simp [room]

theorem highU [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) :
    ∃ u ∈ U, 4 ≤ (room D u).card := by
  have sub := (facts h).1
  have w := h.sz
  have a := sum_le_sum (s := U) (fun v _ => (show defects D C v ≤ down D C v from min_le_left ..))
  unfold bill at sub
  obtain ⟨u,m,d⟩ := manyOutside h (Subset.refl U) (t := 4)
    (by rw [w,hk];omega)
  have b : Disjoint (U.filter (D.Adj u)) ((sites D C u).image C) := Finset.disjoint_left.mpr (by
    intro v q n
    obtain ⟨i,_,rfl⟩ := mem_image.mp n
    exact h.c.out _ (mem_filter.mp q).1)
  have r : U.filter (D.Adj u) ∪ (sites D C u).image C ⊆ room D u := by
    intro v q
    rw [memRoom]
    rcases mem_union.mp q with x|x
    · exact (mem_filter.mp x).2
    obtain ⟨i,t,rfl⟩ := mem_image.mp x
    exact (memSites ..).mp t
  have cnt := card_le_card r
  rw [card_union_of_disjoint b,card_image_of_injective _ h.c.inj,siteCard] at cnt
  exact ⟨u,m,d.trans cnt⟩

theorem highSite [keyTour : Fact TournamentInput] (h : Frame D T U C) (i : Fin 5) : 4 ≤ (room D (C i)).card := by
  have n : C (i+1) ∉ afford D C U i :=
    fun m => h.c.out _ (mem_sdiff.mp (mem_filter.mp m).1).1
  have sub : insert (C (i+1)) (afford D C U i) ⊆ room D (C i) :=
    insert_subset ((memRoom ..).mpr (h.c.arc _))
      (fun _ m => (memRoom ..).mpr (mem_filter.mp m).2)
  have := card_le_card sub
  rw [card_insert_of_notMem n] at this
  have := affordAll h i
  omega

theorem starDegree (h : Frame D T U C) (hk : k = 6) : ∃ u, 5 ≤ (room D u).card := by
  by_contra! n
  have capped (u) (_ : u ∈ U) : Beta.degree D.Adj U u + down D C u ≤ 4 := by
    have b : Disjoint (U.filter (D.Adj u)) ((sites D C u).image C) := Finset.disjoint_left.mpr (by
      intro v q k
      obtain ⟨i,_,rfl⟩ := mem_image.mp k
      exact h.c.out _ (mem_filter.mp q).1)
    have r : U.filter (D.Adj u) ∪ (sites D C u).image C ⊆ room D u := by
      intro v q
      rw [memRoom]
      rcases mem_union.mp q with x|x
      · exact (mem_filter.mp x).2
      obtain ⟨i,t,rfl⟩ := mem_image.mp x
      exact (memSites ..).mp t
    have cnt := card_le_card r
    rw [card_union_of_disjoint b,card_image_of_injective _ h.c.inj,siteCard] at cnt
    exact cnt.trans (Nat.le_of_lt_succ (n _))
  have cap (i : Fin 5) (_ : i ∈ univ) : (U.filter (fun u => ¬ D.Adj u (C i))).card ≤ 4 := by
    apply le_trans _ (Nat.le_of_lt_succ (n (C i)))
    exact card_le_card (fun u m => (memRoom ..).mpr
      ((h.c.join _ (mem_filter.mp m).1 i).resolve_left (mem_filter.mp m).2))
  have a := sum_le_sum capped
  have b := sum_le_sum cap
  have q := tally h.tr
  have sz : U.card = 7 := by rw [h.sz,hk]
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at a
  rw [sum_const,smul_eq_mul,sz] at q
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  simp_rw [card_filter] at b
  rw [sum_comm] at b
  have e (u) (_ : u ∈ U) : down D C u + (∑ i : Fin 5, if ¬D.Adj u (C i) then 1 else 0) = 5 := by
    rw [← card_filter]
    simpa [down] using card_filter_add_card_filter_not (s := univ) (fun i => D.Adj u (C i))
  have := sum_congr (s₁ := U) (s₂ := U) rfl e
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at this
  omega

theorem sixStar (h : Frame D T U C) (hk : k = 6) (s : (ends T).card = 5) : False := by
  obtain ⟨x,p⟩ := card_eq_one.mp (show (univ \ ends T).card = 1 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s,hk])
  have f (i) (m : i ∉ ends T) : i = x := by
    have y : i ∈ univ \ ends T := mem_sdiff.mpr ⟨mem_univ _,m⟩
    simpa [p] using y
  obtain ⟨u,z⟩ := starDegree h hk
  have q : Core D T (↑(ends T)) {u} (fun _ => u) :=
    ⟨fun i a j b _ => (f i a).trans (f j b).symm,fun _ _ => mem_singleton_self _,
      fun i a j b e => ((shadow h.ht e).ne ((f i a).trans (f j b).symm)).elim⟩
  apply h.bad
  apply finish q (fun _ m _ _ e => notEnd e m) (X := room D u)
  apply paint u (by omega)
  intro j a v b
  have t := (memRoom ..).mp b
  exact endOption q a (fun m => by obtain rfl := mem_singleton.mp m;exact h.o _ _ t t)
    (fun _ _ _ => t)


theorem sixPair [keyTour : Fact TournamentInput] {x y : Fin k} (h : Frame D T U C) (s : (ends T).card = 4)
    (pair : univ \ ends T = {x,y}) (xy : x ≠ y) (rev : ¬T.Adj x y)
    (low : ((ends T).filter (T.Adj y)).card ≤ 3) : False := by
  let Hi := room D (C 1)
  let Lo := (room D (C 0)).erase (C 1)
  have n : C 1 ≠ C 0 := h.c.inj.ne (by decide)
  have e : D.Adj (C 0) (C 1) := h.c.arc 0
  apply twoCenters h pair xy n (fun _ => e) rev Hi Lo
  · intro v m
    have t := (memRoom ..).mp m
    refine ⟨?_,t⟩
    intro a
    rcases mem_insert.mp a with rfl|b
    · exact h.o _ _ t t
    obtain rfl := mem_singleton.mp b
    exact h.o _ _ e t
  · intro v m
    obtain ⟨a,b⟩ := mem_erase.mp m
    have t := (memRoom ..).mp b
    refine ⟨fun l => (mem_insert.mp l).elim a ?_,t⟩
    intro j
    obtain rfl := mem_singleton.mp j
    exact h.o _ _ t t
  · exact s.le.trans (highSite h 1)
  · have := highSite h 0
    have := pred_card_le_card_erase (s := room D (C 0)) (a := C 1)
    unfold Lo;omega
  apply Or.inr
  obtain ⟨z,p,leaf⟩ := h.leaf
  have t := pairFloor h.ht h.o h.bad leaf h.hk h.c h.tr h.sz 2
  have pick : ∃ u ∈ U, ¬D.Adj u (C 1) ∧ ¬D.Adj u (C 0) := by
    by_cases w : (zeroes D C U).Nonempty
    · obtain ⟨u,m⟩ := w
      obtain ⟨l,g⟩ := mem_filter.mp m
      have no (i) : ¬D.Adj u (C i) := fun a =>
        (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from ⟨i,(memSites ..).mpr a⟩))) g
      exact ⟨u,l,no _,no _⟩
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp w)
    obtain ⟨u,m⟩ := card_pos.mp (by omega : 0 < (cov D C U 2).card)
    obtain ⟨l,g⟩ := mem_filter.mp m
    have no (i) (ne : i ∉ ({2,2+1} : Finset (Fin 5))) : ¬D.Adj u (C i) :=
      fun a => ne (g ((memSites ..).mpr a))
    exact ⟨u,(mem_filter.mp l).1,no _ (by decide),no _ (by decide)⟩
  obtain ⟨u,a,b,c⟩ := pick
  exact ⟨u,(memRoom ..).mpr ((h.c.join _ a 1).resolve_left b),
    mem_erase.mpr ⟨fun f => h.c.out 1 (f ▸ a),(memRoom ..).mpr ((h.c.join _ a 0).resolve_left c)⟩⟩

theorem sixFour [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) (s : (ends T).card = 4) : False := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp (show (univ \ ends T).card = 2 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s,hk])
  have bound (a b) (ab : T.Adj a b) (zero : b ∉ ends T) : ((ends T).filter (T.Adj a)).card ≤ 3 := by
    have z := originBound h.ht (by omega) Function.injective_id {a} (arrows T {a} univ)
      (fun i j m => ⟨((memArrow ..).mp m).2.2,((memArrow ..).mp m).1⟩)
    rw [arrowRows,sum_singleton,card_singleton] at z
    have sub : insert b ((ends T).filter (T.Adj a)) ⊆ kids T a :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ab⟩) (filter_subset_filter _ (subset_univ _))
    have := card_le_card sub
    rw [card_insert_of_notMem (fun m => zero (mem_filter.mp m).1)] at this
    unfold kids at this;omega
  have y' : y ∉ ends T := (mem_sdiff.mp (show y ∈ univ \ ends T by rw [e];simp)).2
  have x' : x ∉ ends T := (mem_sdiff.mp (show x ∈ univ \ ends T by rw [e];simp)).2
  by_cases a : T.Adj x y
  · exact sixPair h s (e.trans (pair_comm ..)) n.symm (h.ht.1 _ _ a) (bound _ _ a y')
  by_cases b : T.Adj y x
  · exact sixPair h s e n a (bound _ _ b x')
  have z := allArrows h.ht (by omega)
  have r : (arrows T {x,y} (ends T)).card ≤ (arrows T univ univ).card := by
    apply card_le_card
    rintro ⟨i,j⟩ l
    exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,((memArrow ..).mp l).2.2⟩
  rw [arrowRows,sum_pair n] at r
  by_cases t : ((ends T).filter (T.Adj y)).card ≤ 3
  · exact sixPair h s e n a t
  exact sixPair h s (e.trans (pair_comm ..)) n.symm b (by omega)


theorem transitive [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) :
    ∃ u v w, D.Adj u v ∧ D.Adj v w ∧ D.Adj u w ∧
      4 ≤ (room D u).card ∧ 4 ≤ (room D v).card ∧ 4 ≤ (room D w).card := by
  obtain ⟨u,m,z⟩ := highU h hk
  by_cases b : ∃ i, D.Adj u (C i) ∧ D.Adj u (C (i+1))
  · obtain ⟨i,p,q⟩ := b
    exact ⟨_,_,_,p,h.c.arc _,q,z,highSite h i,highSite h _⟩
  by_cases r : ∃ i, D.Adj (C i) u ∧ D.Adj (C (i+1)) u
  · obtain ⟨i,p,q⟩ := r
    exact ⟨_,_,_,h.c.arc _,q,p,highSite h i,highSite h _,z⟩
  push Not at b r
  have opp (i : Fin 5) : D.Adj u (C (i+1)) ↔ ¬D.Adj u (C i) :=
    ⟨fun t g => b _ g t,fun n => (h.c.join _ m _).resolve_right (r _ ((h.c.join _ m _).resolve_left n))⟩
  have w := opp 0
  have a := opp 1
  have t := opp 2
  have p := opp 3
  have q := opp 4
  change D.Adj u (C 1) ↔ _ at w
  change D.Adj u (C 2) ↔ _ at a
  change D.Adj u (C 3) ↔ _ at t
  change D.Adj u (C 4) ↔ _ at p
  change D.Adj u (C 0) ↔ _ at q
  tauto

theorem tripleOrder (ht : IsOrientedTree T) (s : S.card = 3) :
    ∃ x y z, S = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ¬T.Adj y x ∧ ¬T.Adj z x ∧ ¬T.Adj z y := by
  obtain ⟨z,m,n⟩ := last ht (card_pos.mp (by omega : 0 < S.card))
  have cnt : (S.erase z).card = 2 := by rw [card_erase_of_mem m,s]
  obtain ⟨y,l,r⟩ := last ht (card_pos.mp (by omega : 0 < (S.erase z).card))
  obtain ⟨x,e⟩ := card_eq_one.mp (show ((S.erase z).erase y).card = 1 by
    rw [card_erase_of_mem l,cnt])
  have p : x ∈ (S.erase z).erase y := by rw [e];simp
  obtain ⟨xy,a⟩ := mem_erase.mp p
  obtain ⟨xz,b⟩ := mem_erase.mp a
  obtain ⟨yz,c⟩ := mem_erase.mp l
  refine ⟨x,y,z,?_,xy,xz,yz,r _ a,n _ b,n _ c⟩
  have u := insert_erase l
  rw [e] at u
  have v := insert_erase m
  rw [← u] at v
  exact v.symm.trans (by ext; simp;tauto)

theorem sixTriple [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) (s : (ends T).card = 3)
    (easy : ∀ j ∈ ends T, (preds T j).card ≤ 1) : False := by
  obtain ⟨a,fam⟩ := sinkFamily h.ht (by omega) easy
  obtain ⟨u,v,w,uv,vw,uw,du,dv,dw⟩ := transitive h hk
  have ne {x y} (e : D.Adj x y) : x ≠ y := by rintro rfl;exact h.o _ _ e e
  have n1 := ne uv
  have n2 := ne uw
  have n3 := ne vw
  obtain ⟨x,y,z,eq,xy,xz,yz,no,back,rev⟩ := tripleOrder h.ht
    (show (univ \ ends T).card = 3 by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s,hk])
  let f (i) := if i = x then u else if i = y then v else w
  have fx : f x = u := by simp [f]
  have fy : f y = v := by simp [f,xy.symm]
  have fz : f z = w := by simp [f,xz.symm,yz.symm]
  have where' (i) (m : i ∉ ends T) : i = x ∨ i = y ∨ i = z := by
    have e := mem_sdiff.mpr (show i ∈ univ ∧ i ∉ ends T from ⟨mem_univ _,m⟩)
    simpa [eq] using e
  let X : Finset V := {u,v,w}
  have q : Core D T (↑(ends T)) X f := by
    refine ⟨?_,fun _ _ => by unfold X f;split_ifs <;> simp,?_⟩
    · intro i m j n e
      have := where' i m
      have := where' j n
      grind
    intro i m j n e
    have l := (shadow h.ht e).ne
    have := where' i m
    have := where' j n
    grind
  have cnt : (↑(ends T) : Set (Fin k)).ncard = 3 := (Set.ncard_coe_finset _).trans s
  have big (i) (m : i ∈ X) : 2 ≤ (room D i \ X).card := by
    have p := le_card_sdiff (X.erase i) (room D i)
    have e : room D i \ X.erase i = room D i \ X := by
      ext j; simp [memRoom];have a : ¬D.Adj i i := fun n => h.o _ _ n n
      grind
    rw [e,card_erase_of_mem m,show X.card = 3 by simp [X,n1,n2,n3]] at p
    simp only [X,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> omega
  have good : 3 ≤ (room D v \ X).card ∧ 3 ≤ (room D w \ X).card := by
    have sub : room D v \ {w} ⊆ room D v \ X := by
      intro j m
      obtain ⟨r,l⟩ := mem_sdiff.mp m
      have e := (memRoom ..).mp r
      refine mem_sdiff.mpr ⟨r,?_⟩
      simp only [X,mem_insert]
      rintro (rfl|rfl|a)
      · exact h.o _ _ uv e
      · exact h.o _ _ e e
      exact l a
    have z := card_le_card sub
    have := le_card_sdiff ({w} : Finset V) (room D v)
    rw [card_singleton] at this
    have f : room D w ⊆ room D w \ X := by
      intro j m
      have e := (memRoom ..).mp m
      refine mem_sdiff.mpr ⟨m,?_⟩
      simp only [X,mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact h.o _ _ uw e
      · exact h.o _ _ vw e
      exact h.o _ _ e e
    have := card_le_card f;omega
  have other : ∃ i, a i ≠ x := by
    by_contra! same
    have out : z ∉ ends T := (mem_sdiff.mp (show z ∈ univ \ ends T by rw [eq];simp)).2
    obtain ⟨i,b⟩ := memEnd out
    by_cases l : i ∈ ends T
    · have := (fam.only ⟨i,l⟩ z).mp (shadow h.ht b).symm
      exact xz ((same ⟨i,l⟩).symm.trans this.symm)
    have := where' i l
    have := (shadow h.ht b).ne
    grind
  apply h.bad
  apply oneMore h.ht fam q
  · exact fun i => ⟨room D (f (a i)) \ X,by have := big _ (q.loc _ (fam.parent i));omega,
      fun _ m => ⟨(mem_sdiff.mp m).2,(memRoom ..).mp (mem_sdiff.mp m).1⟩⟩
  obtain ⟨i,t⟩ := other
  refine ⟨i,room D (f (a i)) \ X,?_,fun _ m =>
    ⟨(mem_sdiff.mp m).2,(memRoom ..).mp (mem_sdiff.mp m).1⟩⟩
  rcases (where' _ (fam.parent i)).resolve_left t with a|a
  · rw [cnt,a,fy];exact good.1
  rw [cnt,a,fz];exact good.2


theorem noReverse [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) (leaf : Bundle T {z} p false) :
    False := by
  let D' := turned D false
  let T' := turned T false
  let C' (i : Fin 5) := C (-i)
  have ht : IsOrientedTree T' :=
    ⟨turnedAsym h.ht.1 false,by unfold T';rw [sameShadow];exact h.ht.2⟩
  have e : Bundle T' {z} p true :=
    ⟨leaf.ne,leaf.root,by unfold T';rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  have o := turnedAsym h.o false
  have tr : Tour D'.Adj U := reverseTour h.tr false
  have r : Ring D' U C' := by
    refine ⟨fun _ _ n => neg_injective (h.c.inj n),fun _ => h.c.out _,?_,
      fun _ n _ => (h.c.join _ n _).symm⟩
    intro i
    change D.Adj (C (-(i+1))) (C (-i))
    simpa only [show -(i+1)+1 = -i from (show ∀ i : Fin 5, -(i+1)+1 = -i by decide) i]
      using h.c.arc (-(i+1))
  have bad : ¬ContainsSubdigraph D' T' := by
    rintro ⟨g,m,t⟩
    exact h.bad ⟨g,m,fun i j => t j i⟩
  have sz := h.sz
  have num := topCount D C U
  have topEq (u) (m : u ∈ U) : down D' C' u + down D C u = 5 := by
    let H := univ.filter (fun i => ¬D.Adj u (C i))
    have eq : sites D' C' u = H.image Neg.neg := by
      ext i
      rw [memSites,mem_image]
      change D.Adj (C (-i)) u ↔ _
      constructor
      · intro n
        exact ⟨-i,mem_filter.mpr ⟨mem_univ _,h.o _ _ n⟩,neg_neg i⟩
      rintro ⟨j,a,rfl⟩
      rw [neg_neg];exact (h.c.join _ m j).resolve_left (mem_filter.mp a).2
    rw [← siteCard,eq,card_image_of_injective _ neg_injective,add_comm]
    simpa [H,down] using card_filter_add_card_filter_not (s := univ) (fun i => D.Adj u (C i))
  have q : top D C U = zeroes D' C' U ∪ low D' C' U := by
    ext u
    by_cases m : u ∈ U
    · have := topEq u m
      simp [top,zeroes,low,m];omega
    simp [top,zeroes,low,m]
  have dis : Disjoint (zeroes D' C' U) (low D' C' U) := Finset.disjoint_left.mpr
    (fun u a b => (ne_of_gt (mem_filter.mp b).2.1) (mem_filter.mp a).2)
  rw [q,card_union_of_disjoint dis] at num
  have small (w : Digraph V) (B : Fin 5 → V) (A : Digraph (Fin k))
      (t : IsOrientedTree A) (o : ∀ u v, w.Adj u v → ¬w.Adj v u)
      (b : ¬ContainsSubdigraph w A) (l : Bundle A {z} p true)
      (c : Ring w U B) (tr : Tour w.Adj U) :
      3 ≤ (zeroes w B U).card ∨ 5 ≤ (zeroes w B U).card + (low w B U).card := by
    have := lowFloor t o b l h.hk c tr sz
    omega
  have one := small D' C' T' ht o bad e r tr
  obtain ⟨d,m,_,a,b,_⟩ := facts h
  have n : (zeroes D' C' U).card ≥ 3 ∧ (zeroes D C U).card = 3 := by omega
  have hi : bill D C U ≤ 2 * ((low D C U).card + (low D' C' U).card) := by
    unfold bill low
    rw [card_filter,card_filter,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro u l
    have := topEq u l
    unfold defects;split_ifs <;> omega
  omega

noncomputable def adjacent (T : Digraph (Fin k)) (x : Fin k) := kids T x ∪ preds T x

theorem nearEq (ht : IsOrientedTree T) (i j : Fin k) :
    j ∈ adjacent T i ↔ (fromRel T.Adj).Adj i j := by
  simp only [adjacent,kids,preds,mem_union,mem_filter,mem_univ,true_and]
  exact ⟨fun e => e.elim (shadow ht) (fun n => (shadow ht n).symm),fun e => ((fromRel_adj ..).mp e).2⟩

theorem pathDegree [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) (s : (ends T).card ≤ 3) :
    ∀ i, (adjacent T i).card ≤ 2 := by
  let A := (ends T).filter (fun i => (preds T i).card ≤ 1)
  have small : A.card ≤ 2 := by
    by_contra! n
    have e : A = ends T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact sixTriple h hk (by rw [e] at n;omega) (fun i m =>
      (mem_filter.mp (show i ∈ A from e.symm ▸ m)).2)
  have cnt (i) : (adjacent T i).card = (kids T i).card + (preds T i).card :=
    card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ a b => h.ht.1 _ _ (mem_filter.mp a).2 (mem_filter.mp b).2))
  have min (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 ≤ (adjacent T i).card + (if i ∈ A then 1 else 0) := by
    by_cases e : i ∈ ends T
    · have := card_pos.mpr (someIn h.ht (by omega) e)
      rw [cnt];simp [A,e];split <;> omega
    obtain ⟨j,l⟩ := memEnd e
    have n : 1 ≤ (adjacent T i).card :=
      card_pos.mpr ⟨j,(nearEq h.ht ..).mpr (shadow h.ht l)⟩
    by_contra! m
    apply noReverse h hk (z := i) (p := j)
    refine ⟨Set.singleton_nonempty _,(shadow h.ht l).ne.symm,?_,fun x a => by obtain rfl := Set.mem_singleton_iff.mp a;exact l⟩
    intro x a u
    obtain rfl := Set.mem_singleton_iff.mp a
    rw [← nearEq h.ht]
    have t := (nearEq h.ht ..).mpr (shadow h.ht l)
    exact ⟨fun b => card_le_one.mp (by omega : (adjacent T x).card ≤ 1) _ b _ t,
      fun g => g.symm ▸ t⟩
  have out := allArrows h.ht (by omega)
  have p := arrowCols T univ univ
  have q := arrowRows T univ univ
  by_contra! m
  obtain ⟨i,v⟩ := m
  have z := sum_lt_sum min ⟨i,mem_univ _,by omega⟩
  simp_rw [cnt] at z
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    ← card_filter,filter_mem_eq_inter,univ_inter] at z
  unfold kids preds at z
  omega


def Rope (T : Digraph (Fin k)) (S : Finset (Fin k)) (p v : Fin k) :=
  p ∈ S ∧ v ∈ S ∧ p ∈ adjacent T v ∧
    ∀ x ∈ S, x ≠ v → ∀ y ∈ adjacent T x, y ∈ S

theorem advance {v : Fin k} (ht : IsOrientedTree T)
    (cap : ∀ i, (adjacent T i).card ≤ 2)
    (r : Rope T S p v) (small : S.card < k) :
    ∃ w ∉ S, adjacent T v = {p,w} ∧ Rope T (insert w S) v w := by
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < (univ \ S).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega)
  obtain ⟨w,l,d⟩ : ∃ w ∉ S, w ∈ adjacent T v := by
    by_contra! no
    have go (i j) (q : (fromRel T.Adj).Walk i j) : i ∈ S → j ∈ S := by
      induction q with
      | nil => exact id
      | @cons a b _ e _ ih =>
        intro m;apply ih
        have n := (nearEq ht ..).mpr e
        by_cases eq : a = v
        · by_contra h
          exact no b h (eq ▸ n)
        exact r.2.2.2 _ m eq b n
    exact (mem_sdiff.mp m).2 (go v u (Classical.choice (ht.2.1 v u)) r.2.1)
  have n : p ≠ w := fun y => l (y ▸ r.1)
  have sub : ({p,w} : Finset (Fin k)) ⊆ adjacent T v :=
    insert_subset r.2.2.1 (singleton_subset_iff.mpr d)
  have eq := (eq_of_subset_of_card_le sub (by simpa [n] using cap v)).symm
  refine ⟨w,l,eq,mem_insert_of_mem r.2.1,mem_insert_self ..,
    (nearEq ht ..).mpr ((nearEq ht ..).mp d).symm,?_⟩
  intro x m y b t
  by_cases z : x = v
  · rw [z,eq] at t
    rcases mem_insert.mp t with rfl|f
    · exact mem_insert_of_mem r.1
    exact mem_insert.mpr (Or.inl (mem_singleton.mp f))
  exact mem_insert_of_mem (r.2.2.2 _ ((mem_insert.mp m).resolve_left y) z _ t)

theorem tip [keyTour : Fact TournamentInput] {x y : Fin k} (h : Frame D T U C) (hk : 6 ≤ k)
    (zp : z ≠ p) (zx : z ≠ x) (px : p ≠ x) (yx : y ≠ x) (yp : y ≠ p) (yz : y ≠ z)
    (az : adjacent T z = {p}) (ap : adjacent T p = {z,x}) (ax : adjacent T x = {p,y})
    (yx' : T.Adj y x) (pz : T.Adj p z) : False := by
  let K : Finset (Fin k) := {z,p,x}
  have card : K.card = 3 := by simp [K,zp,zx,px]
  obtain ⟨X,sub,l,a,r⟩ := takeOne h
  have sz := h.sz
  obtain ⟨g,q⟩ := kernel h.ht (restrictTour h.tr sub)
    (card_pos.mp (by omega)) (S := K) (by omega) (by omega)
  have yn : y ∉ K := by simp [K,yz,yp,yx]
  obtain ⟨i,e⟩ := card_pos.mp (show 0 < (sites D C (g y)).card from a _ (q.loc _ yn))
  obtain ⟨u,m,n,d⟩ := r (i-1)
  obtain ⟨v,b,vx,bx,vb,vi,bi,t,vz,zv⟩ :
      ∃ v b, v ∉ X ∧ b ∉ X ∧ v ≠ b ∧ v ≠ C i ∧ b ≠ C i ∧
        D.Adj v b ∧ (T.Adj p x → D.Adj v (C i)) ∧ (T.Adj x p → D.Adj (C i) v) := by
    by_cases j : T.Adj p x
    · refine ⟨C (i-1),u,fun l => h.c.out _ (sub l),n,
        fun a => h.c.out _ (a.symm ▸ m),h.c.inj.ne ?_,fun z => h.c.out _ (z ▸ m),d,
        fun _ => by simpa using h.c.arc (i-1),fun f => (h.ht.1 _ _ j f).elim⟩
      exact (show ∀ i : Fin 5, i-1 ≠ i by decide) i
    have ne := distinctSites i
    exact ⟨_,_,fun l => h.c.out _ (sub l),fun l => h.c.out _ (sub l),h.c.inj.ne ne.2.2.symm,
      h.c.inj.ne ne.1.symm,h.c.inj.ne ne.2.1,h.c.arc _,fun f => (j f).elim,fun _ => h.c.arc i⟩
  let f (j) := if j = z then b else if j = p then v else C i
  have fz : f z = b := by simp [f]
  have fp : f p = v := by simp [f,zp.symm]
  have fx : f x = C i := by simp [f,px.symm,zx.symm]
  have direction (j l) (a : T.Adj j l) :
      (j = z → l = p) ∧ (j = p → l = z ∨ l = x) ∧ (j = x → l = p ∨ l = y) := by
    have t := (nearEq h.ht ..).mpr (shadow h.ht a)
    constructor
    · intro r;rw [r,az] at t;exact mem_singleton.mp t
    constructor
    · intro r;rw [r,ap] at t;simpa using t
    intro r;rw [r,ax] at t;simpa using t
  have no := h.ht.1 _ _ yx'
  have noz := h.ht.1 _ _ pz
  apply h.bad
  refine patch q (f := f) (Y := univ)
    ⟨?_,fun _ _ => mem_univ _,?_⟩ ?_ ?_ ?_
  · intro j m l n e
    simp only [K,mem_coe,mem_insert,mem_singleton] at m n
    grind
  · intro j m l _ e
    have r := direction _ _ e
    simp only [K,mem_insert,mem_singleton] at m
    grind
  · intro j m
    unfold f;split_ifs <;> first | exact bx | exact vx | exact fun g => h.c.out _ (sub g)
  · intro j m l e
    have r := direction _ _ e
    simp only [K,mem_insert,mem_singleton] at m ⊢
    grind
  intro j m l w a
  have t := (nearEq h.ht ..).mpr (shadow h.ht a).symm
  have d := (memSites ..).mp e
  simp only [K,mem_insert,mem_singleton] at m w
  rcases w with rfl|rfl|rfl
  · rw [az] at t;simp at t;grind
  · rw [ap] at t;simp at t;grind
  rw [ax] at t;simp at t;grind


theorem sixSmall [keyTour : Fact TournamentInput] (h : Frame D T U C) (hk : k = 6) (s : (ends T).card ≤ 3) : False := by
  have cap := pathDegree h hk s
  obtain ⟨z,p,l⟩ := h.leaf
  have e : T.Adj p z := l.sense _ rfl
  have zp := (shadow h.ht e).ne.symm
  have leaf : adjacent T z = {p} := by
    ext j;rw [nearEq h.ht,mem_singleton];exact l.leaf _ rfl _
  let A : Finset (Fin k) := {p,z}
  have a : A.card = 2 := by simp [A,zp.symm]
  have b : Rope T A z p := by
    refine ⟨by simp [A],by simp [A],(nearEq h.ht ..).mpr (shadow h.ht e),?_⟩
    intro i m n j t
    have eq : i = z := mem_singleton.mp ((mem_insert.mp m).resolve_left n)
    rw [eq,leaf,mem_singleton] at t; simp [A,t]
  obtain ⟨x,nx,ap,r⟩ := advance h.ht cap b (by omega)
  have c := card_insert_of_notMem nx
  obtain ⟨y,ny,ax,u⟩ := advance h.ht cap r (by omega)
  have d := card_insert_of_notMem ny
  obtain ⟨j,nj,ay,v⟩ := advance h.ht cap u (by omega)
  have cnt := card_insert_of_notMem nj
  obtain ⟨w,nw,aj,q⟩ := advance h.ht cap v (by omega)
  have size := card_insert_of_notMem nw
  have all : insert w (insert j (insert y (insert x A))) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  simp only [A,mem_insert,mem_singleton,not_or] at nx ny nj nw
  have aw : adjacent T w = {j} := by
    ext i
    rw [mem_singleton]
    refine ⟨?_,fun t => t.symm ▸ q.2.2.1⟩
    intro m
    have edge := (nearEq h.ht ..).mp m
    have n := edge.ne
    have t := (nearEq h.ht ..).mpr edge.symm
    have p : i ∈ insert w (insert j (insert y (insert x A))) := by rw [all];exact mem_univ _
    simp only [A,mem_insert,mem_singleton] at p
    rcases p with a|a|a|a|a|a
    · exact (n a.symm).elim
    · exact a
    · rw [a,ay] at t;simp at t;grind
    · rw [a,ax] at t;simp at t;grind
    · rw [a,ap] at t;simp at t;grind
    rw [a,leaf] at t;simp at t;grind
  have e' : T.Adj j w := by
    have t := (nearEq h.ht ..).mp q.2.2.1
    rcases ((fromRel_adj ..).mp t).2 with g|g
    · apply False.elim
      apply noReverse h hk (z := w) (p := j)
      refine ⟨Set.singleton_nonempty _,(Ne.symm nw.1),?_,fun a m => by obtain rfl := Set.mem_singleton_iff.mp m;exact g⟩
      intro a m u
      obtain rfl := Set.mem_singleton_iff.mp m
      rw [← nearEq h.ht,aw,mem_singleton]
    exact g
  have link : (fromRel T.Adj).Adj x y :=
    (nearEq h.ht ..).mp (by rw [ax];simp)
  rcases ((fromRel_adj ..).mp link).2 with f|f
  · exact tip h (by omega) nw.1 nw.2.1 nj.1 (Ne.symm ny.1) (Ne.symm nj.2.1) (Ne.symm nw.2.2.1) aw
      (aj.trans (pair_comm ..)) (ay.trans (pair_comm ..)) f e'
  exact tip h (by omega) zp (Ne.symm nx.2) (Ne.symm nx.1) ny.1 ny.2.1 ny.2.2 leaf ap ax f e

theorem impossible [keyTour : Fact TournamentInput] (h : Frame D T U C) : False := by
  have n := (facts h).2.2.2.2.2
  by_cases hk : k = 6
  · have lt : (ends T).card < k := by
      obtain ⟨z,p,e⟩ := h.leaf
      have r : T.Adj p z := e.sense _ rfl
      have l : ends T ⊂ univ := ⟨subset_univ _,fun h => notEnd r (h (mem_univ _))⟩
      simpa using card_lt_card l
    by_cases s : (ends T).card ≤ 3
    · exact sixSmall h hk s
    by_cases y : (ends T).card = 4
    · exact sixFour h hk y
    exact sixStar h hk (by omega)
  by_cases s : (ends T).card ≤ 2
  · exact few h (by omega) s
  by_cases b : (ends T).card = 3
  · exact triple h (by omega) b
  by_cases t : (ends T).card = 4
  · exact four h (by omega) t
  by_cases x : k = 7
  · exact sevenLarge h x (by omega)
  exact manyEnds h (by omega) (by omega)


inductive Schedule (T : Digraph (Fin k)) : Finset (Fin k) → ℕ → Prop where
  | base (A : Finset (Fin k)) : Schedule T A (fee A.card)
  | step {A B : Finset (Fin k)} {n : ℕ} : Apart T A B → Disjoint A B →
      Schedule T B n → Schedule T (A ∪ B) (max (fee A.card) (A.card + n))

omit [Fintype V] in
theorem assemble [keyTour : Fact TournamentInput] {n : ℕ} (ht : IsOrientedTree T) (tr : Tour D.Adj X)
    (order : Schedule T A n) (sz : n ≤ X.card) : ∃ f, Part D T A X f := by
  induction order generalizing X with
  | base A => exact onPart ht tr sz
  | @step A B n sep _ _ ih =>
    obtain ⟨f,h⟩ := onPart ht tr (A := A) (by omega)
    have z := le_card_sdiff (A.image f) X
    have : (A.image f).card ≤ A.card := card_image_le
    obtain ⟨g,q⟩ := ih (restrictTour tr sdiff_subset) (by omega : n ≤ (X \ A.image f).card)
    exact splice h q sep

omit [Fintype V] in
theorem scheduleReserve [keyTour : Fact TournamentInput] {n : ℕ} (ht : IsOrientedTree T) (tr : Tour D.Adj U)
    (order : Schedule T (univ \ K) n) (sz : n + X.card ≤ U.card) :
    ∃ g, Core D T (↑K) (U \ X) g := by
  have := le_card_sdiff X U
  obtain ⟨g,h⟩ := assemble ht (restrictTour tr sdiff_subset) order (by omega : n ≤ (U \ X).card)
  exact ⟨g,corePart h⟩

theorem wideEnds [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (tr : Tour D.Adj X)
    (ends' : K ⊆ ends T) (sp : Split T (univ \ K))
    (size : max 2 (2*(k-K.card)-4) ≤ X.card) (small : k-K.card = 3 → 3 ≤ X.card)
    (wide : K.card ≤ Y.card) (send : ∀ u ∈ X, ∀ v ∈ Y, D.Adj u v)
    (dis : Disjoint X Y) : ContainsSubdigraph D T := by
  obtain ⟨g,q⟩ := save ht tr sp size small
  apply finish q (fun _ a _ _ e => notEnd e (ends' a)) (X := Y)
  obtain ⟨u,_⟩ := card_pos.mp (by omega : 0 < X.card)
  apply paint u wide
  exact fun _ a _ b => endOption q (ends' a) (fun e => Finset.disjoint_left.mp dis e b)
    (fun _ m _ => send _ (q.loc _ m) _ b)

theorem nineHeavy [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (tr : Tour D.Adj U)
    (hk : 9 ≤ k) (sz : 2*k-5 ≤ U.card)
    (inj : Function.Injective C) (out : ∀ i, C i ∉ U)
    (price : bill D C U + (zeroes D C U).card ≤ 9)
    (big : 5 ≤ (ends T).card) (m : i ∈ ends T) (deg : 2 ≤ (preds T i).card) :
    ContainsSubdigraph D T := by
  obtain ⟨K,sub,inc,cnt⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr m) (by simp) big
  have sp := endsSplit ht (by omega) (by omega) inc (singleton_subset_iff.mp sub) deg
  have l := fullCount D C U
  have xu : full D C U ⊆ U := filter_subset _ _
  apply wideEnds ht (restrictTour tr xu) inc sp (by omega) (by omega) (Y := univ.image C)
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,cnt]
  · intro x hx y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact siteFull hx j
  apply Finset.disjoint_left.mpr
  intro x m n
  obtain ⟨j,_,rfl⟩ := mem_image.mp n
  exact out j (xu m)


theorem eightExact [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : U.card = 2*k-5)
    (cheap : bill D C U + (zeroes D C U).card ≤ 8) : ContainsSubdigraph D T := by
  by_contra bad
  exact impossible (T := T) (D := D) (U := U) (C := C)
    ⟨ht,o,bad,c,tr,sz,⟨z,p,leaf⟩,cheap,hk⟩

theorem eight [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (leaf : Bundle T {z} p true) (hk : 2 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (cheap : bill D C U + (zeroes D C U).card ≤ 8) : ContainsSubdigraph D T := by
  obtain ⟨X,sub,b⟩ := exists_subset_card_eq sz
  have h : Ring D X C := ⟨c.inj,fun i m => c.out i (sub m),c.arc,fun _ m => c.join _ (sub m)⟩
  by_cases small : k = 2
  · obtain ⟨q,t⟩ := pairInfo h (restrictTour tr sub) o 0
    obtain ⟨f,i,_,e⟩ := place hk ht (by omega : (pair C X 0).card = 2*k-2) q
    exact ⟨f,i,e⟩
  apply eightExact ht o leaf (by omega) h (restrictTour tr sub) b
  exact le_trans (Nat.add_le_add (sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _))
    (card_le_card (filter_subset_filter _ sub))) cheap

theorem bothEight [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    {b : Bool} (leaf : Bundle T {z} p b) (hk : 2 ≤ k)
    (c : Ring (turned D b) U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (cheap : bill (turned D b) C U + (zeroes (turned D b) C U).card ≤ 8) :
    ContainsSubdigraph D T := by
  have ht' : IsOrientedTree (turned T b) :=
    ⟨turnedAsym ht.1 b,by rw [sameShadow];exact ht.2⟩
  have f : Bundle (turned T b) {z} p true :=
    ⟨leaf.ne,leaf.root,by rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  obtain ⟨g,gi,ge⟩ := eight ht' (turnedAsym o b) f hk c (reverseTour tr b) sz cheap
  refine ⟨g,gi,?_⟩
  cases b
  · exact fun i j => ge j i
  exact ge


end BurrGA.Epsilon
/- Sumner's universal tournament conjecture.
Credit: @rafajero
Adapted from our proof in lefttosolve2/open-math-agents PR #286059
(commit 07799eccbd72e22083e49c6c8acfcf566ccef011) of the same conjecture.
This version proves the relation-based statement by constructing the orientation
of SimpleGraph.fromRel and using a function with explicit arc preservation.
The predicates IsTournament and IsOrientation below follow Formal Conjectures
(Digraph, Apache License 2.0, copyright 2026 The Formal Conjectures Authors).
This proof builds on the centroid-descent manuscript and Lean modules
by @neeldhara, neeldhara/open-math-agents, commit
d6e5c793951b654737fdea22a83bf0af7453a832, research/sumner/centroid-descent.
It incorporates and adapts Arborescence, ArbFinset, Copy, Host, CutTree,
Plant, Group, DrossHavet, Reach, Endgame, HostCount, Cut, Neighbour,
SinkPairs, and the forest-completion argument of @Stefano299.
The quota and descent steps of R24324 through R24326 are followed by a
two-branch placement and a counting dichotomy on the pruned largest branch.
See extraPressure, heavyQuota, deepPay, largeOut, largeIn, noNarrow. -/
section
open Finset
open scoped Classical

namespace Arborescence

structure Tree (V : Type*) where
  root : V
  parent : V → V
  rank : V → ℕ
  lower : ∀ x, x ≠ root → rank (parent x) < rank x

variable {V : Type*} (T : Tree V) {M k : ℕ} (arc : ℕ → ℕ → Prop)

def Leaf (x : V) : Prop := ¬∃ y : V, y ≠ T.root ∧ T.parent y = x

def Feedback (M : ℕ) : Prop :=
  ∀ j i, j < i → i < M → i-j ≤ 2*((Ioc j i).filter (arc j)).card

structure Partial (M k : ℕ) (f : V → ℕ) : Prop where
  root : f T.root = 0
  bound : ∀ x, f x < k ∨ f x = M
  unique : ∀ x y, f x < M → f x = f y → x = y
  edge : ∀ x, x ≠ T.root → f x < M →
      f (T.parent x) < f x ∧ arc (f (T.parent x)) (f x)
  greedy : ∀ x i, x ≠ T.root → f (T.parent x) < i → i < f x → i < k →
      arc (f (T.parent x)) i →
      ∃ y, f y = i ∧ f (T.parent y) ≤ f (T.parent x)

variable [Fintype V]

omit [Fintype V] in
theorem preferred_min (S : Finset V) (score : V → ℕ) (y : V) (hn : S.Nonempty) :
    ∃ x ∈ S, (∀ z ∈ S, score x ≤ score z) ∧ (y ∈ S → score y = 0 → x = y) := by
  by_cases h : y ∈ S ∧ score y = 0
  · exact ⟨y,h.1,fun z _ => by rw [h.2]; omega,fun _ _ => rfl⟩
  obtain ⟨x,hx,least⟩ := exists_min_image S score hn
  exact ⟨x,hx,least,fun hy hzero => (h ⟨hy,hzero⟩).elim⟩

theorem scan (p : V) (hM : 0 < M) (hk : 1 ≤ k) (hkM : k ≤ M) :
    ∃ f, Partial T arc M k f ∧
      (2 ≤ k → p ≠ T.root → T.parent p = T.root → arc 0 1 → f p = 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      let f := fun x : V => if x = T.root then 0 else M
      refine ⟨f, ⟨by simp [f], ?_, ?_, ?_, ?_⟩, by omega⟩
      · intro x
        by_cases e : x = T.root <;> simp [f,e]
      · intro x y hx he
        by_cases e : x = T.root
        · by_cases e' : y = T.root
          · exact e.trans e'.symm
          · simp [f,e,e'] at he
            omega
        · simp [f,e] at hx
      · intro x hx hlt
        simp [f,hx] at hlt
      · intro x i _ hp _ hi
        omega
    obtain ⟨f,H,pref⟩ := ih (by omega) (by omega)
    let S := univ.filter fun x : V =>
      x ≠ T.root ∧ f x = M ∧ f (T.parent x) < k ∧ arc (f (T.parent x)) k
    have active : p ≠ T.root → T.parent p = T.root → arc 0 1 →
        (p ∈ S ∧ f (T.parent p) = 0 ∧ k = 1) ∨ (f p = 1 ∧ 1 < k) := by
      intro pr pp ha
      by_cases hk : 1 < k
      · exact Or.inr ⟨pref hk pr pp ha,hk⟩
      have zero := H.root
      have hr : f p ≠ 0 := fun e => pr (H.unique p T.root (by omega) (e.trans zero.symm))
      have hp : f p = M := by have := H.bound p; omega
      have pk : k = 1 := by omega
      have par : f (T.parent p) = 0 := pp ▸ H.root
      exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,pr,hp,by omega,by rw [par,pk]; exact ha⟩,
        par,pk⟩
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy,least,priority⟩ := preferred_min S (fun x => f (T.parent x)) p hs
      obtain ⟨yr,yM,yp,ya⟩ := (mem_filter.mp hy).2
      let g := fun x => if x = y then k else f x
      have prev : ∀ x, g x < k → g x = f x := by
        intro x hx
        by_cases e : x = y
        · simp [g,e] at hx
        · simp [g,e]
      have stays : ∀ x, f x < k → g x = f x := by
        intro x hx
        have e : x ≠ y := by rintro rfl; omega
        simp [g,e]
      have old : ∀ x, g x ≤ f x := by
        intro x
        by_cases e : x = y
        · simp only [g,e,if_true,yM]
          omega
        · simp [g,e]
      refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [stays T.root (by rw [H.root]; omega), H.root]
      · intro x
        by_cases e : x = y
        · simp [g,e]
        · have := H.bound x
          simp only [g,e,if_false]
          omega
      · intro x z hx he
        by_cases e : x = y
        · by_cases e' : z = y
          · exact e.trans e'.symm
          · have := H.bound z
            simp [g,e,e'] at he
            omega
        · by_cases e' : z = y
          · have := H.bound x
            simp [g,e,e'] at he
            omega
          · apply H.unique x z
            · simpa [g,e] using hx
            · simpa [g,e,e'] using he
      · intro x hx hlt
        by_cases e : x = y
        · rw [e, stays _ yp]
          simpa [g] using And.intro yp ya
        · have fx : g x = f x := by simp [g,e]
          rw [fx] at hlt ⊢
          obtain ⟨hp,ha⟩ := H.edge x hx hlt
          have := H.bound x
          rw [stays _ (by omega)]
          exact ⟨hp,ha⟩
      · intro x i hx hp hlt hi ha
        have ee := prev (T.parent x) (by omega)
        rw [ee] at hp ha ⊢
        have oldx := old x
        by_cases eq : i = k
        · subst i
          have := H.bound x
          have xS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx,by omega,hp,ha⟩
          exact ⟨y,by simp [g],(old _).trans (least x xS)⟩
        obtain ⟨z,hz,hpz⟩ := H.greedy x i hx hp (by omega) (by omega) ha
        exact ⟨z,(stays z (by omega)).trans hz,(old _).trans hpz⟩
      · intro _ pr pp ha
        rcases active pr pp ha with ⟨mem,zero,one⟩ | ⟨old,lt⟩
        · have eq := priority mem zero
          simp [g,eq,one]
        · exact (stays _ (by omega)).trans old
    · refine ⟨f,⟨H.root,?_,H.unique,H.edge,?_⟩,?_⟩
      · intro x
        have := H.bound x
        omega
      · intro x i hx hp hlt hi ha
        by_cases e : i = k
        · subst i
          have := H.bound x
          exact (hs ⟨x,mem_filter.mpr ⟨mem_univ _,hx,by omega,hp,ha⟩⟩).elim
        exact H.greedy x i hx hp hlt (by omega) ha
      · intro _ pr pp ha
        rcases active pr pp ha with ⟨mem,_,_⟩ | ⟨old,_⟩
        · exact (hs ⟨p,mem⟩).elim
        · exact old

theorem crossing {f : V → ℕ} (H : Partial T arc M M f)
    (missing : ∃ x, f x = M) (i : ℕ) (hi : i < M) (free : ∀ x, f x ≠ i) :
    ∃ y : V, y ≠ T.root ∧ f (T.parent y) < i ∧ i < f y ∧
      ∀ z : V, z ≠ T.root → f (T.parent y) < f (T.parent z) →
        f (T.parent z) ≤ i → f z ≤ i := by
  let S := univ.filter fun x => i < f x
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image S T.rank ne
  have fx := (mem_filter.mp hx).2
  have xr : x ≠ T.root := by
    rintro rfl
    have := H.root
    omega
  have xp : f (T.parent x) < i := by
    have := free (T.parent x)
    by_contra hf
    have lower := T.lower x xr
    have high := hmin (T.parent x) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    omega
  let Q := univ.filter fun y =>
    y ≠ T.root ∧ f (T.parent y) < i ∧ i < f y
  have hn : Q.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,xr,xp,fx⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image Q (fun y => f (T.parent y)) hn
  obtain ⟨yr,yp,fy⟩ := (mem_filter.mp hy).2
  refine ⟨y,yr,yp,fy,?_⟩
  intro z zr h1 h2
  have := free (T.parent z)
  by_contra h3
  have hz : z ∈ Q := mem_filter.mpr ⟨mem_univ _,zr,by omega,by omega⟩
  exact (not_le.mpr h1) (hmax z hz)

theorem interval {f : V → ℕ} (H : Partial T arc M M f)
    (feedback : Feedback arc M) (missing : ∃ x, f x = M)
    (i : ℕ) (hi : i < M) (free : ∀ x, f x ≠ i) :
    ∃ j < i, i-j ≤ (univ.filter fun x => j < f x ∧ f x ≤ i).card +
      ((univ.filter fun x => j < f x ∧ f x ≤ i).filter (Leaf T)).card := by
  obtain ⟨y,yr,yp,fy,closed⟩ := crossing T arc H missing i hi free
  let j := f (T.parent y)
  let B := univ.filter fun x => j < f x ∧ f x ≤ i
  let S := B.filter fun x => f (T.parent x) ≤ j
  let C := B.filter fun x => ¬ f (T.parent x) ≤ j
  let A := (Ioc j i).filter (arc j)
  let D := B.filter fun x => ¬ Leaf T x
  have hS : A.card ≤ S.card := by
    apply card_le_card_of_surjOn f
    intro s hs
    obtain ⟨hsi,ha⟩ := mem_filter.mp hs
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hsi
    obtain ⟨z,hz,hp⟩ := H.greedy y s yr hl (by omega) (by omega) ha
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,hp⟩,hz⟩
  have hC : D.card ≤ C.card := by
    apply card_le_card_of_surjOn T.parent
    intro x hx
    obtain ⟨xb,xd⟩ := mem_filter.mp hx
    obtain ⟨xl,xr⟩ := (mem_filter.mp xb).2
    obtain ⟨z,zr,pz⟩ := not_not.mp xd
    have zp : j < f (T.parent z) := by rw [pz]; exact xl
    have zm : f z ≤ i := closed z zr zp (by rw [pz]; exact xr)
    have ze := (H.edge z zr (by omega)).1
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,zm⟩,
      not_le.mpr zp⟩,pz⟩
  have split : S.card + C.card = B.card :=
    card_filter_add_card_filter_not (s := B) (fun x => f (T.parent x) ≤ j)
  have leaves : (B.filter (Leaf T)).card + D.card = B.card :=
    card_filter_add_card_filter_not (s := B) (Leaf T)
  have feed : i-j ≤ 2*A.card := feedback j i yp hi
  refine ⟨j,yp,?_⟩
  change i-j ≤ B.card+(B.filter (Leaf T)).card
  omega

def beforeSet (f : V → ℕ) (k : ℕ) := univ.filter fun x => f x < k

theorem bound {f : V → ℕ} (H : Partial T arc M M f)
    (feedback : Feedback arc M) (missing : ∃ x, f x = M) (k : ℕ) (hk : k ≤ M) :
    k ≤ (beforeSet f k).card + ((beforeSet f k).filter (Leaf T)).card := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => omega
    | succ i =>
      by_cases h : ∃ x, f x = i
      · obtain ⟨x,hx⟩ := h
        have sub : beforeSet f i ⊂ beforeSet f (i+1) := by
          constructor
          · intro y hy
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans (by omega)⟩
          · intro rev
            have hi : x ∈ beforeSet f (i+1) := mem_filter.mpr ⟨mem_univ _,by omega⟩
            have := (mem_filter.mp (rev hi)).2
            omega
        have hA := card_lt_card sub
        have hL := card_le_card (filter_subset_filter (Leaf T) sub.1)
        have := ih i (by omega) (by omega)
        omega
      · obtain ⟨j,hj,intervalCost⟩ :=
          interval T arc H feedback missing i (by omega) (not_exists.mp h)
        let B := univ.filter fun x => j < f x ∧ f x ≤ i
        have eq : beforeSet f (i+1) = beforeSet f (j+1) ∪ B := by
          ext x
          simp [beforeSet,B]
          omega
        have disj : Disjoint (beforeSet f (j+1)) B := by
          rw [disjoint_left]
          intro x hx hb
          have := (mem_filter.mp hx).2
          have := (mem_filter.mp hb).2
          omega
        have disj' : Disjoint ((beforeSet f (j+1)).filter (Leaf T)) (B.filter (Leaf T)) :=
          disj.mono (filter_subset _ _) (filter_subset _ _)
        rw [eq,filter_union,card_union_of_disjoint disj,card_union_of_disjoint disj']
        have := ih (j+1) (by omega) (by omega)
        change i-j ≤ B.card + (B.filter (Leaf T)).card at intervalCost
        omega

theorem missing_leaf {f : V → ℕ} (H : Partial T arc M M f)
    (missing : ∃ x, f x = M) : ∃ x, Leaf T x ∧ f x = M := by
  let S := univ.filter fun x => f x = M
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S T.rank ne
  have fx := (mem_filter.mp hx).2
  refine ⟨x,?_,fx⟩
  rintro ⟨y,yr,py⟩
  have fy : f y = M := by
    rcases H.bound y with hy | hy
    · have hp := (H.edge y yr hy).1
      rw [py] at hp
      omega
    · exact hy
  have lt := T.lower y yr
  rw [py] at lt
  exact (not_le.mpr lt) (hmax y (mem_filter.mpr ⟨mem_univ _,fy⟩))

theorem ordered (p : V) (feedback : Feedback arc M) (nonempty : 1 ≤ M)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ M+1) :
    ∃ f : V → ℕ, Function.Injective f ∧ f T.root = 0 ∧ (∀ x, f x < M) ∧
    (∀ x, x ≠ T.root → f (T.parent x) < f x ∧ arc (f (T.parent x)) (f x)) ∧
    (2 ≤ M → p ≠ T.root → T.parent p = T.root → f p = 1) := by
  obtain ⟨f,H,pref⟩ := scan T arc p nonempty nonempty (le_refl M)
  have full : ∀ x, f x < M := by
    intro y
    by_contra hy
    have missing : ∃ x, f x = M := ⟨y,(H.bound y).resolve_left hy⟩
    obtain ⟨x,leaf,fx⟩ := missing_leaf T arc H missing
    have hx : x ∉ beforeSet f M := by simp [beforeSet,fx]
    have h1 : beforeSet f M ⊂ univ :=
      ⟨subset_univ _,fun rev => hx (rev (mem_univ x))⟩
    have h2 : (beforeSet f M).filter (Leaf T) ⊂ univ.filter (Leaf T) :=
      ⟨filter_subset_filter (Leaf T) h1.1,fun rev =>
        hx (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,leaf⟩))).1⟩
    have hV := card_lt_card h1
    rw [card_univ] at hV
    have hL := card_lt_card h2
    have := bound T arc H feedback missing M (le_refl M)
    omega
  refine ⟨f,fun x y eq => H.unique x y (full x) eq,H.root,full,
    fun x hx => H.edge x hx (full x), ?_⟩
  intro hm pr pp
  apply pref hm pr pp
  by_contra bad
  have ff := feedback 0 1 (by omega) hm
  have emp : (Ioc 0 1).filter (arc 0) = ∅ := by
    ext z
    simp
    intro l r
    rw [l] at r
    exact bad r
  rw [emp,card_empty] at ff
  omega

def move (i j k : ℕ) := if k = i then j else if i < k ∧ k ≤ j then k-1 else k

theorem move_injective {i j : ℕ} (h : i < j) : Function.Injective (move i j) := by
  intro k l he
  unfold move at he
  split_ifs at he <;> omega

theorem lost {i j k l : ℕ} (h : i < j) (old : k < l)
    (rev : ¬ move i j k < move i j l) : k = i ∧ i < l ∧ l ≤ j := by
  unfold move at rev
  split_ifs at rev <;> omega

theorem gained {i j k : ℕ} (h : i < k) (h' : k ≤ j) :
    move i j k < move i j i := by
  unfold move
  split_ifs <;> omega

variable {W : Type*} [Fintype W] (R : W → W → Prop)

noncomputable def forward (g : W → Fin (Fintype.card W)) :=
  (univ : Finset (W × W)).filter fun e => R e.1 e.2 ∧ g e.1 < g e.2

theorem median (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W) :
    ∃ w : ℕ → W, (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j)
      ∧ Feedback (fun i j => R (w i) (w j)) (Fintype.card W) := by
  let S := (univ : Finset (W → Fin (Fintype.card W))).filter Function.Injective
  have ne : S.Nonempty := ⟨Fintype.equivFin W,
    mem_filter.mpr ⟨mem_univ _,(Fintype.equivFin W).injective⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image S (fun g => (forward R g).card) ne
  have inj := (mem_filter.mp hf).2
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩
  let e := Equiv.ofBijective f bij
  let w := fun k : ℕ => e.symm (if h : k < Fintype.card W then ⟨k,h⟩ else ⟨0,nonempty⟩)
  have pos : ∀ i, i < Fintype.card W → (f (w i)).val = i := by
    intro i hi
    change (e (e.symm _)).val = i
    rw [Equiv.apply_symm_apply]
    simp [hi]
  have atPos : ∀ x, w (f x).val = x :=
    fun x => inj (Fin.val_inj.mp (pos _ (f x).isLt))
  have wu : ∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j := by
    intro i j hi hj he
    have h1 := pos i hi
    rw [he,pos _ hj] at h1
    exact h1.symm
  refine ⟨w,wu,?_⟩
  intro i j hij hj
  have hi := hij.trans hj
  have valid : ∀ k, k < Fintype.card W → move i j k < Fintype.card W := by
    intro k hk
    unfold move
    split_ifs <;> omega
  let g := fun x => (⟨move i j (f x).val,valid _ (f x).isLt⟩ : Fin (Fintype.card W))
  have ginj : Function.Injective g := by
    intro x y he
    exact inj (Fin.val_inj.mp (move_injective hij (congrArg Fin.val he)))
  have maxle := hmax g (mem_filter.mpr ⟨mem_univ _,ginj⟩)
  let A := (Ioc i j).filter fun k => R (w i) (w k)
  let B := (Ioc i j).filter fun k => ¬ R (w i) (w k)
  have hA : (forward R f \ forward R g).card ≤ A.card := by
    apply card_le_card_of_surjOn (fun k => (w i,w k))
    rintro ⟨x,y⟩ he
    obtain ⟨hfwd,hrev⟩ := mem_sdiff.mp he
    obtain ⟨hr,hxy⟩ := (mem_filter.mp hfwd).2
    have hg : ¬g x < g y := fun h => hrev (mem_filter.mpr ⟨mem_univ _,hr,h⟩)
    obtain ⟨hx,hlo,hhi⟩ := lost (k := (f x).val) (l := (f y).val) hij hxy hg
    have xx : w i = x := by rw [←hx,atPos]
    refine ⟨(f y).val,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,?_⟩,?_⟩
    · rw [xx,atPos]
      exact hr
    · simp only [xx,atPos]
  have hB : B.card ≤ (forward R g \ forward R f).card := by
    apply card_le_card_of_injOn (fun k => (w k,w i))
    · intro k hk
      obtain ⟨h0,hn⟩ := mem_filter.mp hk
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h0
      have hh := hu.trans_lt hj
      have hr := (total (w i) (w k) (fun he => hl.ne (wu i k hi hh he))).resolve_left hn
      apply mem_sdiff.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_univ _,hr,?_⟩
        change move i j (f (w k)).val < move i j (f (w i)).val
        rw [pos _ hh,pos _ hi]
        exact gained hl hu
      · intro bad
        have rev : (f (w k)).val < (f (w i)).val := (mem_filter.mp bad).2.2
        rw [pos _ hh,pos _ hi] at rev
        omega
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2.trans_lt hj
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2.trans_lt hj
      exact wu k l klt llt (congrArg Prod.fst he)
  have hm := card_sdiff_add_card (forward R f) (forward R g)
  have hn := card_sdiff_add_card (forward R g) (forward R f)
  rw [union_comm] at hn
  have eq : A.card+B.card = j-i := by
    rw [← Nat.card_Ioc]
    exact card_filter_add_card_filter_not _
  change j-i ≤ 2*A.card
  omega

theorem dross_havet_preferred (p : V)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x) (nonempty : 0 < Fintype.card W)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ Fintype.card W+1) :
    ∃ (g : V → W) (w : ℕ → W), Function.Injective g ∧
      (∀ x, x ≠ T.root → R (g (T.parent x)) (g x)) ∧
      (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j) ∧
      Feedback (fun i j => R (w i) (w j)) (Fintype.card W) ∧
      g T.root = w 0 ∧ (p ≠ T.root → T.parent p = T.root → g p = w 1) := by
  obtain ⟨w,wu,feedback⟩ := median R total nonempty
  obtain ⟨f,inj,root,bounded,edge,pref⟩ :=
    ordered T (fun i j => R (w i) (w j)) p feedback nonempty size
  refine ⟨fun x => w (f x),w,?_,fun x hx => (edge x hx).2,wu,feedback,?_,?_⟩
  · intro x y he
    exact inj (wu _ _ (bounded x) (bounded y) he)
  · exact congrArg w root
  · intro pr pp
    have lt := (edge p pr).1
    rw [pp,root] at lt
    have := bounded p
    exact congrArg w (pref (by omega) pr pp)

theorem dross_havet (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ Fintype.card W+1) :
    ∃ g : V → W, Function.Injective g ∧ (∀ x, x ≠ T.root → R (g (T.parent x)) (g x)) := by
  obtain ⟨g,_,inj,edge,_⟩ := dross_havet_preferred T R T.root total nonempty size
  exact ⟨g,inj,edge⟩

end Arborescence
end

section
open Finset
open scoped Classical
namespace Arborescence
variable {V W : Type*} (S : Finset W) (top : W) (parent : W → W) (rank : W → ℕ)

def Terminal (x : W) : Prop := ¬∃ y ∈ S, y ≠ top ∧ parent y = x

structure Rooted : Prop where
  mem : top ∈ S
  closed : ∀ y ∈ S, y ≠ top → parent y ∈ S
  lower : ∀ y ∈ S, y ≠ top → rank (parent y) < rank y

variable {S top parent rank} (rooted : Rooted S top parent rank)

noncomputable def Rooted.tree : Tree S where
  root := ⟨top,rooted.mem⟩
  parent := fun x => if h : x.val = top then ⟨top,rooted.mem⟩
    else ⟨parent x,rooted.closed x x.property h⟩
  rank := fun x => rank x.val
  lower := by
    intro x hx
    have ne : x.val ≠ top := fun h => hx (Subtype.ext h)
    rw [dif_neg ne]
    exact rooted.lower x x.property ne

theorem Rooted.parent_val {x : S} (hx : x.val ≠ top) :
    (rooted.tree.parent x).val = parent x.val := by
  simp [Rooted.tree,hx]

theorem Rooted.leaf_iff (x : S) :
    Leaf rooted.tree x ↔ Terminal S top parent x.val := by
  constructor
  · intro leaf
    rintro ⟨y,hy,ne,he⟩
    have p := rooted.parent_val (x := ⟨y,hy⟩) ne
    exact leaf ⟨⟨y,hy⟩,fun e => ne (congrArg Subtype.val e),Subtype.ext (p.trans he)⟩
  · intro terminal
    rintro ⟨y,ne,he⟩
    have neq : y.val ≠ top := fun e => ne (Subtype.ext e)
    exact terminal ⟨y,y.property,neq,(rooted.parent_val neq).symm.trans
      (congrArg Subtype.val he)⟩

theorem Rooted.leaf_card :
    (univ.filter (Leaf rooted.tree)).card = (S.filter (Terminal S top parent)).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(rooted.leaf_iff x).mp (mem_filter.mp hx).2⟩
  · intros
    exact Subtype.ext (by assumption)
  · intro y hy
    obtain ⟨mem,term⟩ := mem_filter.mp hy
    exact ⟨⟨y,mem⟩,mem_filter.mpr ⟨mem_univ _,(rooted.leaf_iff _).mpr term⟩,rfl⟩

variable [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (U : Finset V)

omit [DecidableEq V] in
theorem second_site (w : ℕ → U)
    (wu : ∀ i j, i < Fintype.card U → j < Fintype.card U → w i = w j → i = j)
    (feedback : Feedback (fun i j => R (w i).val (w j).val) (Fintype.card U)) :
    U.card - 2 ≤ 2*(U.filter (R (w 1).val)).card := by
  by_cases hs : U.card ≤ 2
  · omega
  rw [Fintype.card_coe] at feedback wu
  have ht := feedback 1 (U.card-1) (by omega) (by omega)
  let A := (Ioc 1 (U.card-1)).filter fun k => R (w 1).val (w k).val
  have le : A.card ≤ (U.filter (R (w 1).val)).card := by
    apply card_le_card_of_injOn (fun k => (w k).val)
    · intro k hk
      exact mem_filter.mpr ⟨(w k).property,(mem_filter.mp hk).2⟩
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2
      exact wu k l (by omega) (by omega) (Subtype.ext he)
  let P := fun k : ℕ => R (w 1).val (w k).val
  have swap : @Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Ioc 1 (U.card-1)) = A := by
    exact congrArg (fun d => @Finset.filter ℕ P d (Ioc 1 (U.card-1))) (Subsingleton.elim _ _)
  change U.card-1-1 ≤ 2*(@Finset.filter ℕ P (fun _ => Classical.propDecidable _)
    (Ioc 1 (U.card-1))).card at ht
  rw [swap] at ht
  omega

include rooted in
theorem plant (p : W) (hp : p ∈ S)
    (total : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R x y ∨ R y x) (hne : U.Nonempty)
    (size : S.card + (S.filter (Terminal S top parent)).card ≤ U.card+1) :
    ∃ f : W → V, S.image f ⊆ U ∧ Set.InjOn f ↑S ∧
      (∀ x ∈ S, x ≠ top → R (f (parent x)) (f x)) ∧
      (p ≠ top → parent p = top → U.card-2 ≤ 2*(U.filter (R (f p))).card) := by
  let A := fun x y : U => R x.val y.val
  have tot : ∀ x y : U, x ≠ y → A x y ∨ A y x :=
    fun x y ne => total x x.property y y.property (fun h => ne (Subtype.ext h))
  have nonempty : 0 < Fintype.card U := by
    rw [Fintype.card_coe]
    exact card_pos.mpr hne
  have budget : Fintype.card S + (univ.filter (Leaf rooted.tree)).card ≤ Fintype.card U+1 := by
    rw [Fintype.card_coe,Fintype.card_coe,rooted.leaf_card]
    exact size
  obtain ⟨g,w,inj,edge,wu,feedback,_,pref⟩ :=
    dross_havet_preferred rooted.tree A ⟨p,hp⟩ tot nonempty budget
  let f := fun x : W => if hx : x ∈ S then (g ⟨x,hx⟩).val else (w 0).val
  have eq : ∀ x : S, f x.val = (g x).val := by
    intro x
    simp [f,x.property]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [eq ⟨x,hx⟩]
    exact (g _).property
  · intro x hx y hy he
    have eqg : g ⟨x,hx⟩ = g ⟨y,hy⟩ :=
      Subtype.ext ((eq ⟨x,hx⟩).symm.trans (he.trans (eq ⟨y,hy⟩)))
    exact congrArg Subtype.val (inj eqg)
  · intro x hx ne
    let y : S := ⟨x,hx⟩
    have val : (rooted.tree.parent y).val = parent x := rooted.parent_val ne
    have adj := edge y (fun h => ne (congrArg Subtype.val h))
    rw [←val,eq]
    change R (g (rooted.tree.parent y)).val (f y.val)
    rw [eq]
    exact adj
  · intro np pp
    have ep := pref (fun h => np (congrArg Subtype.val h)) (Subtype.ext
      ((rooted.parent_val (x := ⟨p,hp⟩) np).trans pp))
    have ef : f p = (w 1).val := (eq ⟨p,hp⟩).trans (congrArg Subtype.val ep)
    rw [ef]
    exact second_site R U w wu feedback

end Arborescence
end

section
open Finset
namespace SumnerCut
variable {W V : Type*}

structure CopyOn (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f ↑S
  arcs : ∀ ⦃x y⦄, x ∈ S → y ∈ S → D x y → R (f x) (f y)

variable {D : W → W → Prop} {R : V → V → Prop} {S P : Finset W} {f : W → V}

theorem CopyOn.restrict (a : CopyOn D R S f) (sub : P ⊆ S) : CopyOn D R P f :=
  ⟨a.inj.mono sub,fun _ _ i j => a.arcs (sub i) (sub j)⟩

theorem CopyOn.size [DecidableEq V] (a : CopyOn D R S f) :
    (S.image f).card = S.card := card_image_iff.mpr a.inj

theorem CopyOn.reverse (a : CopyOn D R S f) : CopyOn (flip D) (flip R) S f :=
  ⟨a.inj,fun _ _ i j => a.arcs j i⟩

end SumnerCut
end

section
open Finset
namespace SumnerCut
variable {W V : Type*}

structure Tournament (R : V → V → Prop) (U : Finset V) : Prop where
  irrefl : ∀ ⦃x⦄, x ∈ U → ¬R x x
  arc : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → x ≠ y → (R x y ↔ ¬R y x)

instance decReverse (R : V → V → Prop) [DecidableRel R] : DecidableRel (flip R) :=
  fun i j => inferInstanceAs (Decidable (R j i))

def wins (R : V → V → Prop) [DecidableRel R] (U : Finset V) (x : V) :=
  U.filter (R x)

variable {R : V → V → Prop} {U A : Finset V}

theorem Tournament.reverse (tour : Tournament R U) : Tournament (flip R) U :=
  ⟨tour.irrefl,fun _ h _ k e => tour.arc k h (Ne.symm e)⟩

theorem Tournament.restrict (tour : Tournament R U) (sub : A ⊆ U) : Tournament R A :=
  ⟨fun _ x => tour.irrefl (sub x), fun _ x _ y => tour.arc (sub x) (sub y)⟩

theorem Tournament.degrees [DecidableRel R] (tour : Tournament R U) {x : V} (hx : x ∈ U) :
    (wins R U x).card + (wins (flip R) U x).card + 1 = U.card := by
  classical
  have sep : Disjoint (wins R U x) (wins (flip R) U x) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have ne : x ≠ y := by rintro rfl; exact tour.irrefl hx b
    exact (tour.arc hx a ne).mp b (mem_filter.mp h).2
  have whole : wins R U x ∪ wins (flip R) U x = U.erase x := by
    ext y
    simp only [mem_union,wins,mem_filter,flip,mem_erase]
    by_cases eq : x = y
    · subst y; simp [tour.irrefl hx]
    · by_cases hy : y ∈ U
      · simp [hy, tour.arc hx hy eq, Ne.symm eq, or_comm]; exact em _
      · simp [hy]
  rw [←card_union_of_disjoint sep,whole,card_erase_add_one hx]

end SumnerCut
end

section
open Finset SimpleGraph
namespace SumnerCut

variable {W : Type} {T : SimpleGraph W} {B : W → W → Finset W}

structure Cut (T : SimpleGraph W) (o x : W) (S : Finset W) : Prop where
  outside : o ∉ S
  inside : x ∈ S
  cross : ∀ ⦃u v⦄, u ∈ S → v ∉ S → T.Adj u v → u = x ∧ v = o

def Branches (T : SimpleGraph W) (B : W → W → Finset W) : Prop :=
  ∀ ⦃o x⦄, T.Adj o x → Cut T o x (B o x)

theorem exists_branches [Fintype W] (tree : T.IsTree) : ∃ B, Branches T B := by
  classical
  refine ⟨fun o x => univ.filter fun v =>
    (T.deleteEdges {s(o,x)}).Reachable x v, ?_⟩
  intro o x adj
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj
  refine ⟨?_,mem_filter.mpr ⟨mem_univ _,Reachable.rfl⟩,?_⟩
  · intro h
    exact isBridge_iff.mp bridge (mem_filter.mp h).2.symm
  · intro u v hu hv ha
    have a := (mem_filter.mp hu).2
    have e : s(u,v) = s(o,x) := by
      by_contra h
      have ab : (T.deleteEdges {s(o,x)}).Adj u v :=
        deleteEdges_adj.mpr ⟨ha, by simpa using h⟩
      exact hv (mem_filter.mpr ⟨mem_univ _,a.trans ab.reachable⟩)
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | h
    · exact (isBridge_iff.mp bridge a.symm).elim
    · exact h

theorem propagate (tree : T.IsTree) {P : W → Prop} {a : W} (base : P a)
    (step : ∀ u v, P u → T.Adj u v → P v) (b : W) : P b := by
  have along : ∀ u v, T.Walk u v → P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun h' => ih (step _ _ h' h)
  obtain ⟨w⟩ := tree.connected.preconnected a b
  exact along _ _ w base

theorem cut_unique (tree : T.IsTree) {o x : W} {S R : Finset W}
    (c : Cut T o x S) (d : Cut T o x R) : S = R := by
  have base : o ∈ S ↔ o ∈ R := iff_of_false c.outside d.outside
  have h := propagate tree (P:=fun u => u ∈ S ↔ u ∈ R) base
  ext b
  apply h _ b
  intro u v hu a
  constructor
  · intro hv
    by_contra e
    by_cases h : u ∈ S
    · exact c.outside ((d.cross (hu.mp h) e a).2 ▸ hv)
    · exact e ((c.cross hv h a.symm).1.symm ▸ d.inside)
  · intro hv
    by_contra e
    by_cases h : u ∈ R
    · exact d.outside ((c.cross (hu.mpr h) e a).2 ▸ hv)
    · exact e ((d.cross hv h a.symm).1.symm ▸ c.inside)

theorem opposite [Fintype W] [DecidableEq W] (tree : T.IsTree)
    (cut : Branches T B) {o x : W} (e : T.Adj o x) : B x o = univ \ B o x := by
  have c := cut e
  refine cut_unique tree (cut e.symm) ⟨?_,mem_sdiff.mpr ⟨mem_univ _,c.outside⟩,?_⟩
  · intro h
    exact (mem_sdiff.mp h).2 c.inside
  · intro u v hu hv a
    have h : v ∈ B o x := by
      by_contra h
      exact hv (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact (c.cross h (mem_sdiff.mp hu).2 a.symm).symm

theorem opposite_card [Fintype W] (tree : T.IsTree)
    (cut : Branches T B) {o x : W} (e : T.Adj o x) :
    (B o x).card + (B x o).card = Fintype.card W := by
  classical
  rw [opposite tree cut e, card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_le_univ (B o x)
  omega

theorem separate (tree : T.IsTree) (cut : Branches T B)
    {o x y : W} (a : T.Adj o x) (b : T.Adj o y) (ne : x ≠ y) :
    Disjoint (B o x) (B o y) := by
  have c := cut a
  have d := cut b
  have base : ¬(o ∈ B o x ∧ o ∈ B o y) := fun h => c.outside h.1
  rw [Finset.disjoint_left]
  intro z hx hy
  suffices h : ¬ (z ∈ B o x ∧ z ∈ B o y) from h ⟨hx,hy⟩
  apply propagate tree (P:=fun u => ¬(u ∈ B o x ∧ u ∈ B o y)) base _ z
  intro u v hu e hv
  by_cases ux : u ∈ B o x
  · have uy : u ∉ B o y := fun h => hu ⟨ux,h⟩
    exact c.outside ((d.cross hv.2 uy e.symm).2 ▸ ux)
  · obtain ⟨vx,uo⟩ := c.cross hv.1 ux e.symm
    have uy : u ∉ B o y := uo.symm ▸ d.outside
    exact ne (vx.symm.trans (d.cross hv.2 uy e.symm).1)

theorem cover (tree : T.IsTree) (cut : Branches T B) (o z : W) :
    z = o ∨ ∃ x, T.Adj o x ∧ z ∈ B o x := by
  apply propagate tree (P:=fun z => z = o ∨ ∃ x, T.Adj o x ∧ z ∈ B o x)
    (a:=o) (.inl rfl) _ z
  rintro u v (rfl|⟨x,a,h⟩) e
  · exact Or.inr ⟨v,e,(cut e).inside⟩
  · by_cases hv : v ∈ B o x
    · exact Or.inr ⟨x,a,hv⟩
    · exact Or.inl ((cut a).cross h hv e).2

theorem child_smaller [Fintype W] (tree : T.IsTree) (cut : Branches T B)
    {o x y : W} (a : T.Adj o x) (b : T.Adj x y) (ne : y ≠ o) :
    B x y ⊂ B o x := by
  classical
  have h := Finset.disjoint_left.mp (separate tree cut b a.symm ne)
  refine ⟨?_, fun hs => (cut b).outside (hs (cut a).inside)⟩
  intro u hu
  by_contra hn
  exact h hu (by rw [opposite tree cut a]; exact mem_sdiff.mpr ⟨mem_univ _,hn⟩)

def Centroid [Fintype W] (T : SimpleGraph W) (B : W → W → Finset W) (o : W) :=
  ∀ ⦃x⦄, T.Adj o x → 2*(B o x).card ≤ Fintype.card W

theorem centroid [Fintype W] (tree : T.IsTree) (cut : Branches T B) :
    ∃ o, Centroid T B o := by
  classical
  obtain ⟨w⟩ := tree.connected.nonempty
  by_cases h : Centroid T B w
  · exact ⟨w,h⟩
  unfold Centroid at h
  push Not at h
  obtain ⟨v,a,large⟩ := h
  let S := (univ : Finset (W × W)).filter fun p =>
    T.Adj p.1 p.2 ∧ Fintype.card W < 2*(B p.1 p.2).card
  have hs : (w,v) ∈ S := mem_filter.mpr ⟨mem_univ _,a,large⟩
  obtain ⟨⟨o,x⟩,mem,mini⟩ := exists_min_image S (fun p => (B p.1 p.2).card) ⟨_,hs⟩
  have a' : T.Adj o x := (mem_filter.mp mem).2.1
  have big : Fintype.card W < 2*(B o x).card := (mem_filter.mp mem).2.2
  refine ⟨x,?_⟩
  intro y b
  by_cases ne : y = o
  · subst y
    have := opposite_card tree cut a'
    omega
  · by_contra! gt
    have val : (B o x).card ≤ (B x y).card :=
      mini (x,y) (mem_filter.mpr ⟨mem_univ _,b,gt⟩)
    exact (not_lt_of_ge val) (card_lt_card (child_smaller tree cut a' b ne))

end SumnerCut
end
section
open Finset SimpleGraph
open scoped Classical

namespace SumnerCut

variable {W V : Type}
variable {D : W → W → Prop} {R : V → V → Prop}
variable {S : Finset W} {top : W} {U : Finset V}
variable {T : SimpleGraph W} {B : W → W → Finset W}

noncomputable def outLeaves (D : W → W → Prop) (S : Finset W) :=
  S.filter fun x => ¬ ∃ y ∈ S, D x y

structure Outward (D : W → W → Prop) (S : Finset W) (top : W) : Prop where
  root : top ∈ S
  incoming : ∀ y ∈ S, y ≠ top → ∃ x ∈ S, D x y

variable [Fintype W] (tree : T.IsTree)
  (orient : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x)
  (out : Outward D S top)

include tree orient out

theorem Outward.root_side (cut : Branches T B)
    {x y : W} (hx : x ∈ S) (d : D x y) : top ∈ B y x := by
  have go : ∀ n : ℕ, ∀ x y, x ∈ S → D x y → (B y x).card ≤ n → top ∈ B y x := by
    intro n
    induction n with
    | zero =>
      intro x y _ xy h
      have pos := card_pos.mpr (show (B y x).Nonempty from
        ⟨x,(cut (orient xy).1.symm).inside⟩)
      omega
    | succ n ih =>
      intro x y xs xy h
      by_cases e : x = top
      · rw [←e]
        exact (cut (orient xy).1.symm).inside
      obtain ⟨z,zs,zx⟩ := out.incoming x xs e
      have ne : z ≠ y := by rintro rfl; exact (orient xy).2 zx
      have sub := child_smaller tree cut (orient xy).1.symm (orient zx).1.symm ne
      have lt := card_lt_card sub
      exact sub.1 (ih z x zs zx (by omega))
  exact go _ x y hx d le_rfl

theorem Outward.parent :
    ∃ (parent : W → W) (rank : W → ℕ),
      Arborescence.Rooted S top parent rank ∧
      ∀ x ∈ S, ∀ y ∈ S, D x y ↔ y ≠ top ∧ parent y = x := by
  obtain ⟨B,cut⟩ := exists_branches tree
  have choose : ∀ y : W, ∃ x : W, y ∈ S → y ≠ top → x ∈ S ∧ D x y := by
    intro y
    by_cases h : y ∈ S ∧ y ≠ top
    · obtain ⟨x,xs,d⟩ := out.incoming y h.1 h.2
      exact ⟨x,fun _ _ => ⟨xs,d⟩⟩
    · exact ⟨top,fun ys ne => (h ⟨ys,ne⟩).elim⟩
  let parent := fun y => Classical.choose (choose y)
  have par : ∀ y ∈ S, y ≠ top → parent y ∈ S ∧ D (parent y) y :=
    fun y => Classical.choose_spec (choose y)
  let rank := fun y => if y = top then 0 else (B y (parent y)).card
  refine ⟨parent,rank,⟨out.root,fun y ys ne => (par y ys ne).1,?_⟩,?_⟩
  · intro y ys ne
    obtain ⟨ps,py⟩ := par y ys ne
    by_cases e : parent y = top
    · have pos := card_pos.mpr (show (B y (parent y)).Nonempty from
        ⟨_,(cut (orient py).1.symm).inside⟩)
      simp only [rank,if_neg ne,if_pos e]
      exact pos
    obtain ⟨_,qp⟩ := par _ ps e
    have qne : parent (parent y) ≠ y := by
      intro he
      rw [he] at qp
      exact (orient py).2 qp
    have sub := child_smaller tree cut (orient py).1.symm (orient qp).1.symm qne
    simp only [rank,if_neg ne,if_neg e]
    exact card_lt_card sub
  · intro x xs y ys
    constructor
    · intro d
      have root := Outward.root_side tree orient out cut xs d
      have ne : y ≠ top := fun e => (cut (orient d).1.symm).outside (e.symm ▸ root)
      obtain ⟨ps,py⟩ := par y ys ne
      have root' := Outward.root_side tree orient out cut ps py
      refine ⟨ne,?_⟩
      by_contra h
      exact disjoint_left.mp (separate tree cut (orient py).1.symm (orient d).1.symm h)
        root' root
    · rintro ⟨ne,rfl⟩
      exact (par y ys ne).2

omit tree orient out [Fintype W] in
theorem outLeaves_subset : outLeaves D S ⊆ S := filter_subset _ _
end SumnerCut
end

/- The median order construction below is independent of TournamentInput.
For two nontrivial oppositely directed arborescences meeting at their
root, a tournament of order 2k-3 suffices. See pivotFit and double.
The preceding excerpts are from the Sumner proof credited above. -/
namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon

open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}
open SumnerCut Arborescence

/- We adapt the order-improvement argument from Full28.Arborescence.median
   to a specified maximizing ranking. Reversing ranks and arcs preserves optimality. -/
section Median
variable {W : Type} [Fintype W] {R : W → W → Prop} {a b : ℕ}

theorem optimalOrder (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (f : W → Fin (Fintype.card W)) (inj : Function.Injective f)
    (hmax : ∀ g : W → Fin (Fintype.card W), Function.Injective g →
      (forward R g).card ≤ (forward R f).card)
    (w : ℕ → W) (pos : ∀ i, i < Fintype.card W → (f (w i)).val = i) :
    Feedback (fun i j => R (w i) (w j)) (Fintype.card W) := by
  have atPos : ∀ x, w (f x).val = x :=
    fun x => inj (Fin.val_inj.mp (pos _ (f x).isLt))
  have wu : ∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j := by
    intro i j hi hj he
    have h1 := pos i hi
    rw [he,pos _ hj] at h1
    exact h1.symm
  intro i j hij hj
  have hi := hij.trans hj
  have valid : ∀ k, k < Fintype.card W → move i j k < Fintype.card W := by
    intro k hk
    unfold move
    split_ifs <;> omega
  let g := fun x => (⟨move i j (f x).val,valid _ (f x).isLt⟩ : Fin (Fintype.card W))
  have ginj : Function.Injective g := by
    intro x y he
    exact inj (Fin.val_inj.mp (move_injective hij (congrArg Fin.val he)))
  have maxle := hmax g ginj
  let A := (Ioc i j).filter fun k => R (w i) (w k)
  let B := (Ioc i j).filter fun k => ¬ R (w i) (w k)
  have hA : (forward R f \ forward R g).card ≤ A.card := by
    apply card_le_card_of_surjOn (fun k => (w i,w k))
    rintro ⟨x,y⟩ he
    obtain ⟨hfwd,hrev⟩ := mem_sdiff.mp he
    obtain ⟨hr,hxy⟩ := (mem_filter.mp hfwd).2
    have hg : ¬g x < g y := fun h => hrev (mem_filter.mpr ⟨mem_univ _,hr,h⟩)
    obtain ⟨hx,hlo,hhi⟩ := lost (k := (f x).val) (l := (f y).val) hij hxy hg
    have xx : w i = x := by rw [←hx,atPos]
    refine ⟨(f y).val,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,?_⟩,?_⟩
    · rw [xx,atPos]
      exact hr
    · simp only [xx,atPos]
  have hB : B.card ≤ (forward R g \ forward R f).card := by
    apply card_le_card_of_injOn (fun k => (w k,w i))
    · intro k hk
      obtain ⟨h0,hn⟩ := mem_filter.mp hk
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h0
      have hh := hu.trans_lt hj
      have hr := (total (w i) (w k) (fun he => hl.ne (wu i k hi hh he))).resolve_left hn
      apply mem_sdiff.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_univ _,hr,?_⟩
        change move i j (f (w k)).val < move i j (f (w i)).val
        rw [pos _ hh,pos _ hi]
        exact gained hl hu
      · intro bad
        have rev : (f (w k)).val < (f (w i)).val := (mem_filter.mp bad).2.2
        rw [pos _ hh,pos _ hi] at rev
        omega
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2.trans_lt hj
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2.trans_lt hj
      exact wu k l klt llt (congrArg Prod.fst he)
  have hm := card_sdiff_add_card (forward R f) (forward R g)
  have hn := card_sdiff_add_card (forward R g) (forward R f)
  rw [union_comm] at hn
  have eq : A.card+B.card = j-i := by
    rw [← Nat.card_Ioc]
    exact card_filter_add_card_filter_not _
  change j-i ≤ 2*A.card
  omega

theorem reverseScore (f : W → Fin (Fintype.card W)) :
    (forward (flip R) (fun x => (f x).rev)).card = (forward R f).card := by
  apply card_bij (fun (x : W × W) _ => x.swap)
  · rintro ⟨x,y⟩
    simp [forward,flip]
  · exact fun _ _ _ _ e => Prod.swap_injective e
  rintro ⟨x,y⟩ m
  exact ⟨(y,x),by simpa [forward,flip] using m,rfl⟩

theorem bothOrders (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W) :
    ∃ w : ℕ → W, (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j)
      ∧ Feedback (fun i j => R (w i) (w j)) (Fintype.card W)
      ∧ Feedback (fun i j => R (w (Fintype.card W-1-j)) (w (Fintype.card W-1-i)))
        (Fintype.card W) := by
  let S := (univ : Finset (W → Fin (Fintype.card W))).filter Function.Injective
  have ne : S.Nonempty := ⟨Fintype.equivFin W,
    mem_filter.mpr ⟨mem_univ _,(Fintype.equivFin W).injective⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_max_image S (fun g => (forward R g).card) ne
  have inj := (mem_filter.mp hf).2
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩
  let e := Equiv.ofBijective f bij
  let w := fun k : ℕ => e.symm (if h : k < Fintype.card W then ⟨k,h⟩ else ⟨0,nonempty⟩)
  have pos : ∀ i, i < Fintype.card W → (f (w i)).val = i := by
    intro i hi
    change (e (e.symm _)).val = i
    rw [Equiv.apply_symm_apply]
    simp [hi]
  have best : ∀ g, Function.Injective g → (forward R g).card ≤ (forward R f).card :=
    fun g h => hm g (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨w,?_,optimalOrder total f inj best w pos,?_⟩
  · intro i j hi hj a
    rw [← pos i hi,a,pos _ hj]
  apply optimalOrder (R := flip R) (fun x y ne => (total x y ne).symm)
    (fun x => (f x).rev) (Fin.rev_injective.comp inj) _
    (fun i => w (Fintype.card W-1-i))
  · intro i hi
    rw [Fin.val_rev,pos _ (by omega)]
    omega
  intro g gi
  have l := best (fun x => (g x).rev) (Fin.rev_injective.comp gi)
  rw [reverseScore]
  simpa [flip] using (reverseScore (R := flip R) g).symm.le.trans l

theorem slide {P : ℕ → ℕ → Prop} {n : ℕ} (fb : Feedback P n) (sz : a+b ≤ n) :
    Feedback (fun i j => P (a+i) (a+j)) b := by
  intro i j ij bj
  have u := fb (a+i) (a+j) (by omega) (by omega)
  rw [Nat.add_sub_add_left] at u
  refine le_trans u (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_surjOn (fun k => a+k)
  intro x m
  obtain ⟨q,r⟩ := mem_filter.mp m
  have := mem_Ioc.mp q
  have eq : a+(x-a)=x := by omega
  exact ⟨x-a,mem_filter.mpr ⟨mem_Ioc.mpr (by constructor <;> omega),by change P (a+i) (a+(x-a)); rw [eq];exact r⟩,eq⟩
end Median

variable {r : Fin k}

theorem indexedBranch {L : Fin k → Fin k → Prop} {M : ℕ} {P : ℕ → ℕ → Prop}
    (ht : IsOrientedTree T)
    (dir : ∀ ⦃x y⦄, L x y → (fromRel T.Adj).Adj x y ∧ ¬L y x)
    (out : Outward L S r)
    (feed : Feedback P M) (pos : 1 ≤ M) (sz : S.card + (outLeaves L S).card ≤ M+1) :
    ∃ f : Fin k → ℕ, Set.InjOn f S ∧ f r = 0 ∧ (∀ x ∈ S, f x < M) ∧
      ∀ x ∈ S, ∀ y ∈ S, L x y → P (f x) (f y) := by
  obtain ⟨parent,rank,t,edge⟩ := Outward.parent ht.2 dir out
  have leaves : outLeaves L S = S.filter (Arborescence.Terminal S r parent) := by
    ext x
    simp only [outLeaves,mem_filter,Arborescence.Terminal]
    by_cases hx : x ∈ S
    · simp only [hx,true_and]
      exact not_congr (exists_congr fun y => and_congr_right fun hy => edge x hx y hy)
    simp [hx]
  rw [leaves,← t.leaf_card,← Fintype.card_coe] at sz
  obtain ⟨f,i,z,v,p,_⟩ := ordered t.tree P t.tree.root feed pos sz
  let g (x : Fin k) := if m : x ∈ S then f ⟨x,m⟩ else 0
  have atx (x) (m : x ∈ S) : g x = f ⟨x,m⟩ := dif_pos m
  refine ⟨g,?_,(atx _ out.root).trans z,fun x a => by rw [atx x a];apply v,?_⟩
  · intro x a y b e
    rw [atx x a,atx y b] at e
    exact congrArg Subtype.val (i e)
  intro x a y b e
  obtain ⟨ne,eq⟩ := (edge x a y b).mp e
  have q := (p ⟨y,b⟩ (fun h => ne (congrArg Subtype.val h))).2
  have w : t.tree.parent ⟨y,b⟩ = ⟨x,a⟩ :=
    Subtype.ext ((t.parent_val (x := ⟨y,b⟩) ne).trans eq)
  rw [w] at q
  rw [atx x a,atx y b];exact q


structure Pivot (T : Digraph (Fin k)) (r : Fin k) (A B : Finset (Fin k)) : Prop where
  left : Outward (flip T.Adj) A r
  right : Outward T.Adj B r
  meet : A ∩ B = {r}
  all : A ∪ B = univ

theorem armsCover (ht : IsOrientedTree T) (p : Pivot T r A B) (e : T.Adj i j) :
    (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) := by
  let L := arrows T (A.erase r) A
  let R := arrows T B (B.erase r)
  have l : (A.erase r).card ≤ L.card := by
    unfold L;rw [arrowRows]
    have z (x) (m : x ∈ A.erase r) : 1 ≤ (A.filter (T.Adj x)).card := by
      obtain ⟨n,a⟩ := mem_erase.mp m
      obtain ⟨y,b,c⟩ := p.left.incoming x a n
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨b,c⟩⟩
    simpa using sum_le_sum z
  have u : (B.erase r).card ≤ R.card := by
    unfold R;rw [arrowCols]
    have z (x) (m : x ∈ B.erase r) : 1 ≤ (B.filter fun y => T.Adj y x).card := by
      obtain ⟨n,a⟩ := mem_erase.mp m
      obtain ⟨y,b,c⟩ := p.right.incoming x a n
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨b,c⟩⟩
    simpa using sum_le_sum z
  have d : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    obtain ⟨n,m⟩ := mem_erase.mp ((memArrow ..).mp a).1
    have h := mem_inter.mpr ⟨m,((memArrow ..).mp b).1⟩
    rw [p.meet,mem_singleton] at h
    exact n h
  have full : L ∪ R = arrows T univ univ := by
    apply eq_of_subset_of_card_le
    · rintro ⟨x,y⟩ m;apply (memArrow ..).mpr
      exact ⟨mem_univ _,mem_univ _,(mem_union.mp m).elim
        (fun h => ((memArrow ..).mp h).2.2) (fun h => ((memArrow ..).mp h).2.2)⟩
    rw [card_union_of_disjoint d]
    rw [card_erase_of_mem p.left.root] at l
    rw [card_erase_of_mem p.right.root] at u
    have n := card_union_add_card_inter A B
    rw [p.all,p.meet,card_singleton,card_univ,Fintype.card_fin] at n
    have := allArrows ht (Fin.pos r)
    omega
  have a : (i,j) ∈ L ∪ R := by rw [full];exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,e⟩
  rcases mem_union.mp a with a|a
  · obtain ⟨v,b,_⟩ := (memArrow ..).mp a;exact .inl ⟨mem_of_mem_erase v,b⟩
  obtain ⟨v,b,_⟩ := (memArrow ..).mp a;exact .inr ⟨v,mem_of_mem_erase b⟩

theorem double {a b : ℕ} (ht : IsOrientedTree T) (tr : Tour D.Adj U)
    (p : Pivot T r A B) (ha : 1 ≤ a) (hb : 1 ≤ b) (roomLS : a+b ≤ U.card+1)
    (ls : A.card+(outLeaves (flip T.Adj) A).card ≤ a+1)
    (rs : B.card+(outLeaves T.Adj B).card ≤ b+1) : ContainsSubdigraph D T := by
  let R := fun x y : ↥U => D.Adj x y
  have tot : ∀ x y, x ≠ y → R x y ∨ R y x := fun x y n =>
    tr.2 _ x.property _ y.property (fun e => n (Subtype.ext e))
  obtain ⟨w,wi,fw,bw⟩ := bothOrders tot (by rw [Fintype.card_coe];omega)
  rw [Fintype.card_coe] at wi fw bw
  have lf : Feedback (fun i j => R (w (a-1-j)) (w (a-1-i))) a := by
    have h := slide bw (a := U.card-a) (b := a) (by omega)
    have c (x : ℕ) : U.card-1-(U.card-a+x) = a-1-x := by omega
    simpa only [c] using h
  obtain ⟨l,li,lr,lv,le⟩ := indexedBranch ht (L := flip T.Adj)
    (fun _ _ e => ⟨(shadow ht e).symm,ht.1 _ _ e⟩) p.left lf ha ls
  obtain ⟨t,ti,rt,tv,te⟩ := indexedBranch ht (L := T.Adj)
    (fun _ _ e => ⟨shadow ht e,ht.1 _ _ e⟩) p.right (slide fw (a := a-1) (b := b) (by omega)) hb rs
  let g x := if x ∈ A then a-1-l x else a-1+t x
  have left (x) (m : x ∈ A) : g x = a-1-l x := if_pos m
  have right (x) (m : x ∈ B) : g x = a-1+t x := by
    by_cases n : x ∈ A
    · have h := mem_inter.mpr ⟨n,m⟩
      rw [p.meet,mem_singleton] at h
      subst x;rw [left _ n,lr,rt];omega
    exact if_neg n
  have cover (x) : x ∈ A ∨ x ∈ B := mem_union.mp (by rw [p.all];apply mem_univ)
  have inside (x) : g x < U.card := by
    rcases cover x with m|m
    · rw [left x m];omega
    rw [right x m];have := tv _ m;omega
  have eq {x y} (m : x ∈ A) (n : y ∈ B) (e : g x = g y) : x = y := by
    rw [left _ m,right _ n] at e
    have := lv x m
    exact (li m p.left.root (by omega)).trans (ti p.right.root n (by omega))
  refine ⟨fun i => (w (g i)).val,?_,?_⟩
  · intro x y e
    have v := wi _ _ (inside x) (inside y) (Subtype.ext e)
    rcases cover x with m|m <;> rcases cover y with n|n
    · rw [left _ m,left _ n] at v
      have u := lv _ m
      have := lv _ n
      exact li m n (by omega)
    · exact eq m n v
    · exact (eq n m v.symm).symm
    rw [right _ m,right _ n] at v;exact ti m n (by omega)
  intro x y e
  change R (w (g x)) (w (g y))
  rcases armsCover ht p e with ⟨m,n⟩|⟨m,n⟩
  · rw [left _ m,left _ n];exact le y n x m e
  rw [right _ m,right _ n];exact te x m y n e

section Bounds
open SumnerCut
variable {r : Fin k}

theorem terminalLimit {L : Fin k → Fin k → Prop} (p : Outward L S r)
    (sz : 2 ≤ S.card) : (outLeaves L S).card < S.card := by
  by_contra! m
  have n := eq_of_subset_of_card_le (outLeaves_subset (D := L) (S := S)) m
  obtain ⟨x,h,ne⟩ := exists_mem_ne sz r
  obtain ⟨y,a,b⟩ := p.incoming x h ne
  have f : y ∈ outLeaves L S := by rw [n];exact a
  simp only [outLeaves,mem_filter] at f
  exact f.2 ⟨x,h,b⟩

theorem pivotFit (ht : IsOrientedTree T) (tr : Tour D.Adj U)
    (p : Pivot T r A B) (a : 2 ≤ A.card) (b : 2 ≤ B.card) (sz : 2*k-3 ≤ U.card) :
    ContainsSubdigraph D T := by
  have n := card_union_add_card_inter A B
  rw [p.all,p.meet,card_singleton,card_univ,Fintype.card_fin] at n
  have := terminalLimit p.left a
  have := terminalLimit p.right b
  exact double (a := 2*A.card-2) (b := 2*B.card-2) ht tr p
    (by omega) (by omega) (by omega) (by omega) (by omega)

end Bounds
end BurrGA.Zeta
namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}
section Bounds
open SumnerCut
variable {r : Fin k}
theorem brothers (ht : IsOrientedTree T) (tr : Tour D.Adj U) (sz : 2*k-3 ≤ U.card)
    (arc : T.Adj r z) (e : z ∈ ends T) (small : (ends T).card + 2 ≤ k)
    (same : ∀ i ∈ ends T, ∀ j, T.Adj j i → j = r) : ContainsSubdigraph D T := by
  let A := univ \ ends T
  let B := insert r (ends T)
  have n := notEnd arc
  have p : Pivot T r A B := by
    refine ⟨⟨mem_sdiff.mpr ⟨mem_univ _,n⟩,?_⟩,⟨mem_insert_self _ _,?_⟩,?_,?_⟩
    · intro i m ne
      obtain ⟨j,g⟩ := memEnd (mem_sdiff.mp m).2
      exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun q => ne (same j q i g)⟩,g⟩
    · intro i m ne
      have ie := (mem_insert.mp m).resolve_left ne
      obtain ⟨j,v⟩ := someIn ht (by omega) ie
      have a := (mem_filter.mp v).2
      exact ⟨j,mem_insert.mpr (Or.inl (same i ie _ a)),a⟩
    · ext i;simp [A,B];grind
    ext i;simp [A,B]
  apply pivotFit ht tr p _ _ sz
  · simp [A,card_sdiff_of_subset];omega
  have := card_pos.mpr (show (ends T).Nonempty from ⟨z,e⟩)
  unfold B;rw [card_insert_of_notMem n];omega

theorem singleSink (ht : IsOrientedTree T) (tr : Tour D.Adj U) (sz : 2*k-3 ≤ U.card)
    (hk : 3 ≤ k) (leaf : Bundle T {z} p true) (s : (ends T).card ≤ 1) :
    ContainsSubdigraph D T := by
  have arc : T.Adj p z := leaf.sense _ rfl
  have e : z ∈ ends T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i a
    have eq := (leaf.leaf z rfl i).mp (shadow ht a)
    exact ht.1 p z arc (eq ▸ a)
  have pv : Pivot T z univ {z} := by
    refine ⟨⟨mem_univ _,?_⟩,⟨by simp,by simp⟩,by simp,by simp⟩
    intro i _ ne
    obtain ⟨j,d⟩ := memEnd (show i ∉ ends T from fun m => ne (card_le_one.mp s _ m _ e))
    exact ⟨_,mem_univ _,d⟩
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (univ \ ({p,z} : Finset (Fin k))).card by
    have := le_card_sdiff ({p,z} : Finset (Fin k)) univ
    have := card_insert_le p {z}
    simp only [card_singleton,card_univ,Fintype.card_fin] at *
    omega)
  have a : y ≠ p ∧ y ≠ z := by simpa using m
  obtain ⟨j,d⟩ := memEnd (show y ∉ ends T from fun m => a.2 (card_le_one.mp s _ m _ e))
  have jne : j ≠ z := by
    rintro rfl
    exact a.1 ((leaf.leaf j rfl _).mp (shadow ht d).symm)
  have sub : outLeaves (flip T.Adj) univ ⊆ univ \ ({j,z} : Finset (Fin k)) := by
    intro i t
    simp only [outLeaves,mem_filter] at t
    have v := t.2
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact v ⟨_,mem_univ _,d⟩
    exact v ⟨_,mem_univ _,arc⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
  simp [jne] at h
  have := card_le_card (outLeaves_subset (D := T.Adj) (S := {z}))
  rw [card_singleton] at this
  exact double (a := 2*k-3) (b := 1) ht tr pv (by omega) (by omega) (by omega)
    (by rw [card_univ,Fintype.card_fin];omega) (by rw [card_singleton];omega)
end Bounds
variable [Fintype V]
structure Nine (D : Digraph V) (T : Digraph (Fin k)) (U : Finset V) (C : Fin 5 → V) : Prop where
  ht : IsOrientedTree T
  o : ∀ x y, D.Adj x y → ¬ D.Adj y x
  bad : ¬ContainsSubdigraph D T
  c : Ring D U C
  tr : Tour D.Adj U
  sz : U.card = 2*k-5
  leaf : ∃ z p, Bundle T {z} p true
  price : bill D C U + (zeroes D C U).card ≤ 9
  hk : 3 ≤ k

theorem facts [keyTour : Fact TournamentInput] (h : Nine D T U C) :
    5 ≤ bill D C U ∧ (zeroes D C U).card ≤ 4 ∧
    5 + (low D C U).card ≤ (ends T).card + bill D C U ∧
    (2 ≤ (zeroes D C U).card ∨ 5 ≤ (low D C U).card) ∧
    (3 ≤ (zeroes D C U).card ∨ 3 ≤ (low D C U).card) ∧
    6 ≤ k := by
  have hk := h.hk
  have sz := h.sz
  have price := h.price
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨f,a⟩ := getBase (by omega) h.ht h.o (U := U) (by omega)
    (fun i m j n ne => (fromRel_adj ..).mpr ⟨ne,h.tr.2 _ m _ n ne⟩) (major D C)
  obtain ⟨d,s,_⟩ := sinks h.ht h.o h.bad h.c a (by omega)
  have l := lowFloor h.ht h.o h.bad e hk h.c h.tr sz
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  by_contra! small
  have tc := topCount D C U
  have deal : 9 ≤ bill D C U + (zeroes D C U).card := by
    by_contra! n
    exact h.bad (eightExact h.ht h.o e hk h.c h.tr sz (by omega))
  have short : (zeroes D C U).card < 3 := by
    by_contra! b
    · have q : bill D C U ≤ 2 * (U.card - (zeroes D C U).card) := by
        have sub : zeroes D C U ⊆ U := filter_subset _ _
        have a := sum_sdiff sub (f := defects D C)
        have n : (∑ u ∈ zeroes D C U, defects D C u) = 0 :=
          sum_eq_zero (fun u m => by simp [defects,(mem_filter.mp m).2])
        have t := sum_le_card_nsmul (U \ zeroes D C U) (defects D C) 2 (by
          intro i _;unfold defects;omega)
        rw [n,add_zero] at a
        rw [a,card_sdiff_of_subset sub,smul_eq_mul] at t
        unfold bill;omega
      omega
  have topEq : top D C U = ∅ := card_eq_zero.mp (by omega)
  have high := chargeHigh D C U
  rw [topEq,sum_empty] at high
  have z' : (zeroes D C U).card = 0 := by omega
  have m := fiveUniform h.ht h.o h.bad e hk h.c h.tr sz z'
  have same := eq_of_subset_of_card_le
    (show U.filter (fun u => down D C u = 1) ⊆ U from filter_subset _ _) (by omega)
  have cost : bill D C U ≤ U.card := by
    have q := sum_le_card_nsmul U (defects D C) 1 (by
      intro u hu
      have := (mem_filter.mp (show u ∈ U.filter (fun t => down D C t = 1) by
        rw [same];exact hu)).2
      unfold defects;omega)
    simpa [bill] using q
  omega

theorem affordAll [keyTour : Fact TournamentInput] (h : Nine D T U C) (i : Fin 5) : 3 ≤ (afford D C U i).card := by
  obtain ⟨z,p,e⟩ := h.leaf
  let j := i+1
  let l := i+1+1+1
  have f := pairFloor h.ht h.o h.bad e h.hk h.c h.tr h.sz
  have n (x) : 1 ≤ (cov D C U x).card ∨ 3 ≤ (zeroes D C U).card := by
    have r := f x
    have := card_le_card (show first D C U x ⊆ cov D C U x from filter_subset _ _)
    omega
  have a : i ∉ ({j,j+1} : Finset (Fin 5)) ∧ i ∉ ({l,l+1} : Finset (Fin 5)) ∧
      Disjoint ({j,j+1} : Finset (Fin 5)) {l,l+1} := by
    unfold j l; revert i;decide
  have dis : Disjoint (cov D C U j) (cov D C U l) := by
    apply Finset.disjoint_left.mpr
    intro x m t
    obtain ⟨b,q⟩ := mem_filter.mp m
    obtain ⟨v,d⟩ := card_pos.mp (show 0 < (sites D C x).card from (mem_filter.mp b).2.1)
    exact Finset.disjoint_left.mp a.2.2 (q d) ((mem_filter.mp t).2 d)
  let A := cov D C U j ∪ cov D C U l
  have inc (x) (m : x ∈ A) : x ∈ low D C U ∧ i ∉ sites D C x := by
    rcases mem_union.mp m with q|q
    · exact ⟨(mem_filter.mp q).1,fun r => a.1 ((mem_filter.mp q).2 r)⟩
    exact ⟨(mem_filter.mp q).1,fun r => a.2.1 ((mem_filter.mp q).2 r)⟩
  have sep : Disjoint (zeroes D C U) A := Finset.disjoint_left.mpr (fun x b m =>
    (ne_of_gt (mem_filter.mp (inc x m).1).2.1) (mem_filter.mp b).2)
  have sub : zeroes D C U ∪ A ⊆ afford D C U i := by
    intro u m
    have q : u ∈ U ∧ down D C u ≤ 2 ∧ ¬ D.Adj u (C i) := by
      rcases mem_union.mp m with t|t
      · obtain ⟨b,r⟩ := mem_filter.mp t
        exact ⟨b,r.le.trans (by decide),fun y =>
          (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from ⟨i,(memSites ..).mpr y⟩))) r⟩
      obtain ⟨g,k'⟩ := inc u t
      exact ⟨(mem_filter.mp g).1,(mem_filter.mp g).2.2,fun y => k' ((memSites ..).mpr y)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨q.1,fun t =>
      (not_le_of_gt (mem_filter.mp t).2) q.2.1⟩,(h.c.join u q.1 i).resolve_left q.2.2⟩
  have cnt := card_le_card sub
  rw [card_union_of_disjoint sep,show A.card = _ from card_union_of_disjoint dis] at cnt
  have := n j
  have := n l
  have := (f j).1
  have := (f l).1
  omega


theorem starDegree (h : Nine D T U C) (hk : 6 ≤ k) : ∃ u, k-1 ≤ (room D u).card := by
  by_contra! n
  have limit (x) : (room D x).card ≤ k-2 := by have := n x;omega
  have capped (u) (_ : u ∈ U) : Beta.degree D.Adj U u + down D C u ≤ k-2 := by
    have b : Disjoint (U.filter (D.Adj u)) ((sites D C u).image C) := Finset.disjoint_left.mpr (by
      intro v q k
      obtain ⟨i,_,rfl⟩ := mem_image.mp k
      exact h.c.out _ (mem_filter.mp q).1)
    have r : U.filter (D.Adj u) ∪ (sites D C u).image C ⊆ room D u := by
      intro v q
      rw [memRoom]
      rcases mem_union.mp q with x|x
      · exact (mem_filter.mp x).2
      obtain ⟨i,t,rfl⟩ := mem_image.mp x
      exact (memSites ..).mp t
    have cnt := card_le_card r
    rw [card_union_of_disjoint b,card_image_of_injective _ h.c.inj,siteCard] at cnt
    exact cnt.trans (limit _)
  have cap (i : Fin 5) (_ : i ∈ univ) : (U.filter (fun u => ¬ D.Adj u (C i))).card ≤ k-2 := by
    apply le_trans _ (limit (C i))
    exact card_le_card (fun u m => (memRoom ..).mpr
      ((h.c.join _ (mem_filter.mp m).1 i).resolve_left (mem_filter.mp m).2))
  have a := sum_le_sum capped
  have b := sum_le_sum cap
  have q := tally h.tr
  have sz : U.card = 2*k-5 := h.sz
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at a
  rw [sum_const,smul_eq_mul,sz] at q
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  simp_rw [card_filter] at b
  rw [sum_comm] at b
  have e (u) (_ : u ∈ U) : down D C u + (∑ i : Fin 5, if ¬D.Adj u (C i) then 1 else 0) = 5 := by
    rw [← card_filter]
    simpa [down] using card_filter_add_card_filter_not (s := univ) (fun i => D.Adj u (C i))
  have := sum_congr (s₁ := U) (s₂ := U) rfl e
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at this
  have a1 : 2*k-5 = 2*(k-3)+1 := by omega
  have a2 : 2*k-5-1 = 2*(k-3) := by omega
  have a3 : k-2 = (k-3)+1 := by omega
  rw [a2,a1] at q
  rw [a1,a3] at a
  rw [a1] at this
  rw [a3] at b
  have h3 : 3 ≤ k-3 := by omega
  nlinarith only [a,b,q,this,h3]

theorem sixStar (h : Nine D T U C) (hk : 6 ≤ k) (s : (ends T).card = k-1) : False := by
  obtain ⟨x,p⟩ := card_eq_one.mp (show (univ \ ends T).card = 1 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s];omega)
  have f (i) (m : i ∉ ends T) : i = x := by
    have y : i ∈ univ \ ends T := mem_sdiff.mpr ⟨mem_univ _,m⟩
    simpa [p] using y
  obtain ⟨u,z⟩ := starDegree h hk
  have q : Core D T (↑(ends T)) {u} (fun _ => u) :=
    ⟨fun i a j b _ => (f i a).trans (f j b).symm,fun _ _ => mem_singleton_self _,
      fun i a j b e => ((shadow h.ht e).ne ((f i a).trans (f j b).symm)).elim⟩
  apply h.bad
  apply finish q (fun _ m _ _ e => notEnd e m) (X := room D u)
  apply paint u (by omega)
  intro j a v b
  have t := (memRoom ..).mp b
  exact endOption q a (fun m => by obtain rfl := mem_singleton.mp m;exact h.o _ _ t t)
    (fun _ _ _ => t)


/- Distinct parents allow one deficient list producer. -/
omit [Fintype V] in
theorem twoScores {t : ℕ} (tr : Tour D.Adj X) (sub : X ⊆ Y)
    (mass : X.card*(t-1)+1 < ∑ u ∈ X, (Y.filter (D.Adj u)).card)
    (bound : 2*(t-1)+1 ≤ X.card) (pos : 2 ≤ t) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      t ≤ ((Y \ {u,v}).filter (D.Adj u)).card ∧
      t-1 ≤ ((Y \ {u,v}).filter (D.Adj v)).card := by
  let score x := (Y.filter (D.Adj x)).card
  have drop {u v} (m : u ∈ X) (_n : v ∈ X) :
      score u ≤ ((Y \ {u,v}).filter (D.Adj u)).card + 1 := by
    have p : (Y.filter (D.Adj u)).erase v ⊆ (Y \ {u,v}).filter (D.Adj u) := by
      intro x a
      obtain ⟨ne,b⟩ := mem_erase.mp a
      obtain ⟨b,c⟩ := mem_filter.mp b
      have q : x ≠ u := by rintro rfl;exact tr.1 _ m _ m c c
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨b,by simp [ne,q]⟩,c⟩
    have := pred_card_le_card_erase (s := Y.filter (D.Adj u)) (a := v)
    have := card_le_card p
    unfold score;omega
  have two {u v} (m : u ∈ X) (n : v ∈ X) (g : t ≤ score u) (h : t ≤ score v)
      (e : D.Adj v u) : t ≤ ((Y \ {u,v}).filter (D.Adj u)).card ∧
        t-1 ≤ ((Y \ {u,v}).filter (D.Adj v)).card := by
    refine ⟨g.trans (card_le_card ?_),?_⟩
    · intro x a
      obtain ⟨b,c⟩ := mem_filter.mp a
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨b,?_⟩,c⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact tr.1 _ m _ m c c
      exact tr.1 _ n _ m e c
    rw [pair_comm]
    have := drop n m;omega
  obtain ⟨u,m,b⟩ := exists_max_image X score (card_pos.mp (by omega))
  have z : t ≤ score u := by
    by_contra! n
    have a := sum_le_card_nsmul X score (t-1) (fun x p => (b x p).trans (by omega))
    rw [smul_eq_mul] at a
    unfold score at a;omega
  by_cases high : t < score u
  · let R := X.erase u
    have r : R.card = X.card-1 := card_erase_of_mem m
    have cnt := tally (restrictTour tr (show R ⊆ X from erase_subset _ _))
    obtain ⟨v,n,j⟩ := exists_max_image R (Beta.degree D.Adj R) (card_pos.mp (by omega))
    have k := sum_le_card_nsmul R (fun x => Beta.degree D.Adj R x) _ j
    rw [sum_const,smul_eq_mul] at cnt
    rw [smul_eq_mul] at k
    have deg : t-1 ≤ Beta.degree D.Adj R v := by
      by_contra! l
      have := Nat.mul_lt_mul_of_pos_left
        (show Beta.degree D.Adj R v + Beta.degree D.Adj R v < R.card - 1 by omega)
        (show 0 < R.card by omega)
      rw [Nat.mul_add] at this;omega
    obtain ⟨ne,a⟩ := mem_erase.mp n
    have := drop m a
    refine ⟨u,m,v,a,ne.symm,by omega,deg.trans (card_le_card ?_)⟩
    intro x b
    obtain ⟨p,e⟩ := mem_filter.mp b
    obtain ⟨q,s⟩ := mem_erase.mp p
    have xv : x ≠ v := by rintro rfl;exact tr.1 _ a _ a e e
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub s,by simp [xv,q]⟩,e⟩
  obtain ⟨v,n,g⟩ : ∃ v ∈ X.erase u, t ≤ score v := by
    by_contra! l
    have d := sum_le_card_nsmul (X.erase u) (fun x => score x) (t-1)
      (fun x p => Nat.le_sub_one_of_lt (l _ p))
    rw [smul_eq_mul,card_erase_of_mem m] at d
    have a := sum_erase_add _ score m
    have r : X.card*(t-1) = (X.card-1)*(t-1) + (t-1) := by
      rw [← Nat.succ_mul,show (X.card-1).succ = X.card by omega]
    change _ < ∑ u ∈ X, score u at mass
    omega
  obtain ⟨ne,n⟩ := mem_erase.mp n
  rcases tr.2 _ m _ n ne.symm with e|e
  · exact ⟨_,n,_,m,ne,two n m g z e⟩
  exact ⟨_,m,_,n,ne.symm,two m n z g e⟩



theorem twoLeaves [keyTour : Fact TournamentInput] {L : Set (Fin k)} {a : ↥L → Fin k}
    (ht : IsOrientedTree T) (fam : Family T L a (fun _ => true)) (hk : 2 ≤ k-L.ncard)
    (two : ∃ i j, a i ≠ a j) (tr : Tour D.Adj U)
    (sub : X ⊆ U) (yo : Disjoint U Y)
    (send : ∀ u ∈ U \ X, ∀ y ∈ Y, D.Adj u y)
    (sz : 2*(k-L.ncard)-2 ≤ (U \ X).card + 2)
    (mass : X.card*(L.ncard-1)+1 < ∑ u ∈ X, ((X ∪ Y).filter (D.Adj u)).card)
    (bound : 2*(L.ncard-1)+1 ≤ X.card) (pos : 2 ≤ L.ncard) (wide : L.ncard ≤ Y.card) :
    ContainsSubdigraph D T := by
  obtain ⟨u,m,v,n,ne,x,y⟩ := twoScores (restrictTour tr sub) subset_union_left mass bound pos
  let S := insert u (insert v (U \ X))
  have big : 2*(k-L.ncard)-2 ≤ S.card := by
    have h : v ∉ U \ X := fun b => (mem_sdiff.mp b).2 n
    have g : u ∉ insert v (U \ X) := fun b =>
      (mem_insert.mp b).elim ne (fun a => (mem_sdiff.mp a).2 m)
    unfold S;rw [card_insert_of_notMem g,card_insert_of_notMem h];omega
  have su : S ⊆ U := insert_subset (sub m) (insert_subset (sub n) sdiff_subset)
  obtain ⟨f,q⟩ := forestCore ht hk big (restrictTour tr su)
  let R := (X ∪ Y) \ {u,v}
  have free (z) (b : z ∈ R) : z ∉ S := by
    obtain ⟨l,e⟩ := mem_sdiff.mp b
    intro g
    obtain t|t := mem_union.mp l
    · have p : z ∉ U \ X := fun h => (mem_sdiff.mp h).2 t
      simp [S,p] at g
      exact e (by simpa using g)
    exact Finset.disjoint_left.mp yo (su g) t
  have enough (i : ↥L) :
      ∃ H : Finset V, (L.ncard ≤ H.card ∨ f (a i) = v ∧ L.ncard-1 ≤ H.card) ∧
        ∀ w ∈ H, w ∉ S ∧ D.Adj (f (a i)) w := by
    rcases mem_insert.mp (q.loc _ (fam.parent i)) with e|b
    · rw [e]
      exact ⟨R.filter (D.Adj u),Or.inl x,fun _ h => ⟨free _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
    rcases mem_insert.mp b with e|b
    · rw [e]
      exact ⟨R.filter (D.Adj v),Or.inr ⟨rfl,y⟩,
        fun _ h => ⟨free _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
    exact ⟨Y,Or.inl wide,fun _ h => ⟨fun g => Finset.disjoint_left.mp yo (su g) h,send _ b _ h⟩⟩
  apply oneMore ht fam q
  · intro i;obtain ⟨H,b,g⟩ := enough i;exact ⟨H,by omega,g⟩
  obtain ⟨i,j,d⟩ := two
  obtain ⟨H,b,g⟩ := enough i
  obtain ⟨Q,c,l⟩ := enough j
  rcases b with b|b
  · exact ⟨i,H,b,g⟩
  rcases c with c|c
  · exact ⟨j,Q,c,l⟩
  exact (d (q.inj (fam.parent i) (fam.parent j) (b.1.trans c.1.symm))).elim

omit [Fintype V] in
theorem manyOutside (h : Nine D T U C) (a : X ⊆ U) {t : ℕ}
    (cost : X.card*(X.card-1) + 2*(∑ x ∈ X, down D C x) > 2*(X.card*(t-1))) :
    ∃ u ∈ X, t ≤ (X.filter (D.Adj u)).card + down D C u := by
  by_contra! m
  have d := tally (restrictTour h.tr a)
  have q := sum_le_card_nsmul X (fun u => Beta.degree D.Adj X u + down D C u) (t-1)
    (fun u b => Nat.le_sub_one_of_lt (m u b))
  rw [sum_add_distrib,smul_eq_mul] at q
  rw [sum_const,smul_eq_mul] at d
  omega

theorem manyLeaves [keyTour : Fact TournamentInput] (h : Nine D T U C) {L : Set (Fin k)} {a : ↥L → Fin k}
    (family : Family T L a (fun _ => true)) (hk : 2 ≤ k-L.ncard)
    (size : 2*(k-L.ncard)-2 ≤ (full D C U).card + 1) (t : L.ncard ≤ 5)
    (high : ∃ u ∈ U \ full D C U,
      L.ncard ≤ ((U \ full D C U).filter (D.Adj u)).card + down D C u) : False := by
  let Y := full D C U
  let A := U \ Y
  obtain ⟨u,m,g⟩ := high
  have sub : Y ⊆ U := filter_subset _ _
  have big : 2*(k-L.ncard)-2 ≤ (insert u Y).card := by
    rw [card_insert_of_notMem (mem_sdiff.mp m).2];exact size
  apply h.bad
  apply openLeaves h.ht family hk (restrictTour h.tr (insert_subset (mem_sdiff.mp m).1 sub)) big
  intro v hv
  have out (i) : C i ∉ insert u Y :=
    fun b => h.c.out i (insert_subset (mem_sdiff.mp m).1 sub b)
  rcases mem_insert.mp hv with rfl|b
  · let B := A.filter (D.Adj v)
    let W := (sites D C v).image C
    have d : Disjoint B W := Finset.disjoint_left.mpr (by
      intro x a z
      obtain ⟨i,_,rfl⟩ := mem_image.mp z
      exact h.c.out i (mem_sdiff.mp (mem_filter.mp a).1).1)
    refine ⟨B ∪ W,?_,?_⟩
    · rw [card_union_of_disjoint d,show W.card = down D C v from
        (card_image_of_injective _ h.c.inj).trans (siteCard ..)]
      exact g
    intro y q
    rcases mem_union.mp q with n|n
    · obtain ⟨s,e⟩ := mem_filter.mp n
      exact ⟨fun b => (mem_insert.mp b).elim
        (fun f => by subst y;exact h.o _ _ e e) (mem_sdiff.mp s).2,e⟩
    obtain ⟨i,a,rfl⟩ := mem_image.mp n
    exact ⟨out _,(memSites ..).mp a⟩
  refine ⟨univ.image C,by rw [card_image_of_injective _ h.c.inj,card_univ,Fintype.card_fin];exact t,?_⟩
  intro y q
  obtain ⟨i,_,rfl⟩ := mem_image.mp q
  exact ⟨out _,siteFull b _⟩

theorem distinctFamily [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k)
    (inc : K ⊆ ends T) (cnt : K.card = 5)
    {a : ↥K → Fin k} (fam : Family T (↑K) a (fun _ => true)) (two : ∃ i j, a i ≠ a j) :
    False := by
  have fullcap := fullCount D C U
  have sz := h.sz
  have price := h.price
  by_cases small : 2*(k-5)-2 ≤ (full D C U).card
  · exact h.bad (fiveEnds h.ht h.c h.tr (cnt.ge.trans (card_le_card inc)) small
      (card_pos.mp (by omega)))
  let A := U \ full D C U
  have cnt' : A.card = 8 ∨ A.card = 9 := by
    unfold A
    rw [card_sdiff_of_subset (show full D C U ⊆ U from filter_subset _ _)]
    omega
  have lo : 5 ≤ ∑ u ∈ A, down D C u := by
    have d := (facts h).1
    have s := sum_sdiff (show full D C U ⊆ U from filter_subset _ _) (f := defects D C)
    have z : (∑ u ∈ full D C U, defects D C u) = 0 := sum_eq_zero
      (fun _ m => by simp [defects,(mem_filter.mp m).2])
    rw [z,add_zero] at s
    unfold bill at d
    rw [← s] at d
    exact d.trans (sum_le_sum (fun u _ => min_le_left ..))

  have t : (↑K : Set (Fin k)).ncard = 5 := (Set.ncard_coe_finset _).trans cnt
  have fs : full D C U ⊆ U := filter_subset _ _
  have aeq : A.card + (full D C U).card = U.card := card_sdiff_add_card_eq_card fs
  have au : A ⊆ U := sdiff_subset
  rcases cnt' with r|r
  · have high := manyOutside h au (t := 5) (by rw [r];omega)
    apply manyLeaves h fam (by omega) (by omega) (by omega)
    rw [t];exact high
  let W := univ.image C
  have keep : U \ A = full D C U := by
    ext x
    simp only [A,mem_sdiff]
    exact ⟨fun b => by by_contra n; exact b.2 ⟨b.1,n⟩,fun m => ⟨fs m,fun b => b.2 m⟩⟩
  have dis : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro u m b
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    exact h.c.out i m
  apply h.bad
  apply twoLeaves h.ht fam (by omega) two h.tr au dis _ (by rw [keep];omega) _ (by omega)
    (by omega) (by unfold W;rw [card_image_of_injective _ h.c.inj,card_univ,Fintype.card_fin];omega)
  · intro u m y l
    rw [keep] at m
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact siteFull m i
  have eq (u) (_ : u ∈ A) :
      ((A ∪ W).filter (D.Adj u)).card = Beta.degree D.Adj A u + down D C u := by
    have q : W.filter (D.Adj u) = (sites D C u).image C := by
      ext y
      simp only [W,mem_filter,mem_image,mem_univ,true_and,memSites]
      constructor
      · rintro ⟨⟨i,rfl⟩,m⟩;exact ⟨i,m,rfl⟩
      rintro ⟨i,m,rfl⟩;exact ⟨⟨i,rfl⟩,m⟩
    rw [filter_union,card_union_of_disjoint
      ((dis.mono_left au).mono (filter_subset _ _) (filter_subset _ _)),q,
      card_image_of_injective _ h.c.inj,siteCard]
    rfl
  have w := tally (restrictTour h.tr au)
  rw [sum_const,smul_eq_mul,r] at w
  rw [sum_congr rfl eq,sum_add_distrib,t,r]
  omega

theorem fiveLight [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : 5 ≤ (ends T).card)
    (easy : ∀ j ∈ ends T, (preds T j).card ≤ 1) : False := by
  obtain ⟨a,fam⟩ := sinkFamily h.ht (by omega) easy
  obtain ⟨z,b⟩ := card_pos.mp (show 0 < (ends T).card by omega)
  let r := a ⟨z,b⟩
  have arc : T.Adj r z := fam.sense ⟨z,b⟩
  by_cases two : ∃ j : ↥(ends T), a j ≠ r
  · obtain ⟨j,d⟩ := two
    obtain ⟨K,inc,sub,n⟩ := exists_subsuperset_card_eq
      (insert_subset b (singleton_subset_iff.mpr j.property))
      (show ({z,j.val} : Finset (Fin k)).card ≤ 5 from by
        have := card_insert_le z {j.val};rw [card_singleton] at this;omega) s
    let f (x : ↥K) : ↥(ends T) := ⟨x.val,sub x.property⟩
    have t : Family T (↑K) (fun x => a (f x)) (fun _ => true) :=
      ⟨fun x m => fam.parent _ (sub m),fun x => fam.only (f x),fun x => fam.sense (f x)⟩
    exact distinctFamily h hk sub n t
      ⟨⟨j.val,inc (by simp)⟩,⟨z,inc (by simp)⟩,d⟩
  push Not at two
  have lt : (ends T).card < k := by
    have l := card_lt_card (show ends T ⊂ univ from
      ⟨subset_univ _,fun p => notEnd arc (p (mem_univ _))⟩)
    simpa using l
  by_cases small : (ends T).card = k-1
  · exact sixStar h (by omega) small
  obtain ⟨tr,sz⟩ := pairInfo h.c h.tr h.o 0
  have := h.sz
  apply h.bad
  apply brothers h.ht tr (by omega) arc b (by omega)
  intro i m j e
  exact ((fam.only ⟨i,m⟩ j).mp (shadow h.ht e).symm).trans (two ⟨i,m⟩)

theorem five [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 9 ≤ k) (s : 5 ≤ (ends T).card) : False := by
  apply fiveLight h (by omega) s
  intro j m
  by_contra! n
  exact h.bad (nineHeavy h.ht h.tr hk h.sz.ge h.c.inj h.c.out h.price s m n)

theorem useStar [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)} (h : Nine D T U C)
    (t : Terminal T r w L) (q : Core D T (↑(insert r (ends T) : Finset (Fin k))) X f)
    (sub : X ⊆ top D C U) (sc : (ends T).card ≤ 4)
    (arc : ∃ i, Ready D T C f r r i ∧ Ready D T C f r w (i+1) ∧
      (ends T).card ≤ 1 + L.card + (clear D C X \ {i,i+1}).card) : False := by
  obtain ⟨i,u,v,b⟩ := arc
  have z := terminalSize t
  apply h.bad
  refine starFit h.ht h.c t q (sub.trans (filter_subset _ _)) i u v
    (clear D C X \ {i,i+1}) (by simp) (by simp)
    (fun j m a g => (mem_filter.mp (mem_sdiff.mp g).1).2 j m) b _
    (le_trans (by omega) (affordAll h i)) ?_
  intro x m
  obtain ⟨l,y⟩ := mem_filter.mp m
  exact ⟨(mem_sdiff.mp l).1,fun e => (mem_sdiff.mp l).2 (sub e),y⟩

theorem middleSplit [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)}
    (h : Nine D T U C) (hk : 8 ≤ k) (s : 3 ≤ (ends T).card) (t4 : (ends T).card ≤ 4)
    (t : Terminal T r w L) (sp : Split T (univ \ insert r (ends T))) : False := by
  have card : (insert r (ends T)).card = (ends T).card+1 := card_insert_of_notMem (notEnd t.arc)
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have size := h.sz
  have b := h.price
  obtain ⟨X,sub,x,m⟩ := chooseStock D C U (a := 2*k-9-(ends T).card)
    (t := 5-(ends T).card) (by omega) (by omega)
  obtain ⟨f,q⟩ := save h.ht (restrictTour h.tr (sub.trans (filter_subset _ _))) sp (by omega) (by omega)
  by_cases t3 : (ends T).card = 3
  · obtain ⟨i,a,y,d⟩ := chooseArc h.ht t.arc q (C := C) (by omega)
    exact useStar h t q sub t4 ⟨i,a,y,by omega⟩
  obtain ⟨i,a,y,d⟩ := soloArc h.ht t.arc q (C := C) (by omega)
  exact useStar h t q sub t4 ⟨i,a,y,by omega⟩
theorem middleCap [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)}
    (h : Nine D T U C) (hk : 8 ≤ k) (s : 3 ≤ (ends T).card) (t4 : (ends T).card ≤ 4) (t : Terminal T r w L) :
    (preds T r).card + (arrows T univ (ends T)).card ≤ (ends T).card+1 := by
  have card : (insert r (ends T)).card = (ends T).card+1 := card_insert_of_notMem (notEnd t.arc)
  have d := tallyOutside h.ht (K := insert r (ends T)) (by omega) (middleSplit h hk s t4 t)
  rw [arrowCols,sum_insert (notEnd t.arc),card] at d
  rw [arrowCols];unfold preds;omega

theorem middleLight [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 8 ≤ k) (s : 3 ≤ (ends T).card) (t4 : (ends T).card ≤ 4) :
    (∀ j ∈ ends T, (preds T j).card ≤ 1) ∧
    ∃ r w L, Terminal T r w L ∧ (preds T r).card = 1 := by
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨r,w,L,t⟩ := terminalStar h.ht ⟨p,z,e.sense _ rfl⟩
  have a := middleCap h hk s t4 t
  obtain ⟨x,b,m,d⟩ := termInput h.ht (by omega) (by omega)
  have one (j) (q : j ∈ ends T) : 1 ≤ (preds T j).card := card_pos.mpr (someIn h.ht (by omega) q)
  have count : (∑ j ∈ ends T, (preds T j).card) ≤ (ends T).card+1 := by
    rw [arrowCols] at a;exact (Nat.le_add_left _ _).trans a
  have small : ∀ i ∈ ends T, ∀ j ∈ ends T, 1 < (preds T i).card → 1 < (preds T j).card → i = j := by
    intro i u j v t t'
    by_contra n
    have eq : ({i,j} : Finset (Fin k)) ⊆ ends T := insert_subset u (singleton_subset_iff.mpr v)
    have sum := sum_sdiff eq (f := fun u => (preds T u).card)
    rw [sum_pair n] at sum
    have l := sum_le_sum (s := ends T \ {i,j}) (fun u m => one u (mem_sdiff.mp m).1)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset eq] at l
    simp [n] at l
    omega
  obtain ⟨y,ex,all⟩ : ∃ y, T.Adj x y ∧ ∀ j, T.Adj x j → 1 < (preds T j).card → j = y := by
    by_cases f : ∃ y, T.Adj x y ∧ 1 < (preds T y).card
    · obtain ⟨y,m,n⟩ := f
      exact ⟨y,m,fun j q l => small j (d _ q) y (d _ m) l n⟩
    obtain ⟨y,p⟩ := memEnd b
    exact ⟨y,p,fun j q l => (f ⟨j,q,l⟩).elim⟩
  let I := univ.filter fun j => j ≠ y ∧ T.Adj x j
  have term : Terminal T x y I := by
    refine ⟨ex,d,by simp [I],?_⟩
    intro j hj i ij
    obtain ⟨n,q⟩ := (mem_filter.mp hj).2
    have v : (preds T j).card ≤ 1 := le_of_not_gt (fun l => n (all j q l))
    exact card_le_one.mp v _ (mem_filter.mpr ⟨mem_univ _,ij⟩) _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  have l := middleCap h hk s t4 term
  rw [arrowCols] at l
  have pos := card_pos.mpr m
  have v := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_one] at v
  unfold preds at l pos v one ⊢
  refine ⟨?_,x,y,I,term,by omega⟩
  intro j q
  by_contra! large
  have n := sum_lt_sum one ⟨j,q,large⟩
  rw [sum_const,smul_eq_mul,mul_one] at n
  omega

def Permit (D : Digraph V) (T : Digraph (Fin k)) (C : Fin 5 → V)
    (g : Fin k → V) (K : Finset (Fin k)) (t : Fin k) (i : Fin 5) :=
  ∀ j ∉ K, T.Adj j t → D.Adj (g j) (C i)

theorem allowArc {r w : Fin k} {g : Fin k → V}
    (ht : IsOrientedTree T) (e : T.Adj r w)
    (q : Core D T (↑K) Y g)
    (bound : (∑ i, (Y.filter (fun u => ¬D.Adj u (C i))).card) ≤ 2) :
    ∃ i, Permit D T C g K r i ∧ Permit D T C g K w (i+1) ∧
      2 ≤ (clear D C Y \ {i,i+1}).card := by
  let S := clear D C Y
  have d := clearBill D C Y
  dsimp only at d
  have large : 3 ≤ S.card := by unfold S;have := d.1;omega
  have ok (a) (i) (m : i ∈ S) : Permit D T C g K a i :=
    fun j h _ => (mem_filter.mp m).2 _ (q.loc j h)
  by_cases h : 4 ≤ S.card
  · obtain ⟨i,m,n⟩ := firstOpen S large
    have f : ({i,i+1} : Finset (Fin 5)).card = 2 := by simp [(distinctSites i).1]
    exact ⟨i,ok _ _ m,ok _ _ n,by
      change 2 ≤ (S \ _).card
      rw [card_sdiff_of_subset (insert_subset m (singleton_subset_iff.mpr n))];omega⟩
  have m : S.card = 3 := by omega
  have one (i) := d.2 (by unfold S at m; have := d.1;omega) i
  have either (i) : Permit D T C g K r i ∨ Permit D T C g K w i := by
    by_contra! n
    unfold Permit at n;push Not at n
    obtain ⟨⟨a,ha,t,u⟩,j,hj,l,v⟩ := n
    have eq := card_le_one.mp (one i) _
      (mem_filter.mpr ⟨q.loc _ ha,u⟩) _ (mem_filter.mpr ⟨q.loc _ hj,v⟩)
    obtain rfl := q.inj ha hj eq
    exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _
      (is3Clique_triple_iff.mpr ⟨shadow ht t,shadow ht l,shadow ht e⟩)
  obtain ⟨i,a,l,miss⟩ := consecutive _ _ S m (fun j t => ⟨ok _ _ t,ok _ _ t⟩) either
  refine ⟨i,a,l,?_⟩
  change 2 ≤ (S \ _).card
  have g := card_sdiff_add_card_inter S {i,i+1}
  have y : (S ∩ {i,i+1}).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp at hx hy
    grind
  omega

theorem allowSolo {r : Fin k} (ht : IsOrientedTree T)
    (e : T.Adj r w) (q : Core D T (↑K) X f)
    (bound : (∑ i, (X.filter (fun u => ¬D.Adj u (C i))).card) ≤ 1) :
    ∃ i, Permit D T C f K r i ∧ Permit D T C f K w (i+1) ∧
      3 ≤ (clear D C X \ {i,i+1}).card := by
  let S := clear D C X
  have d := clearBill D C X
  dsimp only at d
  have large : 4 ≤ S.card := by unfold S;have := d.1;omega
  have ok (a) (i) (m : i ∈ S) : Permit D T C f K a i :=
    fun j h _ => (mem_filter.mp m).2 _ (q.loc j h)
  have sz (i : Fin 5) : ({i,i+1} : Finset (Fin 5)).card = 2 := by simp [(distinctSites i).1]
  by_cases h : 5 ≤ S.card
  · obtain ⟨i,m,n⟩ := firstOpen S (by omega)
    exact ⟨i,ok _ _ m,ok _ _ n,by
      change 3 ≤ (S \ _).card
      have := le_card_sdiff ({i,i+1} : Finset (Fin 5)) S;rw [sz] at this;omega⟩
  have m : S.card = 4 := by omega
  obtain ⟨i,eq⟩ := card_eq_one.mp (show (univ \ S).card = 1 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,m])
  have clear' (j) (n : j ≠ i) : j ∈ S := by
    by_contra l
    have u := mem_sdiff.mpr ⟨mem_univ _,l⟩
    rw [eq] at u
    exact n (mem_singleton.mp u)
  have xi : i ∉ S := (mem_sdiff.mp (show i ∈ univ \ S by rw [eq];simp)).2
  have rem (j : Fin 5) : 3 ≤ (S \ {i,j}).card := by
    have a : S \ {i,j} = S \ {j} := by
      ext v; simp;grind
    rw [a];have := le_card_sdiff ({j} : Finset (Fin 5)) S;rw [card_singleton] at this;omega
  by_cases a : Permit D T C f K r i
  · exact ⟨i,a,ok _ _ (clear' _ (distinctSites i).1.symm),rem _⟩
  have b : Permit D T C f K w i := by
    by_contra n
    unfold Permit at a n;push Not at a n
    obtain ⟨j,hj,l,v⟩ := a
    obtain ⟨u,hu,t,y⟩ := n
    have one := d.2 (by unfold S at m;have := d.1;omega) i
    have same := card_le_one.mp one _
      (mem_filter.mpr ⟨q.loc _ hu,y⟩) _ (mem_filter.mpr ⟨q.loc _ hj,v⟩)
    obtain rfl := q.inj hu hj same
    exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _
      (is3Clique_triple_iff.mpr ⟨shadow ht l,shadow ht t,shadow ht e⟩)
  have ne := (show ∀ j : Fin 5, j-1 ≠ j by decide) i
  refine ⟨i-1,ok _ _ (clear' _ ne),by simpa using b,?_⟩
  rw [sub_add_cancel,pair_comm]
  exact rem _


variable {r v : Fin k}

theorem pairPermit (h : Nine D T U C) (q : Core D T (↑K) X f)
    (s : 3 ≤ (ends T).card) (t4 : (ends T).card ≤ 4)
    (b : (∑ i, (X.filter (fun u => ¬D.Adj u (C i))).card) ≤ 5-(ends T).card) :
    ∃ i, Permit D T C f K v i ∧ Permit D T C f K r (i+1) ∧
      (ends T).card ≤ (clear D C X \ {i,i+1}).card + 2 ∧
      (T.Adj v r → (ends T).card ≤ (clear D C X \ {i,i+1}).card + 1) := by
  by_cases vr : T.Adj v r
  · by_cases a : (ends T).card = 3
    · obtain ⟨i,p,t,n⟩ := allowArc h.ht vr q (C := C) (by omega)
      exact ⟨i,p,t,by omega,by omega⟩
    obtain ⟨i,p,t,n⟩ := allowSolo h.ht vr q (C := C) (by omega)
    exact ⟨i,p,t,by omega,by omega⟩
  have l := (clearBill D C X).1
  dsimp only at l
  obtain ⟨i,m,n⟩ := firstOpen (clear D C X) (by omega)
  have a := le_card_sdiff ({i,i+1} : Finset (Fin 5)) (clear D C X)
  have := card_insert_le i {i+1}
  rw [card_singleton] at this
  exact ⟨i,fun _ t _ => (mem_filter.mp m).2 _ (q.loc _ t),
    fun _ t _ => (mem_filter.mp n).2 _ (q.loc _ t),by omega,fun e => (vr e).elim⟩

theorem pairFinish [keyTour : Fact TournamentInput] (h : Nine D T U C) (t4 : (ends T).card ≤ 4)
    {a : ↥(ends T) → Fin k} (fam : Family T (↑(ends T)) a (fun _ => true))
    (ne : v ≠ r) (rchild : ∃ j, a j = r) (vchild : ¬ T.Adj v r → ∃ j, a j = v)
    (sub : X ⊆ top D C U) (i : Fin 5)
    (q : Core D T (↑(ends T)) (insert (C (i+1)) (insert (C i) X)) g)
    (gv : g v = C i) (gr : g r = C (i+1))
    (core : ∀ j, a j ≠ r → a j ≠ v → g (a j) ∈ X)
    (many : (ends T).card ≤ (clear D C X \ {i,i+1}).card + 2)
    (plus : T.Adj v r → (ends T).card ≤ (clear D C X \ {i,i+1}).card + 1) : False := by
  let H := insert (C (i+1)) (insert (C i) X)
  obtain ⟨S,m,A,_,lt,cut⟩ := familyCut h.ht h.bad fam q (W := univ \ H)
    (Finset.disjoint_left.mpr (fun _ b => (mem_sdiff.mp b).2))
  have u : (univ : Finset ↥(ends T)).card = (ends T).card := by simp
  have st := card_le_card (Finset.subset_univ S)
  have off (j) : C j ∉ X := fun b => h.c.out _ (mem_filter.mp (sub b)).1
  have block (j) (b : j ∈ S) (n) (e : g (a j) = C n) : afford D C U n ⊆ A := by
    intro y c
    obtain ⟨d,p⟩ := mem_filter.mp c
    obtain ⟨a,l⟩ := mem_sdiff.mp d
    refine cut j b y (mem_sdiff.mpr ⟨mem_univ _,?_⟩) ?_
    · intro z
      rcases mem_insert.mp z with z|z
      · exact h.c.out _ (z ▸ a)
      rcases mem_insert.mp z with z|z
      · exact h.c.out _ (z ▸ a)
      exact l (sub z)
    rw [e];exact p
  have noR (j) (b : j ∈ S) : a j ≠ r := by
    intro e
    have eq := (congrArg g e).trans gr
    have x : C (i+1+1) ∈ A := by
      apply cut j b
      · have := distinctSites i
        simp [H,h.c.inj.eq_iff,off];grind
      rw [eq];exact h.c.arc _
    have d : C (i+1+1) ∉ afford D C U (i+1) :=
      fun z => h.c.out _ (mem_sdiff.mp (mem_filter.mp z).1).1
    have := card_le_card (insert_subset x (block j b _ eq))
    rw [card_insert_of_notMem d] at this
    have := affordAll h (i+1)
    omega
  obtain ⟨j,l⟩ := rchild
  have e : j ∉ S := fun b => noR _ b l
  have n := card_le_card (subset_univ (insert j S))
  rw [card_insert_of_notMem e] at n
  have noV (j) (b : j ∈ S) : a j ≠ v := by
    intro d
    have := card_le_card (block j b _ ((congrArg g d).trans gv))
    have := affordAll h i
    omega
  obtain ⟨x,c⟩ := m
  have room : (clear D C X \ {i,i+1}).image C ⊆ A := by
    intro z w
    obtain ⟨t,b,rfl⟩ := mem_image.mp w
    obtain ⟨b,d⟩ := mem_sdiff.mp b
    apply cut x c
    · simp [H,h.c.inj.eq_iff,off] at d ⊢;grind
    exact (mem_filter.mp b).2 _ (core x (noR x c) (noV x c))
  have := card_le_card room
  rw [card_image_of_injective _ h.c.inj] at this
  by_cases y : T.Adj v r
  · have := plus y;omega
  obtain ⟨b,d⟩ := vchild y
  have nb : b ∉ insert j S := by
    intro q
    rcases mem_insert.mp q with rfl|q
    · exact ne (d.symm.trans l)
    exact noV b q d
  have := card_le_card (subset_univ (insert b (insert j S)))
  rw [card_insert_of_notMem nb,card_insert_of_notMem e] at this
  omega


theorem twoInner [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : 3 ≤ (ends T).card)
    (t4 : (ends T).card ≤ 4) (easy : ∀ j ∈ ends T, (preds T j).card ≤ 1) : False := by
  obtain ⟨a,fam⟩ := sinkFamily h.ht (by omega) easy
  obtain ⟨r,m,rt⟩ := Epsilon.last h.ht
    (show (univ \ ends T).Nonempty from card_pos.mp (by simp [card_sdiff_of_subset];omega))
  have rr := (mem_sdiff.mp m).2
  have rc (j) (e : T.Adj r j) : j ∈ ends T := by
    by_contra x
    exact rt j (mem_sdiff.mpr ⟨mem_univ _,x⟩) e
  have size := card_insert_of_notMem rr
  obtain ⟨v,d,vt⟩ := Epsilon.last h.ht
    (show (univ \ insert r (ends T)).Nonempty from
      card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega))
  have vout := (mem_sdiff.mp d).2
  have vr : v ≠ r := fun x => vout (mem_insert.mpr (.inl x))
  have vv : v ∉ ends T := fun x => vout (mem_insert_of_mem x)
  have vc (j) (e : T.Adj v j) : j ∈ insert r (ends T) := by
    by_contra x
    exact vt j (mem_sdiff.mpr ⟨mem_univ _,x⟩) e
  let K := insert v (insert r (ends T))
  have n : K.card = (ends T).card+2 := by
    unfold K;rw [card_insert_of_notMem vout,size]
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have sz := h.sz
  have b := h.price
  obtain ⟨X,sub,x,c⟩ := chooseStock D C U (a := max 1 (2*(k-K.card)-2))
    (t := 5-(ends T).card) (by omega) (by omega)
  obtain ⟨f,q⟩ := kernel h.ht (restrictTour h.tr (sub.trans (filter_subset _ _)))
    (card_pos.mp (by omega)) (S := K) (by omega) (by omega)
  obtain ⟨i,vi,ri,cm,cp⟩ := pairPermit (v := v) (r := r) h q s t4 c
  have off (j) : C j ∉ X := fun b => h.c.out _ (mem_filter.mp (sub b)).1
  unfold K at q;rw [coe_insert,coe_insert] at q
  have g := returnOne h.ht q (off i) (by
    intro j m
    refine ⟨fun e => (m (Set.mem_insert_of_mem _ ?_)).elim,vi _ ?_⟩
    · have t := vc _ e; simpa using t
    simpa [K] using m)
  have g' := returnOne h.ht g (x := C (i+1)) (by simp [h.c.inj.ne (distinctSites i).1.symm,off]) (by
    intro j m
    refine ⟨fun e => (m (Set.mem_insert_of_mem _ (rc _ e))).elim,?_⟩
    intro e
    by_cases y : j = v
    · rw [y,atCentre,if_pos rfl];exact h.c.arc _
    rw [atCentre,if_neg y]
    exact ri _ (by simpa [K,y] using m) e)
  apply pairFinish h t4 fam vr _ _ sub i g' (by simp [atCentre,vr])
    (by simp [atCentre]) _ cm cp
  · obtain ⟨j,a⟩ := memEnd rr
    exact ⟨⟨j,rc _ a⟩,((fam.only _ _).mp (shadow h.ht a).symm).symm⟩
  · intro d
    obtain ⟨j,b⟩ := memEnd vv
    have l := (mem_insert.mp (vc j b)).resolve_left (fun e => d (e ▸ b))
    exact ⟨⟨j,l⟩,((fam.only _ _).mp (shadow h.ht b).symm).symm⟩
  intro j t u
  simp only [atCentre,if_neg t,if_neg u]
  exact q.loc _ (by simp [t,u];exact fam.parent j)

theorem middle [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 8 ≤ k) (s : 3 ≤ (ends T).card)
    (t4 : (ends T).card ≤ 4) : False :=
  twoInner h (by omega) s t4 (middleLight h hk s t4).1


variable {x y : Fin k}

omit [Fintype V] in
theorem atFour (tr : Tour D.Adj X) (c : X.card = 4) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ u ∈ X, ∃ v ∈ X, a ≠ b ∧ a ≠ u ∧ a ≠ v ∧
      b ≠ u ∧ b ≠ v ∧ u ≠ v ∧ D.Adj a b ∧ D.Adj b u ∧ D.Adj u v := by
  let R := fun x y : ↥X => D.Adj x y
  have tot : ∀ x y, x ≠ y → R x y ∨ R y x := fun x y n =>
    tr.2 _ x.property _ y.property (fun e => n (Subtype.ext e))
  obtain ⟨w,m,h⟩ := Arborescence.median R tot (by rw [Fintype.card_coe,c];omega)
  rw [Fintype.card_coe,c] at m h
  have e (i : ℕ) (n : i < 3) : R (w i) (w (i+1)) := by
    have q := h i (i+1) (by omega) (by omega)
    dsimp only at q
    obtain ⟨j,b⟩ := card_pos.mp
      (show 0 < ((Ioc i (i+1)).filter (fun j => R (w i) (w j))).card by omega)
    obtain ⟨b,g⟩ := mem_filter.mp b
    have := mem_Ioc.mp b
    rwa [show i+1 = j by omega]
  have ne (i j : ℕ) (u : i < j) (v : j < 4) : (w i).val ≠ (w j).val :=
    fun b => u.ne (m i j (by omega) v (Subtype.ext b))
  exact ⟨_,(w 0).property,_,(w 1).property,_,(w 2).property,_,(w 3).property,
    ne _ _ (by decide) (by decide),ne _ _ (by decide) (by decide),ne _ _ (by decide) (by decide),
    ne _ _ (by decide) (by decide),ne _ _ (by decide) (by decide),ne _ _ (by decide) (by decide),
    e 0 (by decide),e 1 (by decide),e 2 (by decide)⟩

theorem trioPlace {a b : Fin k} {u v t : V} (ht : IsOrientedTree T)
    (q : Core D T (↑K) X g) (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K)
    (eq : K = {x,a,b}) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b)
    (gu : ∀ j ∉ K, ∀ i ∈ K, T.Adj j i → i = x ∧ D.Adj (g j) u)
    (u0 : u ∉ X) (v0 : v ∉ X) (t0 : t ∉ X) (uv : u ≠ v) (ut : u ≠ t) (vt : v ≠ t)
    (f1 : T.Adj x a → D.Adj u v) (f2 : T.Adj a x → D.Adj v u)
    (f3 : T.Adj x b → D.Adj u t) (f4 : T.Adj b x → D.Adj t u)
    (f5 : T.Adj a b → D.Adj v t) (f6 : T.Adj b a → D.Adj t v) :
    ContainsSubdigraph D T := by
  let f i := if i = x then u else if i = a then v else t
  have fx : f x = u := by simp [f]
  have fa : f a = v := by simp [f,xa.symm]
  have fb : f b = t := by simp [f,xb.symm,ab.symm]
  refine patch q (f := f) (Y := univ) ⟨?_,fun _ _ => mem_univ _,?_⟩ ?_ sink ?_
  · intro i m j n h
    simp only [eq,mem_coe,mem_insert,mem_singleton] at m n
    grind
  · intro i m j n e
    have := (shadow ht e).ne
    simp only [eq,mem_insert,mem_singleton] at m n
    grind
  · intro i _
    unfold f;split_ifs <;> assumption
  intro j n i m e
  obtain ⟨rfl,t⟩ := gu j n i m e
  rwa [fx]

def Sparse (T : Digraph (Fin k)) :=
  (ends T).card ≤ 2 ∨ ∀ x, (adjacent T x).card ≤ 2

theorem singleExit [keyTour : Fact TournamentInput] {a b : Fin k} (h : Nine D T U C) (s : Sparse T)
    (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K)
    (eq : K = {x,a,b}) (ab : a ≠ b)
    (yn : y ∉ K) (yx : T.Adj y x)
    (one : ∀ i ∉ K, ∀ j ∈ K, T.Adj i j → j = x)
    (xa : T.Adj x a) : ¬ T.Adj x b := by
  intro xb
  have ax := (shadow h.ht xa).ne
  have bx := (shadow h.ht xb).ne
  have am : a ∈ K := by simp [eq]
  have bm : b ∈ K := by simp [eq]
  have sm := (facts h).2.2.2.2.2
  rcases s with s|s
  · have ac := h.ht.2.2.cliqueFree (by decide : 3 ≤ 3)
    have no : ¬ (fromRel T.Adj).Adj a b := fun e => ac _
      (is3Clique_triple_iff.mpr ⟨shadow h.ht xa,shadow h.ht xb,e⟩)
    have aa : a ∈ ends T := by
      refine mem_filter.mpr ⟨mem_univ _,fun j e => ?_⟩
      have := sink _ am _ e
      have := (shadow h.ht e).ne
      have := h.ht.1 _ _ xa
      have d : j ≠ b := by rintro rfl;exact no (shadow h.ht e)
      simp only [eq,mem_insert,mem_singleton] at *
      grind
    have bb : b ∈ ends T := by
      refine mem_filter.mpr ⟨mem_univ _,fun j e => ?_⟩
      have := sink _ bm _ e
      have := (shadow h.ht e).ne
      have := h.ht.1 _ _ xb
      have d : j ≠ a := by rintro rfl;exact no (shadow h.ht e).symm
      simp only [eq,mem_insert,mem_singleton] at *
      grind
    have pair : ends T = {a,b} := (eq_of_subset_of_card_le
      (insert_subset aa (singleton_subset_iff.mpr bb)) (by simpa [ab] using s)).symm
    obtain ⟨tr,t⟩ := pairInfo h.c h.tr h.o 0
    have := h.sz
    apply h.bad
    apply brothers h.ht tr (by omega) xa aa (by omega)
    intro i m j e
    have t := notEnd e
    have g : j ∈ K := by
      by_contra n
      have := one _ n i (by rw [pair] at m;rw [eq];exact mem_insert_of_mem m) e
      subst i;exact notEnd xa m
    rw [eq] at g
    exact (mem_insert.mp g).resolve_right (by rw [← pair];exact t)
  have sub : ({y,a,b} : Finset (Fin k)) ⊆ adjacent T x :=
    insert_subset ((nearEq h.ht ..).mpr (shadow h.ht yx).symm)
      (insert_subset ((nearEq h.ht ..).mpr (shadow h.ht xa))
        (singleton_subset_iff.mpr ((nearEq h.ht ..).mpr (shadow h.ht xb))))
  have ya : y ≠ a := by rintro rfl;exact yn am
  have yb : y ≠ b := by rintro rfl;exact yn bm
  have := (card_le_card sub).trans (s x)
  simp [ya,yb,ab] at this

theorem takeOne [keyTour : Fact TournamentInput] (h : Nine D T U C) (z : (zeroes D C U).card ≤ 3) :
    ∃ X ⊆ U, U.card ≤ X.card + 3 ∧ (∀ u ∈ X, 1 ≤ down D C u) ∧
      ∀ i, ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  by_cases b : (zeroes D C U).Nonempty
  · refine ⟨U \ zeroes D C U,sdiff_subset,?_,?_,?_⟩
    · rw [card_sdiff_of_subset (show zeroes D C U ⊆ U from filter_subset _ _)];omega
    · intro u m
      obtain ⟨p,q⟩ := mem_sdiff.mp m
      by_contra! t
      exact q (mem_filter.mpr ⟨p,by omega⟩)
    intro i
    obtain ⟨u,a⟩ := b
    obtain ⟨x,y⟩ := mem_filter.mp a
    refine ⟨u,x,fun m => (mem_sdiff.mp m).2 a,(h.c.join _ x _).resolve_left ?_⟩
    intro d
    exact (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from
      ⟨i,(memSites ..).mpr d⟩))) y
  obtain ⟨a,p,l⟩ := h.leaf
  have f := pairFloor h.ht h.o h.bad l h.hk h.c h.tr h.sz
  have get (i) : (cov D C U i).Nonempty :=
    card_pos.mp (by have := (f i).1;have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp b);omega)
  obtain ⟨u,x⟩ := get 0
  obtain ⟨v,y⟩ := get 2
  have s : ({u,v} : Finset V) ⊆ U := insert_subset (mem_filter.mp (mem_filter.mp x).1).1
    (singleton_subset_iff.mpr (mem_filter.mp (mem_filter.mp y).1).1)
  refine ⟨U \ {u,v},sdiff_subset,?_,?_,?_⟩
  · rw [card_sdiff_of_subset s];have := card_insert_le u {v};rw [card_singleton] at this;omega
  · intro w m
    by_contra! p
    exact b ⟨w,mem_filter.mpr ⟨(mem_sdiff.mp m).1,by omega⟩⟩
  intro i
  by_contra! n
  have a (w) (m : w ∈ ({u,v} : Finset V)) : i ∈ sites D C w :=
    (memSites ..).mpr ((h.c.join _ (s m) i).resolve_right (n _ (s m) (fun e => (mem_sdiff.mp e).2 m)))
  have ku := (mem_filter.mp x).2 (a u (by simp))
  have kv := (mem_filter.mp y).2 (a v (by simp))
  exact (show ∀ i : Fin 5, i ∈ ({0,0+1} : Finset (Fin 5)) →
    i ∈ ({2,2+1} : Finset (Fin 5)) → False by decide) i ku kv
theorem emergency [keyTour : Fact TournamentInput] {u v t : V}
    (h : Nine D T U C) (s : Sparse T) (q : Core D T (↑K) X g)
    (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K)
    (n : K.card = 3) (sub : X ⊆ U)
    (xm : x ∈ K) (yn : y ∉ K) (yx : T.Adj y x)
    (one : ∀ i ∉ K, ∀ j ∈ K, T.Adj i j → (i,j) = (y,x))
    (u0 : u ∉ X) (v0 : v ∉ X) (t0 : t ∉ X) (uv : u ≠ v) (ut : u ≠ t) (vt : v ≠ t)
    (gu : D.Adj (g y) u) (go : D.Adj u v) (next : D.Adj v t)
    (um : u ∈ zeroes D C U) (vm : v ∈ zeroes D C U) : False := by
  have gu' (i) (m : i ∉ K) (j) (l : j ∈ K) (e : T.Adj i j) : j = x ∧ D.Adj (g i) u := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (one i m j l e)
    exact ⟨rfl,gu⟩
  have takes (z) (m : z ∈ zeroes D C U) (i) : D.Adj (C i) z := by
    obtain ⟨a,b⟩ := mem_filter.mp m
    apply (h.c.join _ a _).resolve_left
    intro d
    exact (ne_of_gt (card_pos.mpr (show (sites D C z).Nonempty from
      ⟨i,(memSites ..).mpr d⟩))) b
  have off (i) : C i ∉ X := fun m => h.c.out _ (sub m)
  have place' (a b) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b) (eq : K = {x,a,b})
      (ar : T.Adj x a) : False := by
    have na := h.ht.1 _ _ ar
    have nb := singleExit h s sink eq ab yn yx (fun _ m _ l e => (gu' _ m _ l e).1) ar
    apply h.bad
    by_cases e : T.Adj a b
    · have no : ¬ T.Adj b x := fun r => h.ht.2.2.cliqueFree (by decide : 3 ≤ 3) _
        (is3Clique_triple_iff.mpr ⟨shadow h.ht ar,(shadow h.ht r).symm,shadow h.ht e⟩)
      exact trioPlace h.ht q sink eq xa xb ab gu' u0 v0 t0 uv ut vt
        (fun _ => go) (fun r => (na r).elim) (fun r => (nb r).elim)
        (fun r => (no r).elim) (fun _ => next) (fun r => (h.ht.1 _ _ e r).elim)
    exact trioPlace h.ht q sink eq xa xb ab gu' u0 v0 (off 0) uv
      (fun l => h.c.out _ (l ▸ (mem_filter.mp um).1)) (fun l => h.c.out _ (l ▸ (mem_filter.mp vm).1))
      (fun _ => go) (fun r => (na r).elim) (fun r => (nb r).elim)
      (fun _ => takes _ um _) (fun r => (e r).elim) (fun _ => takes _ vm _)
  obtain ⟨a,b,d,l⟩ := card_eq_two.mp (show (K.erase x).card = 2 by rw [card_erase_of_mem xm,n])
  have eq : K = {x,a,b} := by rw [← l,insert_erase xm]
  have xab := notMem_erase x K
  rw [l,mem_insert,mem_singleton] at xab
  obtain ⟨xa,xb⟩ := not_or.mp xab
  by_cases ar : T.Adj x a
  · exact place' a b xa xb d eq ar
  by_cases br : T.Adj x b
  · exact place' b a xb xa d.symm (by rw [eq,pair_comm a b]) br
  have z (a b) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b) (eq : K = {x,a,b})
      (na : ¬T.Adj x a) (nb : ¬T.Adj x b) (no : ¬T.Adj b a) : False :=
    h.bad (trioPlace h.ht q sink eq xa xb ab gu' u0 (off 0) (off (0+1))
      (fun l => h.c.out _ (l ▸ (mem_filter.mp um).1)) (fun l => h.c.out _ (l ▸ (mem_filter.mp um).1))
      (h.c.inj.ne (by decide)) (fun r => (na r).elim) (fun _ => takes _ um _)
      (fun r => (nb r).elim) (fun _ => takes _ um _) (fun _ => h.c.arc _) (fun r => (no r).elim))
  by_cases e : T.Adj b a
  · exact z b a xb xa d.symm (by rw [eq,pair_comm a b]) br ar (h.ht.1 _ _ e)
  exact z a b xa xb d eq ar br e

theorem takeFour [keyTour : Fact TournamentInput] (h : Nine D T U C) (s : Sparse T) (hk : 6 ≤ k)
    (n : K.card = 3) (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K)
    (un : ∀ i ∉ K, ∀ j ∈ K, T.Adj i j → ∀ v ∉ K, ∀ w ∈ K, T.Adj v w → (v,w) = (i,j)) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    (∀ i ∉ K, ∀ j ∈ K, T.Adj i j → 1 ≤ down D C (g i)) ∧
    ∀ i, ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  have sz := h.sz
  have z := (facts h).2.1
  by_cases b : (zeroes D C U).card = 4
  · have sub : zeroes D C U ⊆ U := filter_subset _ _
    obtain ⟨a,m,u,p,v,t,w,r,au,av,aw,uv,uw,vw,f,l,e⟩ := atFour (restrictTour h.tr sub) b
    let X := U \ (zeroes D C U).erase a
    have cx : X.card = U.card-3 := by
      unfold X;rw [card_sdiff_of_subset ((erase_subset _ _).trans sub),card_erase_of_mem m,b]
    have xu : X ⊆ U := sdiff_subset
    obtain ⟨g,q⟩ := kernel h.ht (restrictTour h.tr xu)
      (card_pos.mp (by omega)) (S := K) (by omega) (by omega)
    have off {y} (m : y ∈ zeroes D C U) (n : a ≠ y) : y ∉ X :=
      fun d => (mem_sdiff.mp d).2 (mem_erase.mpr ⟨n.symm,m⟩)
    refine ⟨_,xu,g,q,?_,?_⟩
    · intro i a' j k e'
      by_contra! small
      obtain ⟨x,y⟩ := mem_sdiff.mp (q.loc _ a')
      have eq : g i = a := by
        by_contra nn;exact y (mem_erase.mpr ⟨nn,mem_filter.mpr ⟨x,by omega⟩⟩)
      exact emergency h s q sink n xu k a' e' (un _ a' _ k e')
        (off p au) (off t av) (off r aw) uv uw vw (by rw [eq];exact f) l e p t
    intro i
    refine ⟨_,sub p,off p au,(h.c.join _ (sub p) _).resolve_left ?_⟩
    intro d
    exact (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from
      ⟨i,(memSites ..).mpr d⟩))) (mem_filter.mp p).2
  obtain ⟨X,a,p,q,d⟩ := takeOne h (by omega)
  obtain ⟨g,u⟩ := kernel h.ht (restrictTour h.tr a)
    (card_pos.mp (by omega)) (S := K) (by omega) (by omega)
  exact ⟨_,a,g,u,fun _ n _ _ _ => q _ (u.loc _ n),d⟩

end BurrGA.Zeta

namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}

variable [Fintype V]

omit [Fintype V] in
theorem touch (ht : IsOrientedTree T) (u : Disjoint A K) (a : A.Nonempty)
    (n : A.card ≤ (arrows T A A).card + 1)
    (e : K.card ≤ (arrows T K K).card + 1) : (arrows T A K).card ≤ 1 := by
  have d : Disjoint (arrows T A A) (arrows T K K) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ q t
    exact Finset.disjoint_left.mp u ((memArrow ..).mp q).1 ((memArrow ..).mp t).1
  have s : Disjoint (arrows T A A ∪ arrows T K K) (arrows T A K) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ q t
    obtain ⟨m,l,_⟩ := (memArrow ..).mp t
    rcases mem_union.mp q with q|q
    · exact Finset.disjoint_left.mp u ((memArrow ..).mp q).2.1 l
    exact Finset.disjoint_left.mp u m ((memArrow ..).mp q).1
  have b := acyclic ht (A := A ∪ K) (E := arrows T A A ∪ arrows T K K ∪ arrows T A K)
    (a.mono subset_union_left) (by
      intro i j t
      simp only [mem_union,memArrow] at t ⊢
      tauto)
  rw [card_union_of_disjoint s,card_union_of_disjoint d,card_union_of_disjoint u] at b
  omega

omit [Fintype V] in
theorem shiftOne (d : Fin k → Fin 5) (_q : Core D T (↑K) X g)
    (n : (arrows T A K).card ≤ 1)
    (rest : ∀ i ∉ K, i ∉ A → g i ∈ full D C U)
    (fit : ∀ i ∈ A, ∀ j ∈ K, T.Adj i j → 1 ≤ down D C (g i)) :
    ∃ i, Fits D T C K K g d i := by
  by_cases h : (arrows T A K).Nonempty
  · obtain ⟨⟨i,j⟩,x⟩ := h
    obtain ⟨a,b,e⟩ := (memArrow ..).mp x
    obtain ⟨z,w⟩ := card_pos.mp (show 0 < (sites D C (g i)).card from fit i a j b e)
    refine ⟨z-d j,?_⟩
    intro y m t l r
    by_cases p : y ∈ A
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (card_le_one.mp n _ x _ ((memArrow ..).mpr ⟨p,l,r⟩))
      rw [sub_add_cancel];exact (memSites ..).mp w
    exact siteFull (rest _ m p) _
  refine ⟨0,fun y m t l r => siteFull (rest _ m ?_) _⟩
  exact fun a => h ⟨_,(memArrow ..).mpr ⟨a,l,r⟩⟩

theorem tightThree [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 6 ≤ k) (s : Sparse T)
    (n : K.card = 3) (tree : K.card ≤ (arrows T K K).card + 1)
    (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K)
    (sp : ¬Split T (univ \ K)) (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  let A := univ \ K
  have a : A.Nonempty := card_pos.mp (by simp [A,card_sdiff_of_subset];omega)
  have b := touch h.ht (show Disjoint A K from sdiff_disjoint) a (cutCount sp a) tree
  have y (i) (n : i ∉ K) : i ∈ A := mem_sdiff.mpr ⟨mem_univ _,n⟩
  obtain ⟨X,m,g,q,p,r⟩ := takeFour h s hk n sink
    (fun _ u _ v e _ l _ t w => card_le_one.mp b _ ((memArrow ..).mpr ⟨y _ l,t,w⟩)
      _ ((memArrow ..).mpr ⟨y _ u,v,e⟩))
  obtain ⟨i,f⟩ := shiftOne d q b (U := U) (C := C) (fun _ n l => (l (y _ n)).elim)
    (fun x m => p x (mem_sdiff.mp m).2)
  exact ⟨X,m,g,q,i,f,r i⟩

theorem widen [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2) :
    ∃ X ⊆ U, 2*k-10 ≤ X.card ∧ (∀ u ∈ X, 1 ≤ down D C u) ∧
    ∀ i, 2 ≤ (afford D C U i \ X).card := by
  have size := h.sz
  have four := (facts h).2.1
  have sub : top D C U ⊆ U := filter_subset _ _
  have topC := topCount D C U
  have price := h.price
  have order := (facts h).2.2.1
  suffices ∃ X ⊆ U, 2*k-10 ≤ X.card ∧ (∀ u ∈ X, 1 ≤ down D C u) ∧
      (X \ top D C U).card ≤ 1 by
    obtain ⟨X,m,p,d,t⟩ := this
    refine ⟨X,m,p,d,fun i => ?_⟩
    have e : afford D C U i ∩ X ⊆ X \ top D C U :=
      fun _ m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        (mem_sdiff.mp (mem_filter.mp (mem_inter.mp m).1).1).2⟩
    have := card_le_card e
    have := affordAll h i
    have := card_sdiff_add_card_inter (afford D C U i) X
    omega
  have wide (u) (m : u ∈ top D C U) : 1 ≤ down D C u := by have := (mem_filter.mp m).2;omega
  by_cases z : 2*k-10 ≤ (top D C U).card
  · exact ⟨_,sub,z,wide,by simp⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < (low D C U).card by omega)
  obtain ⟨v,a,b⟩ := mem_filter.mp m
  have n : u ∉ top D C U := fun e => by have := (mem_filter.mp e).2;omega
  refine ⟨insert u (top D C U),insert_subset v sub,by rw [card_insert_of_notMem n];omega,?_,?_⟩
  · intro y t
    rcases mem_insert.mp t with rfl|t
    · exact a
    exact wide _ t
  apply card_le_one.mpr
  intro x p y q
  simp at p q
  grind

omit [Fintype V] in
theorem spliceMarked (h : Part D T A X f) (q : Part D T B (X \ A.image f) g)
    (sep : Apart T A B) : Part D T (A ∪ B) X (fun i => if i ∈ A then f i else g i) := by
  have diff (i) (a : i ∈ A) (j) (b : j ∈ B) : f i ≠ g j := fun e =>
    (mem_sdiff.mp (q.loc j b)).2 (mem_image.mpr ⟨i,a,e⟩)
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj e
    by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp only [a,b,if_pos] at e
    · exact h.inj a b e
    · exact (diff i a j ((mem_union.mp hj).resolve_left b) e).elim
    · exact (diff j b i ((mem_union.mp hi).resolve_left a) e.symm).elim
    exact q.inj ((mem_union.mp hi).resolve_left a) ((mem_union.mp hj).resolve_left b) e
  · intro i m;split
    · exact h.loc _ ‹_›
    next n => exact (mem_sdiff.mp (q.loc _ ((mem_union.mp m).resolve_left n))).1
  intro i hi j hj e
  by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp only [a,b,if_pos]
  · exact h.arcs _ a _ b e
  · exact ((sep i a j ((mem_union.mp hj).resolve_left b)).1 e).elim
  · exact ((sep j b i ((mem_union.mp hi).resolve_left a)).2 e).elim
  exact q.arcs _ ((mem_union.mp hi).resolve_left a) _ ((mem_union.mp hj).resolve_left b) e


theorem easyTurn [keyTour : Fact TournamentInput] (h : Nine D T U C) (tree : K.card ≤ (arrows T K K).card + 1)
    (d : Fin k → Fin 5) (sub : X ⊆ top D C U)
    (cost : (∑ i, (X.filter (fun u => ¬ D.Adj u (C i))).card) ≤ 4)
    (q : Core D T (↑K) X g) (n : 1 ≤ K.card) :
    ∃ i, Fits D T C K K g d i ∧ 2 ≤ (afford D C U i \ X).card := by
  have a := acyclic h.ht (A := K) (E := arrows T K K)
    (card_pos.mp n) (fun _ _ => (memArrow ..).mp)
  have b := shifts (C := C) q (singleHit h.ht (Subset.refl K) (by omega)) d
  obtain ⟨i,t⟩ := card_pos.mp (show 0 < (univ.filter (Fits D T C K K g d)).card by omega)
  have dis : Disjoint (afford D C U i) X :=
    Finset.disjoint_left.mpr (fun _ n m => (mem_sdiff.mp (mem_filter.mp n).1).2 (sub m))
  exact ⟨i,(mem_filter.mp t).2,by rw [sdiff_eq_self_of_disjoint dis];exact le_trans (by decide) (affordAll h i)⟩

theorem takeAll [keyTour : Fact TournamentInput] (h : Nine D T U C) (z : (zeroes D C U).card ≤ 4) :
    ∃ X ⊆ U, U.card ≤ X.card + 4 ∧ (∀ u ∈ X, 1 ≤ down D C u) ∧
      ∀ i, ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  by_cases b : (zeroes D C U).Nonempty
  · refine ⟨U \ zeroes D C U,sdiff_subset,?_,?_,?_⟩
    · rw [card_sdiff_of_subset (show zeroes D C U ⊆ U from filter_subset _ _)];omega
    · intro u m
      obtain ⟨p,q⟩ := mem_sdiff.mp m
      by_contra! t
      exact q (mem_filter.mpr ⟨p,by omega⟩)
    intro i
    obtain ⟨u,a⟩ := b
    obtain ⟨x,y⟩ := mem_filter.mp a
    refine ⟨u,x,fun m => (mem_sdiff.mp m).2 a,(h.c.join _ x _).resolve_left ?_⟩
    intro d
    exact (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from
      ⟨i,(memSites ..).mpr d⟩))) y
  obtain ⟨a,p,l⟩ := h.leaf
  have f := pairFloor h.ht h.o h.bad l h.hk h.c h.tr h.sz
  have get (i) : (cov D C U i).Nonempty :=
    card_pos.mp (by have := (f i).1;have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp b);omega)
  obtain ⟨u,x⟩ := get 0
  obtain ⟨v,y⟩ := get 2
  have s : ({u,v} : Finset V) ⊆ U := insert_subset (mem_filter.mp (mem_filter.mp x).1).1
    (singleton_subset_iff.mpr (mem_filter.mp (mem_filter.mp y).1).1)
  refine ⟨U \ {u,v},sdiff_subset,?_,?_,?_⟩
  · rw [card_sdiff_of_subset s];have := card_insert_le u {v};rw [card_singleton] at this;omega
  · intro w m
    by_contra! p
    exact b ⟨w,mem_filter.mpr ⟨(mem_sdiff.mp m).1,by omega⟩⟩
  intro i
  by_contra! n
  have a (w) (m : w ∈ ({u,v} : Finset V)) : i ∈ sites D C w :=
    (memSites ..).mpr ((h.c.join _ (s m) i).resolve_right (n _ (s m) (fun e => (mem_sdiff.mp e).2 m)))
  have ku := (mem_filter.mp x).2 (a u (by simp))
  have kv := (mem_filter.mp y).2 (a v (by simp))
  exact (show ∀ i : Fin 5, i ∈ ({0,0+1} : Finset (Fin 5)) →
    i ∈ ({2,2+1} : Finset (Fin 5)) → False by decide) i ku kv

theorem extraTurn [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 8 ≤ k) (s : (ends T).card ≤ 2)
    (n : K.card = 3) (tree : K.card ≤ (arrows T K K).card + 1)
    (sp : Split T (univ \ K)) (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  have sz := h.sz
  have ord := (facts h).2.2.1
  have cnt := topCount D C U
  have price := h.price
  obtain ⟨X,sub,x,c⟩ := chooseStock D C U (a := 2*k-11) (t := 3) (by omega) (by omega)
  have xu := sub.trans (show top D C U ⊆ U from filter_subset _ _)
  have tr := restrictTour h.tr xu
  by_cases placed : ∃ g, Core D T (↑K) X g
  · obtain ⟨g,q⟩ := placed
    obtain ⟨i,p,w⟩ := easyTurn h tree d sub (by omega) q (by omega)
    obtain ⟨u,m⟩ := card_pos.mp (show 0 < (afford D C U i \ X).card by omega)
    obtain ⟨l,b⟩ := mem_sdiff.mp m
    exact ⟨_,xu,g,q,i,p,u,(mem_sdiff.mp (mem_filter.mp l).1).1,b,(mem_filter.mp l).2⟩
  obtain ⟨A,B,a,b,ord,u,dis,t⟩ := sp
  have size := card_union_of_disjoint dis
  rw [u,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at size
  have bp := card_pos.mpr b
  have single : B.card = 1 := by
    by_contra ns
    obtain ⟨g,q⟩ := twoParts h.ht tr t (by unfold fee;omega)
    rw [u] at q
    exact placed ⟨g,corePart q⟩
  have conn : ¬Split T A := by
    rintro ⟨P,Q,i,j,o,r,e,l⟩
    have y := card_union_of_disjoint e
    rw [r] at y
    have := card_pos.mpr j
    obtain ⟨g,q⟩ := twoParts h.ht tr l (by unfold fee;omega)
    rw [r] at q
    have := le_card_sdiff (A.image g) X
    have : (A.image g).card ≤ A.card := card_image_le
    obtain ⟨f,v⟩ := onPart h.ht (restrictTour tr (show X \ A.image g ⊆ X from sdiff_subset))
      (A := B) (by unfold fee;omega)
    obtain ⟨f,v⟩ := splice q v t
    rw [u] at v
    exact placed ⟨f,corePart v⟩
  obtain ⟨Y,y,l,z,r⟩ := takeAll h (facts h).2.1
  have fulls := fullCount D C U

  obtain ⟨p,bp⟩ := card_pos.mp (show 0 < (full D C U).card by omega)
  have pu := (mem_filter.mp bp).1
  let Z := insert p Y
  have zu : Z ⊆ U := insert_subset pu y
  have big : 2*k-9 ≤ Z.card := le_trans (by omega : 2*k-9 ≤ Y.card) (card_le_card (subset_insert ..))
  obtain ⟨f,j⟩ := onPart h.ht (restrictTour h.tr (show ({p} : Finset V) ⊆ U from
    singleton_subset_iff.mpr pu)) (A := B) (by rw [card_singleton,single];unfold fee;decide)
  have fz : Part D T B Z f := ⟨j.inj,fun i m => (insert_subset (mem_insert_self _ _) (empty_subset _)) (j.loc i m),j.arcs⟩
  have := le_card_sdiff (B.image f) Z
  have : (B.image f).card ≤ B.card := card_image_le
  obtain ⟨g,q⟩ := onPart h.ht (restrictTour h.tr (show Z \ B.image f ⊆ U from sdiff_subset.trans zu))
    (A := A) (by unfold fee;omega)
  have e := spliceMarked fz q (fun i m j n => (t j n i m).symm)
  rw [union_comm,u] at e
  have Q := corePart e
  have ak : Disjoint A K := Finset.disjoint_left.mpr (by
    intro i m
    have a : i ∈ univ \ K := u ▸ mem_union_left B m
    exact (mem_sdiff.mp a).2)
  obtain ⟨i,g'⟩ := shiftOne d Q (touch h.ht ak a (cutCount conn a) tree) (U := U) (C := C)
    (by
      intro i n m
      have s : i ∈ A ∪ B := by rw [u];exact mem_sdiff.mpr ⟨mem_univ _,n⟩
      have w := (mem_union.mp s).resolve_left m
      rw [if_pos w,mem_singleton.mp (j.loc _ w)]
      exact bp)
    (by
      intro i m _ _ _
      have a := Q.loc i (Finset.disjoint_left.mp ak m)
      rcases mem_insert.mp a with eq|n
      · rw [eq];have := (mem_filter.mp bp).2;omega
      exact z _ n)
  obtain ⟨v,l,n,g⟩ := r i
  have vp : v ≠ p := by rintro rfl;exact h.o _ _ g (siteFull bp i)
  exact ⟨Z,zu,_,Q,i,g',v,l,fun m => (mem_insert.mp m).elim vp n,g⟩

theorem opposite [keyTour : Fact TournamentInput] (h : Nine D T U C) (s : (ends T).card ≤ 2) :
    ∃ z p, Bundle T {z} p false := by
  have k6 := (facts h).2.2.2.2.2
  by_contra! n
  have large (x) (nil : ∀ y, ¬ T.Adj y x) : 2 ≤ (kids T x).card := by
    have ne : x ∉ ends T := by
      intro m;obtain ⟨y,p⟩ := someIn h.ht (by omega) m
      exact nil _ (mem_filter.mp p).2
    obtain ⟨y,e⟩ := memEnd ne
    by_contra! t
    apply n x y
    refine ⟨Set.singleton_nonempty _,(shadow h.ht e).ne.symm,?_,fun _ b =>
      by obtain rfl := Set.mem_singleton_iff.mp b;exact e⟩
    intro v m i
    obtain rfl := Set.mem_singleton_iff.mp m
    refine ⟨fun g => ?_,by rintro rfl;exact shadow h.ht e⟩
    have a := ((fromRel_adj ..).mp g).2.resolve_right (nil _)
    exact card_le_one.mp (show (kids T v).card ≤ 1 by omega)
      _ (mem_filter.mpr ⟨mem_univ _,a⟩) _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have ht : IsOrientedTree (turned T false) :=
    ⟨turnedAsym h.ht.1 false,by rw [sameShadow];exact h.ht.2⟩
  obtain ⟨r,_,a⟩ := Epsilon.last ht (A := univ) (card_pos.mp (by
    rw [card_univ,Fintype.card_fin];omega))
  have ar := large r (fun y => a y (mem_univ _))
  have right : SumnerCut.Outward T.Adj univ r := by
    refine ⟨mem_univ _,?_⟩
    intro i _ ne
    by_contra! bad
    have := large i (fun j => bad j (mem_univ _))
    have d := fewBuds h.ht (by omega) s {i,r}
    rw [sum_pair ne] at d
    simp [ne] at d;omega
  have pv : Pivot T r {r} univ :=
    ⟨⟨by simp,by simp⟩,right,by simp,by simp⟩
  obtain ⟨tr,sz⟩ := pairInfo h.c h.tr h.o 0
  have := h.sz
  have l := card_le_card (SumnerCut.outLeaves_subset (D := flip T.Adj) (S := {r}))
  rw [card_singleton] at l
  have d : SumnerCut.outLeaves T.Adj univ = ends T := by
    ext i;simp [SumnerCut.outLeaves,ends]
  exact h.bad (double (a := 1) (b := 2*k-3) h.ht tr pv (by omega) (by omega)
    (by omega) (by rw [card_singleton];omega) (by rw [d,card_univ,Fintype.card_fin];omega))

theorem reverseFloor [keyTour : Fact TournamentInput] (h : Nine D T U C) (leaf : Bundle T {z} p false) :
    5 ≤ (top D C U).card ∨ 3 ≤ (full D C U).card := by
  let D' := turned D false
  let T' := turned T false
  let C' (i : Fin 5) := C (-i)
  have ht : IsOrientedTree T' :=
    ⟨turnedAsym h.ht.1 false,by unfold T';rw [sameShadow];exact h.ht.2⟩
  have e : Bundle T' {z} p true :=
    ⟨leaf.ne,leaf.root,by unfold T';rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  have o := turnedAsym h.o false
  have tr : Tour D'.Adj U := reverseTour h.tr false
  have r : Ring D' U C' := by
    refine ⟨fun _ _ n => neg_injective (h.c.inj n),fun _ => h.c.out _,?_,
      fun _ n _ => (h.c.join _ n _).symm⟩
    intro i
    change D.Adj (C (-(i+1))) (C (-i))
    simpa only [show -(i+1)+1 = -i from (show ∀ i : Fin 5, -(i+1)+1 = -i by decide) i]
      using h.c.arc (-(i+1))
  have bad : ¬ContainsSubdigraph D' T' := by
    rintro ⟨g,m,t⟩
    exact h.bad ⟨g,m,fun i j => t j i⟩
  have sz := h.sz
  have num := topCount D C U
  have topEq (u) (m : u ∈ U) : down D' C' u + down D C u = 5 := by
    let H := univ.filter (fun i => ¬D.Adj u (C i))
    have eq : sites D' C' u = H.image Neg.neg := by
      ext i
      rw [memSites,mem_image]
      change D.Adj (C (-i)) u ↔ _
      constructor
      · intro n
        exact ⟨-i,mem_filter.mpr ⟨mem_univ _,h.o _ _ n⟩,neg_neg i⟩
      rintro ⟨j,a,rfl⟩
      rw [neg_neg];exact (h.c.join _ m j).resolve_left (mem_filter.mp a).2
    rw [← siteCard,eq,card_image_of_injective _ neg_injective,add_comm]
    simpa [H,down] using card_filter_add_card_filter_not (s := univ) (fun i => D.Adj u (C i))
  have q : top D C U = zeroes D' C' U ∪ low D' C' U := by
    ext u
    by_cases m : u ∈ U
    · have := topEq u m
      simp [top,zeroes,low,m];omega
    simp [top,zeroes,low,m]
  have dis : Disjoint (zeroes D' C' U) (low D' C' U) := Finset.disjoint_left.mpr
    (fun u a b => (ne_of_gt (mem_filter.mp b).2.1) (mem_filter.mp a).2)
  rw [q,card_union_of_disjoint dis] at num
  have small (w : Digraph V) (B : Fin 5 → V) (A : Digraph (Fin k))
      (t : IsOrientedTree A) (o : ∀ u v, w.Adj u v → ¬w.Adj v u)
      (b : ¬ContainsSubdigraph w A) (l : Bundle A {z} p true)
      (c : Ring w U B) (tr : Tour w.Adj U) :
      3 ≤ (zeroes w B U).card ∨ 5 ≤ (zeroes w B U).card + (low w B U).card := by
    have := lowFloor t o b l h.hk c tr sz
    omega
  have one := small D' C' T' ht o bad e r tr

  have z : zeroes D' C' U = full D C U := by
    ext u
    by_cases m : u ∈ U
    · have := topEq u m
      simp [zeroes,full,m];omega
    simp [zeroes,full,m]
  rw [q,card_union_of_disjoint dis,z];rw [z] at one
  omega

theorem directTurn [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : K.card = 3) (tree : K.card ≤ (arrows T K K).card + 1)
    (sp : Split T (univ \ K)) (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  by_cases big : 8 ≤ k
  · exact extraTurn h big s n tree sp d
  have sz := h.sz
  have price := h.price
  by_cases t : 4 ≤ (top D C U).card
  · obtain ⟨X,sub,x,c⟩ := chooseStock D C U t (t := 4) (by omega)
    have xu := sub.trans (show top D C U ⊆ U from filter_subset _ _)
    obtain ⟨g,q⟩ := save h.ht (restrictTour h.tr xu) sp (by omega) (by omega)
    obtain ⟨i,p,w⟩ := easyTurn h tree d sub c q (by omega)
    obtain ⟨u,m⟩ := card_pos.mp (show 0 < (afford D C U i \ X).card by omega)
    obtain ⟨l,b⟩ := mem_sdiff.mp m
    exact ⟨_,xu,g,q,i,p,u,(mem_sdiff.mp (mem_filter.mp l).1).1,b,(mem_filter.mp l).2⟩
  obtain ⟨z,p,l⟩ := opposite h s
  have := reverseFloor h l
  have eq : full D C U = top D C U := eq_of_subset_of_card_le (by
    intro i m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,by omega⟩) (by omega)
  have t3 : 3 ≤ (top D C U).card := by rw [← eq];omega
  have c := topCount D C U
  have := (facts h).2.1
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < (low D C U).card by omega)
  obtain ⟨a,b,e⟩ := mem_filter.mp m
  let X := insert u (top D C U)
  have nu : u ∉ top D C U := fun n => by have := (mem_filter.mp n).2;omega
  have xu : X ⊆ U := insert_subset a (filter_subset _ _)
  have cx : X.card = (top D C U).card+1 := card_insert_of_notMem nu
  obtain ⟨g,q⟩ := save h.ht (restrictTour h.tr xu) sp (by omega) (by omega)
  have cost : (∑ i, (X.filter (fun y => ¬D.Adj y (C i))).card) ≤ 4 := by
    have ef (i) : X.filter (fun y => ¬D.Adj y (C i)) =
        if D.Adj u (C i) then ∅ else {u} := by
      ext y
      have d : y ∈ top D C U → D.Adj y (C i) := fun t => siteFull (eq.symm ▸ t) _
      simp only [X,mem_filter,mem_insert];split <;> simp <;> grind
    simp_rw [ef]
    have f := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
      (fun i => D.Adj u (C i))
    rw [card_univ,Fintype.card_fin] at f
    unfold down at b
    have g (i : Fin 5) : (if D.Adj u (C i) then ∅ else ({u} : Finset V)).card =
        if ¬D.Adj u (C i) then 1 else 0 := by by_cases t : D.Adj u (C i) <;> simp [t]
    simp_rw [g]
    rw [← card_filter];omega
  have y := acyclic h.ht (A := K) (E := arrows T K K)
    (card_pos.mp (by omega)) (fun _ _ => (memArrow ..).mp)
  have r := shifts (C := C) q (singleHit h.ht (Subset.refl K) (by omega)) d
  obtain ⟨i,y⟩ := card_pos.mp (show 0 < (univ.filter (Fits D T C K K g d)).card by omega)
  have := affordAll h i
  obtain ⟨w,n,e⟩ := exists_mem_ne (show 1 < (afford D C U i).card by omega) u
  obtain ⟨l,f⟩ := mem_filter.mp n
  obtain ⟨l,t⟩ := mem_sdiff.mp l
  exact ⟨_,xu,g,q,i,(mem_filter.mp y).2,w,l,fun a => (mem_insert.mp a).elim e t,f⟩

theorem turns [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : K.card = 3) (cnt : 2 ≤ (arrows T K K).card)
    (d : Fin k → Fin 5) (sink : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u := by
  by_cases sp : Split T (univ \ K)
  · exact directTurn h hk s n (by omega) sp d
  exact tightThree h (by omega) (.inl s) n (by omega) sink sp d

theorem armStock [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : 4 ≤ K.card) (m : K.card ≤ 5)
    (tree : K.card ≤ (arrows T K K).card + 1)
    (d : Fin k → Fin 5) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ 2 ≤ (afford D C U i \ X).card := by
  have cnt := topCount D C U
  have ord := (facts h).2.2.1
  have size := h.sz
  have b := h.price
  by_cases r : K.card = 4 ∧ ¬Split T (univ \ K)
  · obtain ⟨X,sub,x,y,p⟩ := widen h hk s
    obtain ⟨g,q⟩ := kernel h.ht (restrictTour h.tr sub)
      (card_pos.mp (by omega)) (S := K) (by omega) (by omega)
    let A := univ \ K
    have a : A.Nonempty := card_pos.mp (by simp [A,card_sdiff_of_subset];omega)
    have t := touch h.ht (show Disjoint A K from sdiff_disjoint) a (cutCount r.2 a) tree
    obtain ⟨i,v⟩ := shiftOne d q t (U := U) (C := C)
      (fun _ n l => (l (mem_sdiff.mpr ⟨mem_univ _,n⟩)).elim)
      (fun j m _ _ _ => y _ (q.loc j (mem_sdiff.mp m).2))
    exact ⟨X,sub,_,q,i,v,p i⟩
  obtain ⟨X,sub,x,w⟩ := chooseStock D C U (a := 2*k-11) (t := 3) (by omega) (by omega)
  have xu := sub.trans (show top D C U ⊆ U from filter_subset _ _)
  obtain ⟨g,q⟩ : ∃ g, Core D T (↑K) X g := by
    by_cases f : K.card = 4
    · exact save h.ht (restrictTour h.tr xu) (of_not_not (fun e => r ⟨f,e⟩)) (by omega) (by omega)
    exact kernel h.ht (restrictTour h.tr xu) (card_pos.mp (by omega)) (by omega) (by omega)
  exact ⟨X,xu,g,q,easyTurn h tree d sub (by omega) q (by omega)⟩
theorem straight [keyTour : Fact TournamentInput] {x a b : Fin k} (h : Nine D T U C) (hk : 7 ≤ k)
    (s : (ends T).card ≤ 2) (e : Sole T x a) (p : Sole T a b) (l : b ∈ ends T) : False := by
  have xa := (shadow h.ht e.1).ne
  have ab := (shadow h.ht p.1).ne
  have xb : x ≠ b := fun m => notEnd e.1 (m.symm ▸ l)
  let K : Finset (Fin k) := {x,a,b}
  have cnt : 2 ≤ (arrows T K K).card := by
    have q : ({(x,a),(a,b)} : Finset (Fin k × Fin k)) ⊆ arrows T K K :=
      insert_subset ((memArrow ..).mpr ⟨by simp [K],by simp [K],e.1⟩)
      (singleton_subset_iff.mpr ((memArrow ..).mpr ⟨by simp [K],by simp [K],p.1⟩))
    simpa [xa] using card_le_card q
  let d (j : Fin k) : Fin 5 := if j = x then 0 else if j = a then 1 else 1+1
  have stop (u) (m : u ∈ K) (y) (t : T.Adj u y) : y ∈ K := by
    simp only [K,mem_insert,mem_singleton] at m ⊢
    rcases m with rfl|rfl|rfl
    · exact Or.inr (Or.inl (e.2 _ t))
    · exact Or.inr (Or.inr (p.2 _ t))
    exact (notEnd t l).elim
  
  
  obtain ⟨X,sub,g,q,i,v,_⟩ := turns h hk s (by simp [K,xa,ab,xb]) cnt d stop
  let f j := C (i+d j)
  have xi : f x = C i := by simp [f,d]
  have ai : f a = C (i+1) := by simp [f,d,xa.symm]
  have bi : f b = C (i+1+1) := by simp [f,d,xb.symm,ab.symm,add_assoc]
  have ne := distinctSites i
  apply h.bad
  apply patch q (f := f) (Y := univ) _ (fun _ _ n => h.c.out _ (sub n)) stop v
  · refine ⟨?_,fun _ _ => mem_univ _,?_⟩
    · intro u m y n eq
      simp only [K,mem_coe,mem_insert,mem_singleton] at m n
      rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;>
        simp only [xi,ai,bi,h.c.inj.eq_iff] at eq <;> grind
    intro u m y _ t
    simp only [K,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · rw [e.2 _ t,xi,ai];exact h.c.arc _
    · rw [p.2 _ t,ai,bi];exact h.c.arc _
    exact (notEnd t l).elim
theorem turnArms [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (n : 3 ≤ K.card) (m : K.card ≤ 5)
    (tree : K.card ≤ (arrows T K K).card + 1)
    (d : Fin k → Fin 5) (stop : ∀ i ∈ K, ∀ j, T.Adj i j → j ∈ K) :
    ∃ X ⊆ U, ∃ g, Core D T (↑K) X g ∧
    ∃ i, Fits D T C K K g d i ∧ ∃ u ∈ U, u ∉ X ∧ D.Adj (C i) u ∧
      (4 ≤ K.card → ∃ v ∈ U, v ∉ X ∧ D.Adj u v) := by
  by_cases p : K.card = 3
  · obtain ⟨X,sub,g,q,i,z,u,l,a,b⟩ := turns h hk s p (by omega) d stop
    exact ⟨_,sub,_,q,i,z,u,l,a,b,by omega⟩

  obtain ⟨X,sub,f,q,i,z,g⟩ := armStock h hk s (by omega) m tree d
  obtain ⟨u,l,v,a,ne⟩ := one_lt_card.mp g
  have keep (w) (m : w ∈ afford D C U i \ X) : w ∈ U ∧ w ∉ X ∧ D.Adj (C i) w := by
    obtain ⟨p,n⟩ := mem_sdiff.mp m
    obtain ⟨a,b⟩ := mem_filter.mp p
    exact ⟨(mem_sdiff.mp a).1,n,b⟩
  obtain ⟨u1,u2,u3⟩ := keep u l
  obtain ⟨v1,v2,v3⟩ := keep v a
  refine ⟨_,sub,_,q,i,z,?_⟩
  rcases h.tr.2 _ u1 _ v1 ne with t|t
  · exact ⟨u,u1,u2,u3,fun _ => ⟨v,v1,v2,t⟩⟩
  exact ⟨v,v1,v2,v3,fun _ => ⟨u,u1,u2,t⟩⟩

theorem forkShape [keyTour : Fact TournamentInput] {x a b c : Fin k} (h : Nine D T U C) (hk : 7 ≤ k)
    (s : (ends T).card ≤ 2)
    (left : Arm T a b) (right : Arm T c z)
    (xa : T.Adj x a) (xc : T.Adj x c)
    (only : ∀ y, T.Adj x y → y = a ∨ y = c)
    (ne : a ≠ c) (yz : b ≠ z) (az : a ≠ z) (bc : b ≠ c)
    (pc : ∀ y, T.Adj y c → y = x)
    (pz : ∀ y, T.Adj y z → y = x ∨ y = c) : False := by
  have x1 := (shadow h.ht xa).ne
  have x2 := (shadow h.ht xc).ne
  have x3 : x ≠ b := fun y => notEnd xa (y.symm ▸ left.1)
  have x4 : x ≠ z := fun y => notEnd xa (y.symm ▸ right.1)
  let K : Finset (Fin k) := {x,a,b,c,z}
  have cnt : K.card = 3 + (if a = b then 0 else 1) + (if c = z then 0 else 1) := by
    by_cases l : a = b <;> by_cases r : c = z <;>
      simp [K,l,r,x1,x2,x3,x4,ne,yz,az,bc]
  have conn : K.card ≤ (arrows T K K).card + 1 := by
    have one (j l) (e : T.Adj j l) (m : l ∈ K) : 1 ≤ (K.filter (T.Adj j)).card :=
      card_pos.mpr ⟨l,mem_filter.mpr ⟨m,e⟩⟩
    have start : 2 ≤ (K.filter (T.Adj x)).card := by
      have sub : ({a,c} : Finset (Fin k)) ⊆ K.filter (T.Adj x) :=
        insert_subset (mem_filter.mpr ⟨by simp [K],xa⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [K],xc⟩))
      simpa [ne] using card_le_card sub
    have oneA : (if a = b then 0 else 1) ≤ (K.filter (T.Adj a)).card := by
      split
      · omega
      next n => exact one _ b (left.2.resolve_left n).1 (by simp [K])
    have oneC : (if c = z then 0 else 1) ≤ (K.filter (T.Adj c)).card := by
      split
      · omega
      next n => exact one _ z (right.2.resolve_left n).1 (by simp [K])
    have sub : ({x,a,c} : Finset (Fin k)) ⊆ K := by simp [K]
    have l := sum_le_sum_of_subset_of_nonneg (f := fun j => (K.filter (T.Adj j)).card)
      sub (fun i _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [x1,x2]),sum_pair ne] at l
    rw [arrowRows];omega
  have stop (j) (m : j ∈ K) (l) (e : T.Adj j l) : l ∈ K := by
    simp only [K,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · rcases only l e with rfl|rfl <;> simp [K]
    · have n : j ≠ b := fun y => notEnd e (y.symm ▸ left.1)
      rw [(left.2.resolve_left n).2 _ e];simp [K]
    · exact (notEnd e left.1).elim
    · have n : j ≠ z := fun y => notEnd e (y.symm ▸ right.1)
      rw [(right.2.resolve_left n).2 _ e];simp [K]
    exact (notEnd e right.1).elim
  let d (j : Fin k) : Fin 5 := if j = x then 0 else if j = a then 1 else 1+1
  obtain ⟨X,sub,g,q,i,v,u,hu,un,e,r⟩ :=
    turnArms h hk s (by omega) (by split_ifs at cnt <;> omega) conn d stop
  obtain ⟨t,ht,tn,f⟩ : ∃ t ∈ U, t ∉ X ∧ (c ≠ z → D.Adj u t) := by
    by_cases l : c = z
    · exact ⟨u,hu,un,fun n => (n l).elim⟩
    obtain ⟨t,b,w,g⟩ := r (by rw [if_neg l] at cnt;omega)
    exact ⟨t,b,w,fun _ => g⟩
  let F j := if j = c then u else if j = z then t else C (i+d j)
  have xi : F x = C i := by simp [F,d,x2,x4]
  have ai : F a = C (i+1) := by simp [F,d,x1.symm,ne,az]
  have bi (n : a ≠ b) : F b = C (i+1+1) := by simp [F,d,n.symm,x3.symm,bc,yz,add_assoc]
  have ci : F c = u := by simp [F]
  have zi (n : c ≠ z) : F z = t := by simp [F,n.symm]
  have shape (j) (m : j ∈ K) (l) (a' : T.Adj j l) :
      l ∈ K ∧ D.Adj (F j) (F l) := by
    simp only [K,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · rcases only l a' with rfl|rfl
      · rw [xi,ai];exact ⟨by simp [K],h.c.arc _⟩
      rw [xi,ci];exact ⟨by simp [K],e⟩
    · have n : j ≠ b := fun l => notEnd a' (l.symm ▸ left.1)
      rw [(left.2.resolve_left n).2 _ a',ai,bi n];exact ⟨by simp [K],h.c.arc _⟩
    · exact (notEnd a' left.1).elim
    · have n : j ≠ z := fun l => notEnd a' (l.symm ▸ right.1)
      rw [(right.2.resolve_left n).2 _ a',ci,zi n];exact ⟨by simp [K],f n⟩
    exact (notEnd a' right.1).elim
  have outside (j) : F j ∉ X := by
    unfold F;split_ifs <;> first | exact un | exact tn | exact fun m => h.c.out _ (sub m)
  apply h.bad
  refine patch q (f := F) (Y := univ)
    ⟨?_,fun _ _ => mem_univ _,fun j m l _ y => (shape j m l y).2⟩
    (fun j _ => outside j) (fun j m l y => (shape j m l y).1) ?_
  · have clear (j) (b : j ∈ U) (l) : C l ≠ j := fun w => h.c.out l (w.symm ▸ b)
    have cu := clear u hu
    have ct := clear t ht
    have ut (n : c ≠ z) : u ≠ t := fun e => h.o _ _ (f n) (by simpa [e] using f n)
    have inj := h.c.inj
    have sites := distinctSites i
    intro j m l n eq
    simp only [K,mem_coe,mem_insert,mem_singleton] at m n
    by_cases b1 : a = b <;> by_cases b2 : c = z <;> grind
  intro y m l n a'
  have no : y ≠ x ∧ y ≠ c := by simp [K] at m;tauto
  have lc : l ≠ c := fun d => no.1 (pc y (d ▸ a'))
  have lz : l ≠ z := fun d => (pz y (d ▸ a')).elim no.1 no.2
  simp only [F,if_neg lc,if_neg lz]
  exact v _ m _ n a'


theorem armShort [keyTour : Fact TournamentInput] {x a : Fin k} (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2)
    (xa : T.Adj x a) (only : ∀ j ≠ x, ∀ v, T.Adj j v → Sole T j v) :
    ∃ b, Arm T a b := by
  by_cases g : a ∈ ends T
  · exact ⟨a,g,Or.inl rfl⟩
  obtain ⟨b,ab⟩ := memEnd g
  have u := only a (shadow h.ht xa).ne.symm b ab
  refine ⟨b,?_,Or.inr u⟩
  by_contra f
  let A := insert x (univ.filter (fun i => ∃ j ∉ ends T, T.Adj i j))
  obtain ⟨j,m,no⟩ := last h.ht (show A.Nonempty from insert_nonempty ..)
  by_cases eq : j = x
  · subst j
    exact no _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,b,f,ab⟩)) xa
  obtain ⟨v,vn,e⟩ := (mem_filter.mp ((mem_insert.mp m).resolve_left eq)).2
  have n : v ≠ x := fun t => no _ (mem_insert.mpr (Or.inl t)) e
  obtain ⟨r,p⟩ := memEnd vn
  have t : r ∈ ends T := by
    by_contra y
    exact no _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,r,y,p⟩)) e
  exact straight h hk s (only j eq _ e) (only v n _ p) t

theorem few [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : 7 ≤ k) (s : (ends T).card ≤ 2) : False := by
  obtain ⟨z,p,leaf⟩ := h.leaf
  have e : T.Adj p z := leaf.sense _ rfl
  have only (j) (a : T.Adj j z) : j = p := (leaf.leaf _ rfl _).mp (shadow h.ht a).symm
  have endz : z ∈ ends T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j b
    obtain rfl := (leaf.leaf _ rfl _).mp (shadow h.ht b)
    exact h.ht.1 _ _ b e
  by_cases sp : Sole T p z
  · obtain ⟨x,xp⟩ := separate h.ht (by omega) p z sp leaf
    obtain ⟨a,xa,n⟩ : ∃ a, T.Adj x a ∧ a ≠ p := by
      by_contra! r
      exact straight h hk s ⟨xp,r⟩ sp endz
    obtain ⟨shape,one⟩ := buds h.ht (by omega) s xa xp n
    obtain ⟨b,arm⟩ := armShort h hk s xa one
    have az : a ≠ z := fun r => (shadow h.ht xp).ne (only _ (r ▸ xa))
    have bz : b ≠ z := by
      rintro rfl
      exact n (only _ (arm.2.resolve_left az).1)
    have bp : b ≠ p := fun y => notEnd e (y ▸ arm.1)
    have pc (j) (t : T.Adj j p) : j = x := by
      by_contra r
      exact straight h hk s (one _ r _ t) sp endz
    exact forkShape h hk s arm ⟨endz,Or.inr sp⟩ xa xp shape n bz az bp pc
      (fun y t => Or.inr (only _ t))
  obtain ⟨a,xa,n⟩ : ∃ a, T.Adj p a ∧ a ≠ z := by
    by_contra! r
    exact sp ⟨e,r⟩
  obtain ⟨shape,one⟩ := buds h.ht (by omega) s xa e n
  obtain ⟨b,arm⟩ := armShort h hk s xa one
  have bz : b ≠ z := by
    rintro rfl
    exact (shadow h.ht xa).ne.symm (only _ (arm.2.resolve_left n).1)
  exact forkShape h hk s arm ⟨endz,Or.inl rfl⟩ xa e shape n bz n bz only
    (fun y t => Or.inl (only _ t))


theorem twoCenters {x y : Fin k} {u v : V}
    (h : Nine D T U C) (pair : univ \ ends T = {x,y}) (xy : x ≠ y)
    (uv : u ≠ v) (arc : T.Adj y x → D.Adj v u) (rev : ¬T.Adj x y)
    (Hi Lo : Finset V)
    (hi : ∀ w ∈ Hi, w ∉ ({u,v} : Finset V) ∧ D.Adj u w)
    (lo : ∀ w ∈ Lo, w ∉ ({u,v} : Finset V) ∧ D.Adj v w)
    (hc : (ends T).card ≤ Hi.card)
    (lc : ((ends T).filter (T.Adj y)).card ≤ Lo.card)
    (common : (∀ w, T.Adj y w → ¬T.Adj x w) ∨ ∃ w ∈ Hi, w ∈ Lo) : False := by
  let f (j : Fin k) := if j = x then u else v
  have where' (j) (m : j ∉ ends T) : j = x ∨ j = y := by
    have := mem_sdiff.mpr (show j ∈ univ ∧ j ∉ ends T from ⟨mem_univ _,m⟩)
    simpa [pair] using this
  have q : Core D T (↑(ends T)) {u,v} f := by
    refine ⟨?_,fun i _ => by unfold f;split <;> simp,?_⟩
    · intro i a j b g
      unfold f at g
      have := where' i a
      have := where' j b
      split_ifs at g <;> grind
    intro i a j b e
    have l := (shadow h.ht e).ne
    rcases where' i a with rfl|rfl <;> rcases where' j b with rfl|rfl
    · contradiction
    · contradiction
    · simpa [f,xy.symm] using arc e
    contradiction
  let L := (↑(ends T) : Set (Fin k))
  let F := BurrP1.free D T L f
  have add (j : ↥L) (w : V) (n : w ∉ ({u,v} : Finset V))
      (a : T.Adj x j → D.Adj u w) (b : T.Adj y j → D.Adj v w) : w ∈ F j := by
    simp only [F,BurrP1.free,mem_filter,mem_univ,true_and]
    refine ⟨?_,?_⟩
    · rintro ⟨i,m,rfl⟩;exact n (q.loc _ m)
    intro i m
    refine ⟨fun e => (notEnd e j.property).elim,?_⟩
    rcases where' i m with rfl|rfl
    · simpa [f] using a
    simpa [f,xy.symm] using b
  apply h.bad
  suffices ∀ S : Finset ↥L, S.card ≤ (S.biUnion F).card by
    obtain ⟨a,b,c,_⟩ := (BurrP1.extend_iff_hall D T L f
      (fun _ m _ _ e => notEnd e m) q.inj q.arcs).mpr this
    exact ⟨a,b,c⟩
  intro S
  by_cases all : ∀ i ∈ S, T.Adj y i.val
  · have size : S.card ≤ Lo.card := le_trans (card_le_card_of_injOn Subtype.val
      (fun i m => mem_filter.mpr ⟨i.property,all i m⟩) Subtype.val_injective.injOn) lc
    by_cases z : ∃ i ∈ S, ¬T.Adj x i.val
    · obtain ⟨i,m,n⟩ := z
      apply size.trans
      apply card_le_card
      intro w b
      exact mem_biUnion.mpr ⟨i,m,add i w (lo w b).1 (fun e => (n e).elim) (fun _ => (lo w b).2)⟩
    push Not at z
    have cnt : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro i a j b
      apply Subtype.ext
      by_contra ne
      let K := ({x,y,i.val,j.val} : Finset (Fin k))
      have four : K.card ≤ 4 := by
        have := card_insert_le x ({y,i.val,j.val} : Finset (Fin k))
        have := card_insert_le y ({i.val,j.val} : Finset (Fin k))
        have := card_insert_le i.val ({j.val} : Finset (Fin k))
        unfold K;rw [card_singleton] at this;omega
      have up := acyclic h.ht (A := K) (E := arrows T K K) (insert_nonempty ..)
        (fun _ _ => (memArrow ..).mp)
      have sub : ({(x,i.val),(x,j.val),(y,i.val),(y,j.val)} : Finset (Fin k × Fin k)) ⊆ arrows T K K := by
        intro r q
        simp only [mem_insert,mem_singleton] at q
        rcases q with rfl|rfl|rfl|rfl <;> rw [memArrow] <;> simp only [K,mem_insert,mem_singleton] <;> grind
      have low := card_le_card sub
      simp [ne,xy] at low
      omega
    rcases S.eq_empty_or_nonempty with t|⟨i,m⟩
    · simp [t]
    apply cnt.trans
    rcases common with n|⟨w,a,b⟩
    · exact (n _ (all i m) (z i m)).elim
    exact card_pos.mpr ⟨w,mem_biUnion.mpr ⟨i,m,add i w (lo _ b).1
      (fun _ => (hi _ a).2) (fun _ => (lo _ b).2)⟩⟩
  push Not at all
  obtain ⟨i,m,n⟩ := all
  have size : S.card ≤ (ends T).card := by
    exact card_le_card_of_injOn Subtype.val (fun i _ => i.property) Subtype.val_injective.injOn
  apply (size.trans hc).trans
  apply card_le_card
  intro w b
  exact mem_biUnion.mpr ⟨i,m,add i w (hi _ b).1 (fun _ => (hi _ b).2) (fun e => (n e).elim)⟩


theorem highU [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) :
    ∃ u ∈ U, 4 ≤ (room D u).card := by
  have sub := (facts h).1
  have w := h.sz
  have a := sum_le_sum (s := U) (fun v _ => (show defects D C v ≤ down D C v from min_le_left ..))
  unfold bill at sub
  obtain ⟨u,m,d⟩ := manyOutside h (Subset.refl U) (t := 4)
    (by rw [w,hk];omega)
  have b : Disjoint (U.filter (D.Adj u)) ((sites D C u).image C) := Finset.disjoint_left.mpr (by
    intro v q n
    obtain ⟨i,_,rfl⟩ := mem_image.mp n
    exact h.c.out _ (mem_filter.mp q).1)
  have r : U.filter (D.Adj u) ∪ (sites D C u).image C ⊆ room D u := by
    intro v q
    rw [memRoom]
    rcases mem_union.mp q with x|x
    · exact (mem_filter.mp x).2
    obtain ⟨i,t,rfl⟩ := mem_image.mp x
    exact (memSites ..).mp t
  have cnt := card_le_card r
  rw [card_union_of_disjoint b,card_image_of_injective _ h.c.inj,siteCard] at cnt
  exact ⟨u,m,d.trans cnt⟩

theorem highSite [keyTour : Fact TournamentInput] (h : Nine D T U C) (i : Fin 5) : 4 ≤ (room D (C i)).card := by
  have n : C (i+1) ∉ afford D C U i :=
    fun m => h.c.out _ (mem_sdiff.mp (mem_filter.mp m).1).1
  have sub : insert (C (i+1)) (afford D C U i) ⊆ room D (C i) :=
    insert_subset ((memRoom ..).mpr (h.c.arc _))
      (fun _ m => (memRoom ..).mpr (mem_filter.mp m).2)
  have := card_le_card sub
  rw [card_insert_of_notMem n] at this
  have := affordAll h i
  omega

theorem sixPair [keyTour : Fact TournamentInput] {x y : Fin k} (h : Nine D T U C) (s : (ends T).card = 4)
    (pair : univ \ ends T = {x,y}) (xy : x ≠ y) (rev : ¬T.Adj x y)
    (low : ((ends T).filter (T.Adj y)).card ≤ 3) : False := by
  let Hi := room D (C 1)
  let Lo := (room D (C 0)).erase (C 1)
  have n : C 1 ≠ C 0 := h.c.inj.ne (by decide)
  have e : D.Adj (C 0) (C 1) := h.c.arc 0
  apply twoCenters h pair xy n (fun _ => e) rev Hi Lo
  · intro v m
    have t := (memRoom ..).mp m
    refine ⟨?_,t⟩
    intro a
    rcases mem_insert.mp a with rfl|b
    · exact h.o _ _ t t
    obtain rfl := mem_singleton.mp b
    exact h.o _ _ e t
  · intro v m
    obtain ⟨a,b⟩ := mem_erase.mp m
    have t := (memRoom ..).mp b
    refine ⟨fun l => (mem_insert.mp l).elim a ?_,t⟩
    intro j
    obtain rfl := mem_singleton.mp j
    exact h.o _ _ t t
  · exact s.le.trans (highSite h 1)
  · have := highSite h 0
    have := pred_card_le_card_erase (s := room D (C 0)) (a := C 1)
    unfold Lo;omega
  apply Or.inr
  obtain ⟨z,p,leaf⟩ := h.leaf
  have t := pairFloor h.ht h.o h.bad leaf h.hk h.c h.tr h.sz 2
  have pick : ∃ u ∈ U, ¬D.Adj u (C 1) ∧ ¬D.Adj u (C 0) := by
    by_cases w : (zeroes D C U).Nonempty
    · obtain ⟨u,m⟩ := w
      obtain ⟨l,g⟩ := mem_filter.mp m
      have no (i) : ¬D.Adj u (C i) := fun a =>
        (ne_of_gt (card_pos.mpr (show (sites D C u).Nonempty from ⟨i,(memSites ..).mpr a⟩))) g
      exact ⟨u,l,no _,no _⟩
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp w)
    obtain ⟨u,m⟩ := card_pos.mp (by omega : 0 < (cov D C U 2).card)
    obtain ⟨l,g⟩ := mem_filter.mp m
    have no (i) (ne : i ∉ ({2,2+1} : Finset (Fin 5))) : ¬D.Adj u (C i) :=
      fun a => ne (g ((memSites ..).mpr a))
    exact ⟨u,(mem_filter.mp l).1,no _ (by decide),no _ (by decide)⟩
  obtain ⟨u,a,b,c⟩ := pick
  exact ⟨u,(memRoom ..).mpr ((h.c.join _ a 1).resolve_left b),
    mem_erase.mpr ⟨fun f => h.c.out 1 (f ▸ a),(memRoom ..).mpr ((h.c.join _ a 0).resolve_left c)⟩⟩

theorem sixFour [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) (s : (ends T).card = 4) : False := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp (show (univ \ ends T).card = 2 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s,hk])
  have bound (a b) (ab : T.Adj a b) (zero : b ∉ ends T) : ((ends T).filter (T.Adj a)).card ≤ 3 := by
    have z := originBound h.ht (by omega) Function.injective_id {a} (arrows T {a} univ)
      (fun i j m => ⟨((memArrow ..).mp m).2.2,((memArrow ..).mp m).1⟩)
    rw [arrowRows,sum_singleton,card_singleton] at z
    have sub : insert b ((ends T).filter (T.Adj a)) ⊆ kids T a :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ab⟩) (filter_subset_filter _ (subset_univ _))
    have := card_le_card sub
    rw [card_insert_of_notMem (fun m => zero (mem_filter.mp m).1)] at this
    unfold kids at this;omega
  have y' : y ∉ ends T := (mem_sdiff.mp (show y ∈ univ \ ends T by rw [e];simp)).2
  have x' : x ∉ ends T := (mem_sdiff.mp (show x ∈ univ \ ends T by rw [e];simp)).2
  by_cases a : T.Adj x y
  · exact sixPair h s (e.trans (pair_comm ..)) n.symm (h.ht.1 _ _ a) (bound _ _ a y')
  by_cases b : T.Adj y x
  · exact sixPair h s e n a (bound _ _ b x')
  have z := allArrows h.ht (by omega)
  have r : (arrows T {x,y} (ends T)).card ≤ (arrows T univ univ).card := by
    apply card_le_card
    rintro ⟨i,j⟩ l
    exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,((memArrow ..).mp l).2.2⟩
  rw [arrowRows,sum_pair n] at r
  by_cases t : ((ends T).filter (T.Adj y)).card ≤ 3
  · exact sixPair h s e n a t
  exact sixPair h s (e.trans (pair_comm ..)) n.symm b (by omega)


theorem transitive [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) :
    ∃ u v w, D.Adj u v ∧ D.Adj v w ∧ D.Adj u w ∧
      4 ≤ (room D u).card ∧ 4 ≤ (room D v).card ∧ 4 ≤ (room D w).card := by
  obtain ⟨u,m,z⟩ := highU h hk
  by_cases b : ∃ i, D.Adj u (C i) ∧ D.Adj u (C (i+1))
  · obtain ⟨i,p,q⟩ := b
    exact ⟨_,_,_,p,h.c.arc _,q,z,highSite h i,highSite h _⟩
  by_cases r : ∃ i, D.Adj (C i) u ∧ D.Adj (C (i+1)) u
  · obtain ⟨i,p,q⟩ := r
    exact ⟨_,_,_,h.c.arc _,q,p,highSite h i,highSite h _,z⟩
  push Not at b r
  have opp (i : Fin 5) : D.Adj u (C (i+1)) ↔ ¬D.Adj u (C i) :=
    ⟨fun t g => b _ g t,fun n => (h.c.join _ m _).resolve_right (r _ ((h.c.join _ m _).resolve_left n))⟩
  have w := opp 0
  have a := opp 1
  have t := opp 2
  have p := opp 3
  have q := opp 4
  change D.Adj u (C 1) ↔ _ at w
  change D.Adj u (C 2) ↔ _ at a
  change D.Adj u (C 3) ↔ _ at t
  change D.Adj u (C 4) ↔ _ at p
  change D.Adj u (C 0) ↔ _ at q
  tauto

theorem sixTriple [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) (s : (ends T).card = 3)
    (easy : ∀ j ∈ ends T, (preds T j).card ≤ 1) : False := by
  obtain ⟨a,fam⟩ := sinkFamily h.ht (by omega) easy
  obtain ⟨u,v,w,uv,vw,uw,du,dv,dw⟩ := transitive h hk
  have ne {x y} (e : D.Adj x y) : x ≠ y := by rintro rfl;exact h.o _ _ e e
  have n1 := ne uv
  have n2 := ne uw
  have n3 := ne vw
  obtain ⟨x,y,z,eq,xy,xz,yz,no,back,rev⟩ := tripleOrder h.ht
    (show (univ \ ends T).card = 3 by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s,hk])
  let f (i) := if i = x then u else if i = y then v else w
  have fx : f x = u := by simp [f]
  have fy : f y = v := by simp [f,xy.symm]
  have fz : f z = w := by simp [f,xz.symm,yz.symm]
  have where' (i) (m : i ∉ ends T) : i = x ∨ i = y ∨ i = z := by
    have e := mem_sdiff.mpr (show i ∈ univ ∧ i ∉ ends T from ⟨mem_univ _,m⟩)
    simpa [eq] using e
  let X : Finset V := {u,v,w}
  have q : Core D T (↑(ends T)) X f := by
    refine ⟨?_,fun _ _ => by unfold X f;split_ifs <;> simp,?_⟩
    · intro i m j n e
      have := where' i m
      have := where' j n
      grind
    intro i m j n e
    have l := (shadow h.ht e).ne
    have := where' i m
    have := where' j n
    grind
  have cnt : (↑(ends T) : Set (Fin k)).ncard = 3 := (Set.ncard_coe_finset _).trans s
  have big (i) (m : i ∈ X) : 2 ≤ (room D i \ X).card := by
    have p := le_card_sdiff (X.erase i) (room D i)
    have e : room D i \ X.erase i = room D i \ X := by
      ext j; simp [memRoom];have a : ¬D.Adj i i := fun n => h.o _ _ n n
      grind
    rw [e,card_erase_of_mem m,show X.card = 3 by simp [X,n1,n2,n3]] at p
    simp only [X,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> omega
  have good : 3 ≤ (room D v \ X).card ∧ 3 ≤ (room D w \ X).card := by
    have sub : room D v \ {w} ⊆ room D v \ X := by
      intro j m
      obtain ⟨r,l⟩ := mem_sdiff.mp m
      have e := (memRoom ..).mp r
      refine mem_sdiff.mpr ⟨r,?_⟩
      simp only [X,mem_insert]
      rintro (rfl|rfl|a)
      · exact h.o _ _ uv e
      · exact h.o _ _ e e
      exact l a
    have z := card_le_card sub
    have := le_card_sdiff ({w} : Finset V) (room D v)
    rw [card_singleton] at this
    have f : room D w ⊆ room D w \ X := by
      intro j m
      have e := (memRoom ..).mp m
      refine mem_sdiff.mpr ⟨m,?_⟩
      simp only [X,mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact h.o _ _ uw e
      · exact h.o _ _ vw e
      exact h.o _ _ e e
    have := card_le_card f;omega
  have other : ∃ i, a i ≠ x := by
    by_contra! same
    have out : z ∉ ends T := (mem_sdiff.mp (show z ∈ univ \ ends T by rw [eq];simp)).2
    obtain ⟨i,b⟩ := memEnd out
    by_cases l : i ∈ ends T
    · have := (fam.only ⟨i,l⟩ z).mp (shadow h.ht b).symm
      exact xz ((same ⟨i,l⟩).symm.trans this.symm)
    have := where' i l
    have := (shadow h.ht b).ne
    grind
  apply h.bad
  apply oneMore h.ht fam q
  · exact fun i => ⟨room D (f (a i)) \ X,by have := big _ (q.loc _ (fam.parent i));omega,
      fun _ m => ⟨(mem_sdiff.mp m).2,(memRoom ..).mp (mem_sdiff.mp m).1⟩⟩
  obtain ⟨i,t⟩ := other
  refine ⟨i,room D (f (a i)) \ X,?_,fun _ m =>
    ⟨(mem_sdiff.mp m).2,(memRoom ..).mp (mem_sdiff.mp m).1⟩⟩
  rcases (where' _ (fam.parent i)).resolve_left t with a|a
  · rw [cnt,a,fy];exact good.1
  rw [cnt,a,fz];exact good.2


theorem noReverse [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) (leaf : Bundle T {z} p false) :
    False := by
  let D' := turned D false
  let T' := turned T false
  let C' (i : Fin 5) := C (-i)
  have ht : IsOrientedTree T' :=
    ⟨turnedAsym h.ht.1 false,by unfold T';rw [sameShadow];exact h.ht.2⟩
  have e : Bundle T' {z} p true :=
    ⟨leaf.ne,leaf.root,by unfold T';rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  have o := turnedAsym h.o false
  have tr : Tour D'.Adj U := reverseTour h.tr false
  have r : Ring D' U C' := by
    refine ⟨fun _ _ n => neg_injective (h.c.inj n),fun _ => h.c.out _,?_,
      fun _ n _ => (h.c.join _ n _).symm⟩
    intro i
    change D.Adj (C (-(i+1))) (C (-i))
    simpa only [show -(i+1)+1 = -i from (show ∀ i : Fin 5, -(i+1)+1 = -i by decide) i]
      using h.c.arc (-(i+1))
  have bad : ¬ContainsSubdigraph D' T' := by
    rintro ⟨g,m,t⟩
    exact h.bad ⟨g,m,fun i j => t j i⟩
  have sz := h.sz
  have num := topCount D C U
  have topEq (u) (m : u ∈ U) : down D' C' u + down D C u = 5 := by
    let H := univ.filter (fun i => ¬D.Adj u (C i))
    have eq : sites D' C' u = H.image Neg.neg := by
      ext i
      rw [memSites,mem_image]
      change D.Adj (C (-i)) u ↔ _
      constructor
      · intro n
        exact ⟨-i,mem_filter.mpr ⟨mem_univ _,h.o _ _ n⟩,neg_neg i⟩
      rintro ⟨j,a,rfl⟩
      rw [neg_neg];exact (h.c.join _ m j).resolve_left (mem_filter.mp a).2
    rw [← siteCard,eq,card_image_of_injective _ neg_injective,add_comm]
    simpa [H,down] using card_filter_add_card_filter_not (s := univ) (fun i => D.Adj u (C i))
  have q : top D C U = zeroes D' C' U ∪ low D' C' U := by
    ext u
    by_cases m : u ∈ U
    · have := topEq u m
      simp [top,zeroes,low,m];omega
    simp [top,zeroes,low,m]
  have dis : Disjoint (zeroes D' C' U) (low D' C' U) := Finset.disjoint_left.mpr
    (fun u a b => (ne_of_gt (mem_filter.mp b).2.1) (mem_filter.mp a).2)
  rw [q,card_union_of_disjoint dis] at num
  have small (w : Digraph V) (B : Fin 5 → V) (A : Digraph (Fin k))
      (t : IsOrientedTree A) (o : ∀ u v, w.Adj u v → ¬w.Adj v u)
      (b : ¬ContainsSubdigraph w A) (l : Bundle A {z} p true)
      (c : Ring w U B) (tr : Tour w.Adj U) :
      3 ≤ (zeroes w B U).card ∨ 5 ≤ (zeroes w B U).card + (low w B U).card := by
    have := lowFloor t o b l h.hk c tr sz
    omega
  have one := small D' C' T' ht o bad e r tr
  obtain ⟨d,m,_,a,b,_⟩ := facts h
  have n : (zeroes D' C' U).card ≥ 3 ∧ (zeroes D C U).card ≥ 3 := by omega
  have hi : bill D C U ≤ 2 * ((low D C U).card + (low D' C' U).card) := by
    unfold bill low
    rw [card_filter,card_filter,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro u l
    have := topEq u l
    unfold defects;split_ifs <;> omega
  omega

theorem pathDegree [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) (s : (ends T).card ≤ 3) :
    ∀ i, (adjacent T i).card ≤ 2 := by
  let A := (ends T).filter (fun i => (preds T i).card ≤ 1)
  have small : A.card ≤ 2 := by
    by_contra! n
    have e : A = ends T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact sixTriple h hk (by rw [e] at n;omega) (fun i m =>
      (mem_filter.mp (show i ∈ A from e.symm ▸ m)).2)
  have cnt (i) : (adjacent T i).card = (kids T i).card + (preds T i).card :=
    card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ a b => h.ht.1 _ _ (mem_filter.mp a).2 (mem_filter.mp b).2))
  have min (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 ≤ (adjacent T i).card + (if i ∈ A then 1 else 0) := by
    by_cases e : i ∈ ends T
    · have := card_pos.mpr (someIn h.ht (by omega) e)
      rw [cnt];simp [A,e];split <;> omega
    obtain ⟨j,l⟩ := memEnd e
    have n : 1 ≤ (adjacent T i).card :=
      card_pos.mpr ⟨j,(nearEq h.ht ..).mpr (shadow h.ht l)⟩
    by_contra! m
    apply noReverse h hk (z := i) (p := j)
    refine ⟨Set.singleton_nonempty _,(shadow h.ht l).ne.symm,?_,fun x a => by obtain rfl := Set.mem_singleton_iff.mp a;exact l⟩
    intro x a u
    obtain rfl := Set.mem_singleton_iff.mp a
    rw [← nearEq h.ht]
    have t := (nearEq h.ht ..).mpr (shadow h.ht l)
    exact ⟨fun b => card_le_one.mp (by omega : (adjacent T x).card ≤ 1) _ b _ t,
      fun g => g.symm ▸ t⟩
  have out := allArrows h.ht (by omega)
  have p := arrowCols T univ univ
  have q := arrowRows T univ univ
  by_contra! m
  obtain ⟨i,v⟩ := m
  have z := sum_lt_sum min ⟨i,mem_univ _,by omega⟩
  simp_rw [cnt] at z
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    ← card_filter,filter_mem_eq_inter,univ_inter] at z
  unfold kids preds at z
  omega

theorem tip [keyTour : Fact TournamentInput] {x y : Fin k} (h : Nine D T U C) (hk : 6 ≤ k) (cap : ∀ i, (adjacent T i).card ≤ 2)
    (zp : z ≠ p) (zx : z ≠ x) (px : p ≠ x) (yx : y ≠ x) (yp : y ≠ p) (yz : y ≠ z)
    (az : adjacent T z = {p}) (ap : adjacent T p = {z,x}) (ax : adjacent T x = {p,y})
    (yx' : T.Adj y x) (pz : T.Adj p z) : False := by
  let K : Finset (Fin k) := {z,p,x}
  have card : K.card = 3 := by simp [K,zp,zx,px]

  have dir (i j) (l : T.Adj i j) :
      (i = z → j = p) ∧ (i = p → j = z ∨ j = x) ∧ (i = x → j = p ∨ j = y) := by
    have t := (nearEq h.ht ..).mpr (shadow h.ht l)
    constructor
    · intro r;rw [r,az] at t;exact mem_singleton.mp t
    constructor
    · intro r;rw [r,ap] at t;simpa using t
    intro r;rw [r,ax] at t;simpa using t
  have closed (i) (m : i ∈ K) (j) (e : T.Adj i j) : j ∈ K := by
    have := dir _ _ e
    have := h.ht.1 _ _ yx'
    simp only [K,mem_insert,mem_singleton] at m ⊢
    grind
  have only (i) (n : i ∉ K) (j) (m : j ∈ K) (e : T.Adj i j) : (i,j) = (y,x) := by
    have t := (nearEq h.ht ..).mpr (shadow h.ht e).symm
    simp only [K,mem_insert,mem_singleton] at n m
    rcases m with rfl|rfl|rfl
    · rw [az] at t;simp at t;grind
    · rw [ap] at t;simp at t;grind
    rw [ax] at t;simp at t;grind
  obtain ⟨X,sub,g,q,a,r⟩ := takeFour h (.inr cap) hk card closed
    (fun i w j b e t u v m n => (only t u v m n).trans (only i w j b e).symm)
  have yn : y ∉ K := by simp [K,yz,yp,yx]
  obtain ⟨i,e⟩ := card_pos.mp (show 0 < (sites D C (g y)).card from a y yn x (by simp [K]) yx')
  obtain ⟨u,m,n,d⟩ := r (i-1)
  obtain ⟨v,b,vx,bx,vb,vi,bi,t,vz,zv⟩ :
      ∃ v b, v ∉ X ∧ b ∉ X ∧ v ≠ b ∧ v ≠ C i ∧ b ≠ C i ∧
        D.Adj v b ∧ (T.Adj p x → D.Adj v (C i)) ∧ (T.Adj x p → D.Adj (C i) v) := by
    by_cases j : T.Adj p x
    · refine ⟨C (i-1),u,fun l => h.c.out _ (sub l),n,
        fun a => h.c.out _ (a.symm ▸ m),h.c.inj.ne ?_,fun z => h.c.out _ (z ▸ m),d,
        fun _ => by simpa using h.c.arc (i-1),fun f => (h.ht.1 _ _ j f).elim⟩
      exact (show ∀ i : Fin 5, i-1 ≠ i by decide) i
    have ne := distinctSites i
    exact ⟨_,_,fun l => h.c.out _ (sub l),fun l => h.c.out _ (sub l),h.c.inj.ne ne.2.2.symm,
      h.c.inj.ne ne.1.symm,h.c.inj.ne ne.2.1,h.c.arc _,fun f => (j f).elim,fun _ => h.c.arc i⟩
  let f (j) := if j = z then b else if j = p then v else C i
  have fz : f z = b := by simp [f]
  have fp : f p = v := by simp [f,zp.symm]
  have fx : f x = C i := by simp [f,px.symm,zx.symm]
  have direction (j l) (a : T.Adj j l) :
      (j = z → l = p) ∧ (j = p → l = z ∨ l = x) ∧ (j = x → l = p ∨ l = y) := by
    have t := (nearEq h.ht ..).mpr (shadow h.ht a)
    constructor
    · intro r;rw [r,az] at t;exact mem_singleton.mp t
    constructor
    · intro r;rw [r,ap] at t;simpa using t
    intro r;rw [r,ax] at t;simpa using t
  have no := h.ht.1 _ _ yx'
  have noz := h.ht.1 _ _ pz
  apply h.bad
  refine patch q (f := f) (Y := univ)
    ⟨?_,fun _ _ => mem_univ _,?_⟩ ?_ ?_ ?_
  · intro j m l n e
    simp only [K,mem_coe,mem_insert,mem_singleton] at m n
    grind
  · intro j m l _ e
    have r := direction _ _ e
    simp only [K,mem_insert,mem_singleton] at m
    grind
  · intro j m
    unfold f;split_ifs <;> first | exact bx | exact vx | exact fun g => h.c.out _ (sub g)
  · intro j m l e
    have r := direction _ _ e
    simp only [K,mem_insert,mem_singleton] at m ⊢
    grind
  intro j m l w a
  have t := (nearEq h.ht ..).mpr (shadow h.ht a).symm
  have d := (memSites ..).mp e
  simp only [K,mem_insert,mem_singleton] at m w
  rcases w with rfl|rfl|rfl
  · rw [az] at t;simp at t;grind
  · rw [ap] at t;simp at t;grind
  rw [ax] at t;simp at t;grind


theorem sixSmall [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 6) (s : (ends T).card ≤ 3) : False := by
  have cap := pathDegree h hk s
  obtain ⟨z,p,l⟩ := h.leaf
  have e : T.Adj p z := l.sense _ rfl
  have zp := (shadow h.ht e).ne.symm
  have leaf : adjacent T z = {p} := by
    ext j;rw [nearEq h.ht,mem_singleton];exact l.leaf _ rfl _
  let A : Finset (Fin k) := {p,z}
  have a : A.card = 2 := by simp [A,zp.symm]
  have b : Rope T A z p := by
    refine ⟨by simp [A],by simp [A],(nearEq h.ht ..).mpr (shadow h.ht e),?_⟩
    intro i m n j t
    have eq : i = z := mem_singleton.mp ((mem_insert.mp m).resolve_left n)
    rw [eq,leaf,mem_singleton] at t; simp [A,t]
  obtain ⟨x,nx,ap,r⟩ := advance h.ht cap b (by omega)
  have c := card_insert_of_notMem nx
  obtain ⟨y,ny,ax,u⟩ := advance h.ht cap r (by omega)
  have d := card_insert_of_notMem ny
  obtain ⟨j,nj,ay,v⟩ := advance h.ht cap u (by omega)
  have cnt := card_insert_of_notMem nj
  obtain ⟨w,nw,aj,q⟩ := advance h.ht cap v (by omega)
  have size := card_insert_of_notMem nw
  have all : insert w (insert j (insert y (insert x A))) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  simp only [A,mem_insert,mem_singleton,not_or] at nx ny nj nw
  have aw : adjacent T w = {j} := by
    ext i
    rw [mem_singleton]
    refine ⟨?_,fun t => t.symm ▸ q.2.2.1⟩
    intro m
    have edge := (nearEq h.ht ..).mp m
    have n := edge.ne
    have t := (nearEq h.ht ..).mpr edge.symm
    have p : i ∈ insert w (insert j (insert y (insert x A))) := by rw [all];exact mem_univ _
    simp only [A,mem_insert,mem_singleton] at p
    rcases p with a|a|a|a|a|a
    · exact (n a.symm).elim
    · exact a
    · rw [a,ay] at t;simp at t;grind
    · rw [a,ax] at t;simp at t;grind
    · rw [a,ap] at t;simp at t;grind
    rw [a,leaf] at t;simp at t;grind
  have e' : T.Adj j w := by
    have t := (nearEq h.ht ..).mp q.2.2.1
    rcases ((fromRel_adj ..).mp t).2 with g|g
    · apply False.elim
      apply noReverse h hk (z := w) (p := j)
      refine ⟨Set.singleton_nonempty _,(Ne.symm nw.1),?_,fun a m => by obtain rfl := Set.mem_singleton_iff.mp m;exact g⟩
      intro a m u
      obtain rfl := Set.mem_singleton_iff.mp m
      rw [← nearEq h.ht,aw,mem_singleton]
    exact g
  have link : (fromRel T.Adj).Adj x y :=
    (nearEq h.ht ..).mp (by rw [ax];simp)
  rcases ((fromRel_adj ..).mp link).2 with f|f
  · exact tip h (by omega) cap nw.1 nw.2.1 nj.1 (Ne.symm ny.1) (Ne.symm nj.2.1) (Ne.symm nw.2.2.1) aw
      (aj.trans (pair_comm ..)) (ay.trans (pair_comm ..)) f e'
  exact tip h (by omega) cap zp (Ne.symm nx.2) (Ne.symm nx.1) ny.1 ny.2.1 ny.2.2 leaf ap ax f e

end BurrGA.Zeta

namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}

variable [Fintype V]

omit [Fintype V] in
theorem twoStrong {t : ℕ} (tr : Tour D.Adj X) (t2 : 2 ≤ t) (n : X.card = 2*t+1) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ D.Adj v u ∧
      t ≤ (X.filter (D.Adj u)).card ∧ t ≤ (X.filter (D.Adj v)).card ∧
      ∃ z ∈ X, D.Adj u z ∧ D.Adj v z := by
  let d := Beta.degree D.Adj X
  have cnt : (∑ x ∈ X, d x) = X.card*t := by
    have c := tally tr
    rw [sum_const,smul_eq_mul,show X.card-1 = t+t by omega,Nat.mul_add] at c
    unfold d;omega
  suffices ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ t ≤ d u ∧ t ≤ d v ∧
      ∃ z ∈ X, D.Adj u z ∧ D.Adj v z by
    obtain ⟨u,m,v,l,e,a,b,z,p,q,r⟩ := this
    rcases tr.2 u m v l e with w|w
    · exact ⟨v,l,u,m,e.symm,w,b,a,z,p,r,q⟩
    exact ⟨u,m,v,l,e,w,a,b,z,p,q,r⟩
  by_cases hi : ∃ u ∈ X, t < d u
  · obtain ⟨u,m,b⟩ := hi
    obtain ⟨v,w,q⟩ : ∃ v ∈ X.erase u, t ≤ d v := by
      by_contra! p
      have a := sum_le_card_nsmul (X.erase u) (fun x => d x) (t-1)
        (fun x h => Nat.le_sub_one_of_lt (p _ h))
      rw [smul_eq_mul,card_erase_of_mem m] at a
      have y : d u ≤ X.card-1 := by
        have s : X.filter (D.Adj u) ⊆ X.erase u := by
          intro i h
          obtain ⟨l,r⟩ := mem_filter.mp h
          exact mem_erase.mpr ⟨by rintro rfl;exact tr.1 _ m _ m r r,l⟩
        rw [← card_erase_of_mem m];exact card_le_card s
      have l := sum_erase_add X (fun x => d x) m
      have z : (X.card-1)*(t-1) + (X.card-1) + t = X.card*t := by
        rw [← Nat.mul_succ,show (t-1).succ = t by omega,← Nat.succ_mul,
          show (X.card-1).succ = X.card by omega]
      omega
    obtain ⟨e,l⟩ := mem_erase.mp w
    refine ⟨_,m,_,l,e.symm,b.le,q,?_⟩
    have pr : ¬ Disjoint (X.filter (D.Adj u)) (X.filter (D.Adj v)) := by
      intro r
      have less : (X.filter (D.Adj u) ∪ X.filter (D.Adj v)).card < X.card := by
        apply card_lt_card
        refine ⟨union_subset (filter_subset _ _) (filter_subset _ _),?_⟩
        intro s
        have d := (mem_filter.mp ((mem_union.mp (s m)).resolve_left
          (fun t => tr.1 _ m _ m (mem_filter.mp t).2 (mem_filter.mp t).2))).2
        rcases mem_union.mp (s l) with g|g
        · exact tr.1 _ l _ m d (mem_filter.mp g).2
        exact tr.1 _ l _ l (mem_filter.mp g).2 (mem_filter.mp g).2
      rw [card_union_of_disjoint r] at less
      unfold d Beta.degree at b q;omega
    obtain ⟨z,k,t⟩ := Finset.not_disjoint_iff.mp pr
    exact ⟨z,(mem_filter.mp k).1,(mem_filter.mp k).2,(mem_filter.mp t).2⟩
  push Not at hi
  have all (u) (m : u ∈ X) : t ≤ d u := by
    by_contra! n
    have f := sum_lt_sum hi ⟨u,m,n⟩
    rw [sum_const,smul_eq_mul] at f
    omega
  obtain ⟨z,a⟩ := card_pos.mp (show 0 < X.card by omega)
  have sub : X.filter (D.Adj z) ⊆ X := filter_subset _ _
  have sz : 1 < ((X \ X.filter (D.Adj z)).erase z).card := by
    have q := pred_card_le_card_erase (s := X \ X.filter (D.Adj z)) (a := z)
    rw [card_sdiff_of_subset sub] at q
    have h := hi z a;unfold d Beta.degree at h;omega
  obtain ⟨u,m,v,l,e⟩ := one_lt_card.mp sz
  have send (x) (p : x ∈ (X \ X.filter (D.Adj z)).erase z) : x ∈ X ∧ D.Adj x z := by
    obtain ⟨n,k⟩ := mem_erase.mp p
    obtain ⟨k,t⟩ := mem_sdiff.mp k
    exact ⟨k,(tr.2 _ k _ a n).resolve_right (fun y => t (mem_filter.mpr ⟨k,y⟩))⟩
  obtain ⟨i,j⟩ := send _ m
  obtain ⟨o,p⟩ := send _ l
  exact ⟨u,i,v,o,e,all _ i,all _ o,z,a,j,p⟩


theorem twoHub {x y : Fin k} (h : Nine D T U C) (k5 : 5 ≤ k) (s : (ends T).card = k-2)
    (pair : univ \ ends T = {x,y}) (xy : x ≠ y) (rev : ¬T.Adj x y)
    (low : ((ends T).filter (T.Adj y)).card ≤ k-3) : False := by
  obtain ⟨tr,c⟩ := pairInfo h.c h.tr h.o 0
  have := h.sz
  obtain ⟨u,m,v,n,e,w,b,g,z,p,q,r⟩ := twoStrong tr (t := k-2) (by omega) (by omega)
  let X := Delta.pair C U 0
  apply twoCenters h pair xy e (fun _ => w) rev (X.filter (D.Adj u)) ((X.filter (D.Adj v)).erase u)
  · intro i a
    have t := (mem_filter.mp a).2
    refine ⟨?_,t⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact h.o _ _ t t
    exact h.o _ _ w t
  · intro i a
    obtain ⟨n,m⟩ := mem_erase.mp a
    have t := (mem_filter.mp m).2
    exact ⟨fun l => (mem_insert.mp l).elim n (fun e => by
      obtain rfl := mem_singleton.mp e;exact h.o _ _ t t),t⟩
  · exact s.le.trans b
  · have t := pred_card_le_card_erase (s := X.filter (D.Adj v)) (a := u)
    unfold X at *;omega
  exact Or.inr ⟨z,mem_filter.mpr ⟨p,q⟩,mem_erase.mpr
    ⟨by rintro rfl;exact h.o _ _ q q,mem_filter.mpr ⟨p,r⟩⟩⟩

theorem twoCase (h : Nine D T U C) (hk : 5 ≤ k) (s : (ends T).card = k-2) : False := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp (show (univ \ ends T).card = 2 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s];omega)
  have bound (a b) (ab : T.Adj a b) (zero : b ∉ ends T) : ((ends T).filter (T.Adj a)).card ≤ k-3 := by
    have z := originBound h.ht (by omega) Function.injective_id {a} (arrows T {a} univ)
      (fun i j m => ⟨((memArrow ..).mp m).2.2,((memArrow ..).mp m).1⟩)
    rw [arrowRows,sum_singleton,card_singleton] at z
    have sub : insert b ((ends T).filter (T.Adj a)) ⊆ kids T a :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ab⟩) (filter_subset_filter _ (subset_univ _))
    have := card_le_card sub
    rw [card_insert_of_notMem (fun m => zero (mem_filter.mp m).1)] at this
    unfold kids at this;omega
  have y' : y ∉ ends T := (mem_sdiff.mp (show y ∈ univ \ ends T by rw [e];simp)).2
  have x' : x ∉ ends T := (mem_sdiff.mp (show x ∈ univ \ ends T by rw [e];simp)).2
  by_cases a : T.Adj x y
  · exact twoHub h hk s (e.trans (pair_comm ..)) n.symm (h.ht.1 _ _ a) (bound _ _ a y')
  by_cases b : T.Adj y x
  · exact twoHub h hk s e n a (bound _ _ b x')
  have z := allArrows h.ht (by omega)
  have r : (arrows T {x,y} (ends T)).card ≤ (arrows T univ univ).card := by
    apply card_le_card
    rintro ⟨i,j⟩ l
    exact (memArrow ..).mpr ⟨mem_univ _,mem_univ _,((memArrow ..).mp l).2.2⟩
  rw [arrowRows,sum_pair n] at r
  by_cases t : ((ends T).filter (T.Adj y)).card ≤ k-3
  · exact twoHub h hk s e n a t
  exact twoHub h hk s (e.trans (pair_comm ..)) n.symm b (by omega)

end BurrGA.Zeta

namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}

variable [Fintype V] {r : Fin k}

omit [Fintype V] in
theorem isolated (h : Nine D T U C) (n : (ends T).card + 3 = k)
    (heavy : ∃ i ∈ ends T, 2 ≤ (preds T i).card) :
    ∃ r w L, Terminal T r w L ∧ ∀ i, ¬T.Adj i r := by
  have hk := h.hk
  let A := univ \ ends T
  have size : A.card = 3 := by simp [A,card_sdiff_of_subset];omega
  by_cases edge : ∃ i ∈ A, ∃ j ∈ A, T.Adj i j
  · obtain ⟨i,mi,j,mj,ij⟩ := edge
    obtain ⟨x,m,d⟩ := heavy
    obtain ⟨P,Q,a,b,o,u,v,t⟩ := endsSplit h.ht (by omega) (by omega) (Subset.refl _) m d
    have l := card_union_of_disjoint v
    rw [u] at l
    have := card_pos.mpr b
    change (univ \ ends T).card = 3 at size
    obtain ⟨r,g⟩ := card_eq_one.mp (show Q.card = 1 by omega)
    have rq : r ∈ Q := by rw [g];simp
    have rn : r ∉ ends T := (mem_sdiff.mp (show r ∈ univ \ ends T by rw [← u];exact mem_union_right _ rq)).2
    have p (y) (b : y ∉ ends T) : y ∈ P ∨ y = r := by
      have l : y ∈ P ∪ Q := by rw [u];exact mem_sdiff.mpr ⟨mem_univ _,b⟩
      simpa [g,or_comm] using l
    have no (y) (e : T.Adj y r) : False :=
      (t _ ((p y (notEnd e)).resolve_right (shadow h.ht e).ne) _ rq).1 e
    have root (y) (e : T.Adj r y) : y ∈ ends T := by
      by_contra z
      exact (t _ ((p y z).resolve_right (shadow h.ht e).ne.symm) _ rq).2 e
    have e1 : 1 ≤ (arrows T A A).card := card_pos.mpr ⟨(i,j),(memArrow ..).mpr ⟨mi,mj,ij⟩⟩
    have all := allArrows h.ht (by omega)
    rw [outsideScore,arrowCols T univ (ends T)] at all
    have count : (∑ j ∈ ends T, (preds T j).card) ≤ (ends T).card+1 := by
      unfold A at e1;unfold preds;omega
    have one (j) (q : j ∈ ends T) : 1 ≤ (preds T j).card := card_pos.mpr (someIn h.ht (by omega) q)
    have small (j) (q : j ∈ ends T) (ne : j ≠ x) : (preds T j).card ≤ 1 := by
      have sub : ({j,x} : Finset (Fin k)) ⊆ ends T := insert_subset q (singleton_subset_iff.mpr m)
      have c := sum_sdiff sub (f := fun u => (preds T u).card)
      rw [sum_pair ne] at c
      have l := sum_le_sum (s := ends T \ {j,x}) (fun u m => one u (mem_sdiff.mp m).1)
      rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub] at l
      simp [ne] at l
      omega
    obtain ⟨w,arc,w'⟩ : ∃ w, T.Adj r w ∧ (T.Adj r x → w = x) := by
      by_cases y : T.Adj r x
      · exact ⟨x,y,fun _ => rfl⟩
      obtain ⟨w,q⟩ := memEnd rn
      exact ⟨w,q,fun m => (y m).elim⟩
    refine ⟨r,w,univ.filter (fun y => y ≠ w ∧ T.Adj r y),⟨arc,root,by simp,?_⟩,no⟩
    intro y a j e
    obtain ⟨l,k⟩ := (mem_filter.mp a).2
    have ne : y ≠ x := by rintro rfl;exact l (w' k).symm
    exact card_le_one.mp (small _ (root _ k) ne) _ (mem_filter.mpr ⟨mem_univ _,e⟩) _
      (mem_filter.mpr ⟨mem_univ _,k⟩)
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨r,w,L,t⟩ := terminalStar h.ht ⟨p,z,e.sense _ rfl⟩
  exact ⟨r,w,L,t,fun i a => edge ⟨i,mem_sdiff.mpr ⟨mem_univ _,notEnd a⟩,r,
    mem_sdiff.mpr ⟨mem_univ _,notEnd t.arc⟩,a⟩⟩

theorem fourAvailable [keyTour : Fact TournamentInput] (h : Nine D T U C) (n : (U \ full D C U).card ≥ 9) :
    ∃ i, 4 ≤ ((U \ full D C U).filter (D.Adj (C i))).card := by
  let R := U \ full D C U
  have a := (facts h).2.2.2.1
  have b := (facts h).2.2.2.2.1
  have col (u) (_ : u ∈ U) :
      (if u ∉ full D C U then 1 else 0) + (if u ∈ low D C U then 2 else 0) +
        (if u ∈ zeroes D C U then 4 else 0) ≤
        (if u ∉ full D C U then (univ.filter (fun i => D.Adj (C i) u)).card else 0) := by
    rename_i m
    have eq : univ.filter (fun i => D.Adj (C i) u) = univ \ sites D C u := by
      ext i
      simp [memSites]
      exact ⟨h.o _ _,fun n => (h.c.join _ m _).resolve_left n⟩
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,siteCard]
    have := downCap D C u
    simp only [full,zeroes,low,mem_filter,m,true_and]
    split_ifs <;> omega
  have p := sum_le_sum col
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,← sum_filter] at p
  have e : U.filter (fun u => u ∉ full D C U) = R := by ext;simp [R]
  rw [e,filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr (show low D C U ⊆ U from filter_subset _ _),
    inter_eq_right.mpr (show zeroes D C U ⊆ U from filter_subset _ _)] at p
  simp only [sum_const,smul_eq_mul,card_filter] at p
  rw [sum_comm] at p
  by_contra! bad
  have small := sum_le_card_nsmul univ (fun i => (R.filter (D.Adj (C i))).card) 3
    (fun i _ => Nat.le_of_lt_succ (bad i))
  simp only [card_filter,card_univ,Fintype.card_fin,smul_eq_mul] at small
  unfold R at *;omega


theorem terminalTwo [keyTour : Fact TournamentInput] (h : Nine D T U C) (n : (ends T).card+3 = k) (k8 : k ≤ 8)
    (t : ∃ i ∈ ends T, 2 ≤ (preds T i).card)
    (wide : 2 ≤ (full D C U).card) : False := by
  obtain ⟨r,w,L,a,no⟩ := isolated h n t
  have y : (insert r (ends T)).card = (ends T).card+1 := card_insert_of_notMem (notEnd a.arc)
  have sub : full D C U ⊆ U := filter_subset _ _
  obtain ⟨g,q⟩ := kernel h.ht (restrictTour h.tr sub) (card_pos.mp (by omega))
    (S := insert r (ends T)) (by omega) (by omega)
  have l := terminalSize a
  have sz := h.sz
  have cap := (facts h).2.1
  by_cases b : L.card = 0
  · obtain ⟨j,m,d⟩ : ∃ j ∈ U \ full D C U, 1 ≤ down D C j := by
      by_contra! low
      have e : bill D C U = 0 := by
        apply sum_eq_zero
        intro j m
        by_cases v : j ∈ full D C U
        · simp [defects,(mem_filter.mp v).2]
        have := low _ (mem_sdiff.mpr ⟨m,v⟩);unfold defects;omega
      have := (facts h).1;omega
    obtain ⟨i,site⟩ := card_pos.mp (show 0 < (sites D C j).card from d)
    rw [coe_insert] at q
    have k' := returnOne h.ht q (mem_sdiff.mp m).2 (by
      intro y n
      exact ⟨fun e => (n (Set.mem_insert_of_mem _ (a.root _ e))).elim,fun e => (no _ e).elim⟩)
    have off (t) : C t ∉ insert j (full D C U) := fun e => (mem_insert.mp e).elim
      (fun g => h.c.out _ (g.symm ▸ (mem_sdiff.mp m).1)) (fun l => h.c.out _ (sub l))
    let F := lists D T (ends T) (atCentre g r j)
    have ok (x) (v : x ∈ ends T) (t) (y : x = w → t = i) : C t ∈ F x := by
      apply endOption k' v (off t)
      intro u m' d'
      by_cases e : u = r
      · rw [e,atCentre,if_pos rfl]
        have eq : x = w := by
          by_contra g
          have := (a.leaves _).mpr ⟨g,e ▸ d'⟩
          rw [card_eq_zero.mp b] at this;contradiction
        rw [y eq];exact (memSites ..).mp site
      rw [atCentre,if_neg e]
      exact siteFull (q.loc _ (by simp [e,m'])) _
    have wm := a.root _ a.arc
    have p : Paint F {w} {C i} := paint j (by simp) (by
      intro z m u d;obtain rfl := mem_singleton.mp m;obtain rfl := mem_singleton.mp d
      exact ok _ wm i (fun _ => rfl))
    have r : Paint F ((ends T).erase w) ((univ.erase i).image C) := by
      apply paint j
      · rw [card_erase_of_mem wm,card_image_of_injective _ h.c.inj,card_erase_of_mem
          (mem_univ i),card_univ,Fintype.card_fin];omega
      intro z m u d
      obtain ⟨t,_,rfl⟩ := mem_image.mp d
      exact ok _ (mem_erase.mp m).2 _ (fun a => ((mem_erase.mp m).1 a).elim)
    have a := paintUnion p r (Finset.disjoint_left.mpr (by
      intro u a v
      obtain rfl := mem_singleton.mp a
      obtain ⟨t,y,e⟩ := mem_image.mp v
      exact (mem_erase.mp y).1 (h.c.inj e)))
    rw [singleton_union,insert_erase wm] at a
    exact h.bad (finish k' (fun _ m _ _ e => notEnd e m) a)
  by_cases z : 3 ≤ (full D C U).card
  · obtain ⟨i,m,g⟩ := t
    have sp := endsSplit h.ht (by omega) (by omega) (Subset.refl _) m g
    exact h.bad (wideEnds h.ht (restrictTour h.tr sub) (Subset.refl _) sp
      (by omega) (by omega) (Y := univ.image C)
      (by rw [card_image_of_injective _ h.c.inj,card_univ,Fintype.card_fin];omega)
      (by intro u p v l;obtain ⟨i,_,rfl⟩ := mem_image.mp l;exact siteFull p i)
      (Finset.disjoint_left.mpr (by
        intro u p l;obtain ⟨i,_,rfl⟩ := mem_image.mp l;exact h.c.out _ (sub p))))
  obtain ⟨i,R,room,good⟩ : ∃ i, ∃ R : Finset V, L.card ≤ R.card ∧
      ∀ x ∈ R, x ∈ U ∧ x ∉ full D C U ∧ D.Adj (C i) x := by
    by_cases sm : L.card ≤ 3
    · refine ⟨0,_,sm.trans (affordAll h 0),?_⟩
      intro x n
      obtain ⟨a,c⟩ := mem_filter.mp n
      obtain ⟨m,d⟩ := mem_sdiff.mp a
      exact ⟨m,fun t => d (mem_filter.mpr ⟨m,by have := (mem_filter.mp t).2;omega⟩),c⟩
    obtain ⟨i,r⟩ := fourAvailable h (by rw [card_sdiff_of_subset sub];omega)
    refine ⟨i,_,le_trans (by omega) r,?_⟩
    intro x m
    obtain ⟨a,c⟩ := mem_filter.mp m
    exact ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp a).2,c⟩
  let X := (univ : Finset (Fin 5)) \ {i,i+1}
  have xc : X.card = 3 := by
    unfold X;rw [card_sdiff_of_subset (subset_univ _)];simp [(distinctSites i).1]
  exact h.bad (starFit h.ht h.c a q sub i (fun j h _ => siteFull (q.loc _ h) _)
    (fun j h _ => siteFull (q.loc _ h) _) X (by simp [X]) (by simp [X])
    (fun _ m _ _ => siteFull m _) (by omega) R room good)

theorem reverseCost [keyTour : Fact TournamentInput] (h : Nine D T U C) (leaf : Bundle T {z} p false) :
    9 ≤ bill D C U + (full D C U).card := by
  let D' := turned D false
  let T' := turned T false
  let C' (i : Fin 5) := C (-i)
  have ht : IsOrientedTree T' :=
    ⟨turnedAsym h.ht.1 false,by unfold T';rw [sameShadow];exact h.ht.2⟩
  have e : Bundle T' {z} p true :=
    ⟨leaf.ne,leaf.root,by unfold T';rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  have o := turnedAsym h.o false
  have tr : Tour D'.Adj U := reverseTour h.tr false
  have r : Ring D' U C' := by
    refine ⟨fun _ _ n => neg_injective (h.c.inj n),fun _ => h.c.out _,?_,
      fun _ n _ => (h.c.join _ n _).symm⟩
    intro i
    change D.Adj (C (-(i+1))) (C (-i))
    simpa only [show -(i+1)+1 = -i from (show ∀ i : Fin 5, -(i+1)+1 = -i by decide) i]
      using h.c.arc (-(i+1))
  have bad : ¬ContainsSubdigraph D' T' := by
    rintro ⟨g,m,t⟩
    exact h.bad ⟨g,m,fun i j => t j i⟩
  have sz := h.sz

  have topEq (u) (m : u ∈ U) : down D' C' u + down D C u = 5 := by
    let H := univ.filter (fun i => ¬D.Adj u (C i))
    have eq : sites D' C' u = H.image Neg.neg := by
      ext i
      rw [memSites,mem_image]
      change D.Adj (C (-i)) u ↔ _
      constructor
      · intro n
        exact ⟨-i,mem_filter.mpr ⟨mem_univ _,h.o _ _ n⟩,neg_neg i⟩
      rintro ⟨j,a,rfl⟩
      rw [neg_neg];exact (h.c.join _ m j).resolve_left (mem_filter.mp a).2
    rw [← siteCard,eq,card_image_of_injective _ neg_injective,add_comm]
    simpa [H,down] using card_filter_add_card_filter_not (s := univ) (fun i => D.Adj u (C i))
  have zeq : zeroes D' C' U = full D C U := by
    ext u
    by_cases m : u ∈ U
    · have := topEq u m
      simp [zeroes,full,m];omega
    simp [zeroes,full,m]

  have peq : bill D' C' U = bill D C U := by
    apply sum_congr rfl
    intro u m
    have := topEq u m
    unfold defects;omega

  by_contra! n
  exact bad (eightExact ht o e h.hk r tr sz (by rw [zeq,peq];omega))

theorem reverseHigh [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 7) (leaf : Bundle T {z} p false) :
    3 ≤ (full D C U).card := by
  have := h.sz
  have := reverseCost h leaf
  have := reverseFloor h leaf
  have := topCount D C U
  have := h.price
  have := (facts h).2.2.2.1
  have := (facts h).2.2.2.2.1
  omega

theorem smallSplit [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)}
    (h : Nine D T U C) (hk : k = 7) (s : (ends T).card = 3)
    (fulls : 3 ≤ (full D C U).card)
    (t : Terminal T r w L) (sp : Split T (univ \ insert r (ends T))) : False := by
  have card : (insert r (ends T)).card = 4 := by rw [card_insert_of_notMem (notEnd t.arc),s]
  have sub : full D C U ⊆ top D C U := by
    intro i m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,by omega⟩
  obtain ⟨f,q⟩ := save h.ht (restrictTour h.tr (sub.trans (filter_subset _ _))) sp (by omega) (by omega)
  have p : (∑ i, ((full D C U).filter (fun u => ¬D.Adj u (C i))).card) ≤ 2 := by
    have z (i) : (full D C U).filter (fun u => ¬ D.Adj u (C i)) = ∅ :=
      filter_eq_empty_iff.mpr (fun u m t => t (siteFull m i))
    simp [z]
  obtain ⟨i,a,y,d⟩ := chooseArc h.ht t.arc q p
  exact useStar h t q sub (by omega) ⟨i,a,y,by omega⟩
theorem smallCap [keyTour : Fact TournamentInput] {r : Fin k} {L : Finset (Fin k)}
    (h : Nine D T U C) (hk : k = 7) (s : (ends T).card = 3) (t4 : 3 ≤ (full D C U).card) (t : Terminal T r w L) :
    (preds T r).card + (arrows T univ (ends T)).card ≤ (ends T).card+1 := by
  have card : (insert r (ends T)).card = (ends T).card+1 := card_insert_of_notMem (notEnd t.arc)
  have d := tallyOutside h.ht (K := insert r (ends T)) (by omega) (smallSplit h hk s t4 t)
  rw [arrowCols,sum_insert (notEnd t.arc),card] at d
  rw [arrowCols];unfold preds;omega

theorem smallLight [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 7) (s : (ends T).card = 3) (t4 : 3 ≤ (full D C U).card) :
    (∀ j ∈ ends T, (preds T j).card ≤ 1) ∧
    ∃ r w L, Terminal T r w L ∧ (preds T r).card = 1 := by
  obtain ⟨z,p,e⟩ := h.leaf
  obtain ⟨r,w,L,t⟩ := terminalStar h.ht ⟨p,z,e.sense _ rfl⟩
  have a := smallCap h hk s t4 t
  obtain ⟨x,b,m,d⟩ := termInput h.ht (by omega) (by omega)
  have one (j) (q : j ∈ ends T) : 1 ≤ (preds T j).card := card_pos.mpr (someIn h.ht (by omega) q)
  have count : (∑ j ∈ ends T, (preds T j).card) ≤ (ends T).card+1 := by
    rw [arrowCols] at a;exact (Nat.le_add_left _ _).trans a
  have small : ∀ i ∈ ends T, ∀ j ∈ ends T, 1 < (preds T i).card → 1 < (preds T j).card → i = j := by
    intro i u j v t t'
    by_contra n
    have eq : ({i,j} : Finset (Fin k)) ⊆ ends T := insert_subset u (singleton_subset_iff.mpr v)
    have sum := sum_sdiff eq (f := fun u => (preds T u).card)
    rw [sum_pair n] at sum
    have l := sum_le_sum (s := ends T \ {i,j}) (fun u m => one u (mem_sdiff.mp m).1)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset eq] at l
    simp [n] at l
    omega
  obtain ⟨y,ex,all⟩ : ∃ y, T.Adj x y ∧ ∀ j, T.Adj x j → 1 < (preds T j).card → j = y := by
    by_cases f : ∃ y, T.Adj x y ∧ 1 < (preds T y).card
    · obtain ⟨y,m,n⟩ := f
      exact ⟨y,m,fun j q l => small j (d _ q) y (d _ m) l n⟩
    obtain ⟨y,p⟩ := memEnd b
    exact ⟨y,p,fun j q l => (f ⟨j,q,l⟩).elim⟩
  let I := univ.filter fun j => j ≠ y ∧ T.Adj x j
  have term : Terminal T x y I := by
    refine ⟨ex,d,by simp [I],?_⟩
    intro j hj i ij
    obtain ⟨n,q⟩ := (mem_filter.mp hj).2
    have v : (preds T j).card ≤ 1 := le_of_not_gt (fun l => n (all j q l))
    exact card_le_one.mp v _ (mem_filter.mpr ⟨mem_univ _,ij⟩) _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  have l := smallCap h hk s t4 term
  rw [arrowCols] at l
  have pos := card_pos.mpr m
  have v := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_one] at v
  unfold preds at l pos v one ⊢
  refine ⟨?_,x,y,I,term,by omega⟩
  intro j q
  by_contra! large
  have n := sum_lt_sum one ⟨j,q,large⟩
  rw [sum_const,smul_eq_mul,mul_one] at n
  omega

end BurrGA.Zeta

namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}

variable [Fintype V]

omit [Fintype V] in
theorem threeSites (F : Fin 5 → Finset V) (m : (∑ i, (F i).card) ≤ 9) :
    ∃ A : Finset (Fin 5), A.card = 3 ∧ (A.biUnion F).card ≤ 5 ∧ ∀ i ∈ A, (F i).card ≤ 3 := by
  let f i := (F i).card
  obtain ⟨u,a,b⟩ := exists_max_image (univ : Finset (Fin 5)) f univ_nonempty
  let S := univ.erase u
  have c : S.card = 4 := by simp [S]
  obtain ⟨v,d,e⟩ := exists_max_image S f (card_pos.mp (by omega))
  let A := S.erase v
  have k : A.card = 3 := by unfold A;rw [card_erase_of_mem d,c]
  have z : (∑ i ∈ A, f i) + f v + f u ≤ 9 := by
    unfold A;rw [sum_erase_add _ f d];unfold S;rw [sum_erase_add _ f a];exact m
  have l := sum_le_card_nsmul A (fun i => f i) (f v) (fun i n => e _ (mem_of_mem_erase n))
  have u1 := b v (mem_univ _)
  rw [smul_eq_mul,k] at l
  have y : (∑ i ∈ A, f i) ≤ 5 := by omega
  refine ⟨_,k,(card_biUnion_le).trans y,?_⟩
  intro i p
  have := e i (mem_of_mem_erase p)
  have h : f i ≤ ∑ j ∈ A, f j := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) p
  change f i ≤ 3;omega

omit [Fintype V] in
theorem commonSites (h : Nine D T U C) (hk : k = 7) (one : (top D C U).card ≤ 1) :
    ∃ A : Finset (Fin 5), A.card = 3 ∧ ∃ Y ⊆ U, 3 ≤ Y.card ∧
      (∀ i ∈ A, ∀ u ∈ Y, D.Adj (C i) u) ∧
      ∀ i ∈ A, 4 ≤ (U.filter (D.Adj (C i))).card := by
  let B := U \ top D C U
  let F (i : Fin 5) := B.filter (fun u => D.Adj u (C i))
  have m : (∑ i, (F i).card) ≤ 9 := by
    have l : (∑ i, (F i).card) = ∑ u ∈ B, down D C u := by
      simp only [F,card_filter,down]
      rw [sum_comm]
    rw [l]
    have s : B ⊆ U := sdiff_subset
    have q := sum_le_sum_of_subset_of_nonneg s (f := defects D C) (fun _ _ _ => Nat.zero_le _)
    have p := h.price
    unfold bill at p
    refine le_trans (sum_le_sum ?_) (le_trans q (by omega))
    intro i b
    obtain ⟨a,t⟩ := mem_sdiff.mp b
    have : down D C i < 3 := lt_of_not_ge (fun e => t (mem_filter.mpr ⟨a,e⟩))
    unfold defects;omega
  obtain ⟨A,a,l,e⟩ := threeSites F m
  have b : B.card ≥ 8 := by
    have := h.sz
    unfold B;rw [card_sdiff_of_subset (show top D C U ⊆ U from filter_subset _ _)];omega
  have bu : B ⊆ U := sdiff_subset
  have ok (i) (u) (m : u ∈ B) (n : u ∉ F i) : D.Adj (C i) u :=
    (h.c.join _ (bu m) _).resolve_left (fun p => n (mem_filter.mpr ⟨m,p⟩))
  refine ⟨A,a,B \ A.biUnion F,sdiff_subset.trans bu,by have := le_card_sdiff (A.biUnion F) B;omega,?_,?_⟩
  · intro i m u n
    obtain ⟨x,y⟩ := mem_sdiff.mp n
    exact ok i _ x (fun p => y (mem_biUnion.mpr ⟨i,m,p⟩))
  intro i d
  have := e i d
  have := le_card_sdiff (F i) B
  refine le_trans (by omega : 4 ≤ (B \ F i).card) (card_le_card ?_)
  intro u p
  obtain ⟨x,y⟩ := mem_sdiff.mp p
  exact mem_filter.mpr ⟨bu x,ok _ _ x y⟩

theorem shortFour [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 7) (s : (ends T).card = 4)
    (heavy : ∃ i ∈ ends T, 2 ≤ (preds T i).card)
    (one : (top D C U).card ≤ 1) : False := by
  obtain ⟨A,a,Y,sub,l,send,deg⟩ := commonSites h hk one
  obtain ⟨i,m,n⟩ := firstOpen A a.ge
  obtain ⟨j,y⟩ := card_pos.mp (show 0 < (A \ {i,i+1}).card by
    rw [card_sdiff_of_subset (insert_subset m (singleton_subset_iff.mpr n)),a]
    simp [(distinctSites i).1])
  have o : C j ∉ ({C i,C (i+1)} : Finset V) := by
    have t := (mem_sdiff.mp y).2
    simpa [h.c.inj.eq_iff] using t
  have tr : Tour D.Adj {C i,C (i+1)} := by
    refine ⟨fun _ _ _ _ => h.o _ _,?_⟩
    intro u p v q ne
    simp only [mem_insert,mem_singleton] at p q
    rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> first
      | exact (ne rfl).elim
      | exact Or.inl (h.c.arc _)
      | exact Or.inr (h.c.arc _)
  obtain ⟨u,v,t⟩ := heavy
  obtain ⟨P,Q,p,q,b,e,d,w⟩ := endsSplit h.ht (by omega) (by omega) (Subset.refl _) v t
  have r := card_union_of_disjoint d
  rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at r
  have := card_pos.mpr q
  have qc : Q.card = 1 := by omega
  obtain ⟨g,G⟩ := onPart h.ht tr (A := P) (by
    simp [fee,h.c.inj.ne (distinctSites i).1];omega)
  have gp : Part D T P (A.image C) g := by
    refine ⟨G.inj,?_,G.arcs⟩
    intro x t
    rcases mem_insert.mp (G.loc _ t) with q|q
    · rw [q];exact mem_image_of_mem _ m
    rw [mem_singleton.mp q];exact mem_image_of_mem _ n
  obtain ⟨f,F⟩ := onPart h.ht (A := Q) (X := {C j})
    ⟨fun _ _ _ _ => h.o _ _,by simp⟩ (by simp [fee,qc])
  have fp : Part D T Q (A.image C \ P.image g) f := by
    refine ⟨F.inj,?_,F.arcs⟩
    intro x t
    rw [mem_singleton.mp (F.loc _ t)]
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp y).1,?_⟩
    intro b
    obtain ⟨z,q,l⟩ := mem_image.mp b
    exact o (l ▸ G.loc _ q)
  obtain ⟨f,F⟩ := splice gp fp w
  rw [e] at F
  have b := corePart F
  obtain ⟨z,p,leaf⟩ := h.leaf
  have arc : T.Adj p z := leaf.sense _ rfl
  have ze : z ∈ ends T := by
    refine mem_filter.mpr ⟨mem_univ _,fun u a => ?_⟩
    obtain rfl := (leaf.leaf _ rfl _).mp (shadow h.ht a)
    exact h.ht.1 _ _ a arc
  have off (x) (m : x ∈ U) : x ∉ A.image C := by
    intro t;obtain ⟨i,_,rfl⟩ := mem_image.mp t;exact h.c.out _ m
  have ok (j) (m : j ∈ ends T) (u) (n : u ∈ Y) : u ∈ lists D T (ends T) f j := by
    apply endOption b m (off _ (sub n))
    intro i a _
    obtain ⟨t,g,q⟩ := mem_image.mp (b.loc _ a)
    rw [← q];exact send t g _ n
  by_cases enough : 4 ≤ Y.card
  · exact h.bad (finish b (fun _ m _ _ e => notEnd e m) (paint (C 0) (by omega) ok))
  have ex : ∃ x ∈ U, x ∉ Y ∧ D.Adj (f p) x := by
    obtain ⟨t,a,d⟩ := mem_image.mp (b.loc _ (notEnd arc))
    have := deg _ a
    obtain ⟨x,v⟩ := card_pos.mp (show 0 < (U.filter (D.Adj (C t)) \ Y).card by
      have := le_card_sdiff Y (U.filter (D.Adj (C t)));omega)
    obtain ⟨m,n⟩ := mem_sdiff.mp v
    exact ⟨x,(mem_filter.mp m).1,n,by rw [← d];exact (mem_filter.mp m).2⟩
  obtain ⟨x,m,n,d⟩ := ex
  have y : Paint (lists D T (ends T) f) {z} {x} := by
    apply paint (C 0) (by simp)
    intro u a v c
    obtain rfl := mem_singleton.mp a
    obtain rfl := mem_singleton.mp c
    apply endOption b ze (off _ m)
    intro i _ e
    rw [(leaf.leaf _ rfl _).mp (shadow h.ht e).symm];exact d
  have t : Paint (lists D T (ends T) f) ((ends T).erase z) Y :=
    paint (C 0) (by rw [card_erase_of_mem ze];omega) (fun i b => ok _ (mem_of_mem_erase b))
  have r := paintUnion y t (by simpa using n)
  rw [singleton_union,insert_erase ze] at r
  exact h.bad (finish b (fun _ m _ _ e => notEnd e m) r)


theorem sevenFour [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 7) (s : (ends T).card = 4)
    (heavy : ∃ i ∈ ends T, 2 ≤ (preds T i).card) : False := by
  by_cases low : (top D C U).card ≤ 1
  · exact shortFour h hk s heavy low
  obtain ⟨r,w,L,t,n⟩ := isolated h (by omega) heavy
  have l : 1 ≤ L.card := by
    by_contra! p
    have leaf : Bundle T {r} w false := by
      refine ⟨Set.singleton_nonempty _,(shadow h.ht t.arc).ne.symm,?_,
        fun i b => by obtain rfl := Set.mem_singleton_iff.mp b;exact t.arc⟩
      intro i b j
      obtain rfl := Set.mem_singleton_iff.mp b
      refine ⟨fun a => ?_,by rintro rfl;exact shadow h.ht t.arc⟩
      have e := ((fromRel_adj ..).mp a).2.resolve_right (n j)
      by_contra z
      exact (Nat.not_lt_of_ge (card_pos.mpr (show L.Nonempty from
        ⟨j,(t.leaves _).mpr ⟨z,e⟩⟩))) p
    exact terminalTwo h (by omega) (by omega) heavy (le_trans (by decide) (reverseHigh h hk leaf))
  have sz := h.sz
  have price := h.price
  obtain ⟨X,sub,x,b⟩ := chooseStock D C U (a := 2) (t := 2) (by omega) (by omega)
  have card : (insert r (ends T)).card = 5 := by rw [card_insert_of_notMem (notEnd t.arc),s]
  obtain ⟨f,q⟩ := kernel h.ht (restrictTour h.tr (sub.trans (filter_subset _ _)))
    (card_pos.mp (by omega)) (S := insert r (ends T)) (by omega) (by omega)
  obtain ⟨i,a,y,d⟩ := chooseArc h.ht t.arc q b
  exact useStar h t q sub s.le ⟨i,a,y,by omega⟩

omit [Fintype V] in
theorem sevenDegree (h : Nine D T U C) (_hk : k = 7) (s : (ends T).card = 3)
    (heavy : ∃ i ∈ ends T, 2 ≤ (preds T i).card)
    (no : ∀ z p, ¬ Bundle T {z} p false) :
    ∀ i, (adjacent T i).card ≤ 2 := by
  let A := (ends T).filter (fun i => (preds T i).card ≤ 1)
  have small : A.card ≤ 2 := by
    by_contra! n
    have e : A = ends T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    obtain ⟨i,m,q⟩ := heavy
    have := (mem_filter.mp (show i ∈ A by rw [e];exact m)).2;omega
  have cnt (i) : (adjacent T i).card = (kids T i).card + (preds T i).card :=
    card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ a b => h.ht.1 _ _ (mem_filter.mp a).2 (mem_filter.mp b).2))
  have min (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 ≤ (adjacent T i).card + (if i ∈ A then 1 else 0) := by
    by_cases e : i ∈ ends T
    · have := card_pos.mpr (someIn h.ht (by omega) e)
      rw [cnt];simp [A,e];split <;> omega
    obtain ⟨j,l⟩ := memEnd e
    have n : 1 ≤ (adjacent T i).card :=
      card_pos.mpr ⟨j,(nearEq h.ht ..).mpr (shadow h.ht l)⟩
    by_contra! m
    apply no i j
    refine ⟨Set.singleton_nonempty _,(shadow h.ht l).ne.symm,?_,fun x a => by obtain rfl := Set.mem_singleton_iff.mp a;exact l⟩
    intro x a u
    obtain rfl := Set.mem_singleton_iff.mp a
    rw [← nearEq h.ht]
    have t := (nearEq h.ht ..).mpr (shadow h.ht l)
    exact ⟨fun b => card_le_one.mp (by omega : (adjacent T x).card ≤ 1) _ b _ t,
      fun g => g.symm ▸ t⟩
  have out := allArrows h.ht (by omega)
  have p := arrowCols T univ univ
  have q := arrowRows T univ univ
  by_contra! m
  obtain ⟨i,v⟩ := m
  have z := sum_lt_sum min ⟨i,mem_univ _,by omega⟩
  simp_rw [cnt] at z
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    ← card_filter,filter_mem_eq_inter,univ_inter] at z
  unfold kids preds at z
  omega


theorem pathRoom [keyTour : Fact TournamentInput] {x j q : Fin k} (h : Nine D T U C) :
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (T.Adj p x → D.Adj (C a) (C b)) ∧ (T.Adj x p → D.Adj (C b) (C a)) ∧
    (T.Adj q j → D.Adj (C d) (C c)) ∧ (T.Adj j q → D.Adj (C c) (C d)) ∧
    ∃ u ∈ U, ∃ v ∈ U, ∃ w ∈ U, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      D.Adj (C a) u ∧ D.Adj (C b) v ∧ D.Adj (C c) v ∧ D.Adj (C d) w := by
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < (afford D C U 0).card by have := affordAll h 0;omega)
  obtain ⟨vu,t⟩ := mem_sdiff.mp (mem_filter.mp m).1
  have low : (sites D C v).card ≤ 2 := by
    rw [siteCard]
    by_contra! n;exact t (mem_filter.mpr ⟨vu,n⟩)
  let b : Fin 5 := if T.Adj p x then 1 else 0
  let c : Fin 5 := if T.Adj q j then 3 else 2
  let loss (l : Fin 5) := (sites D C v).image (fun i => i-l)
  have k (l) : (loss l).card ≤ 2 := card_image_le.trans low
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < (univ \ (loss b ∪ loss c)).card by
    have := card_union_le (loss b) (loss c)
    have := k b
    have := k c
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega)
  have send (l) (n : i ∉ loss l) : D.Adj (C (i+l)) v := by
    apply (h.c.join _ vu _).resolve_left
    intro e
    exact n (mem_image.mpr ⟨i+l,(memSites ..).mpr e,add_sub_cancel_right ..⟩)
  have m := send b (fun g => (mem_sdiff.mp a).2 (mem_union_left _ g))
  have n := send c (fun g => (mem_sdiff.mp a).2 (mem_union_right _ g))
  let a' : Fin 5 := if T.Adj p x then 0 else 1
  let d : Fin 5 := if T.Adj q j then 2 else 3
  have distinct : a' ≠ b ∧ a' ≠ c ∧ a' ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    unfold a' b c d;split_ifs <;> decide
  have f : (T.Adj p x → D.Adj (C (i+a')) (C (i+b))) ∧
      (T.Adj x p → D.Adj (C (i+b)) (C (i+a'))) := by
    constructor
    · intro e;simpa [a',b,e] using h.c.arc i
    intro e;simpa [a',b,h.ht.1 _ _ e] using h.c.arc i
  have g : (T.Adj q j → D.Adj (C (i+d)) (C (i+c))) ∧
      (T.Adj j q → D.Adj (C (i+c)) (C (i+d))) := by
    have eq : (2 : Fin 5)+1 = 3 := by decide
    constructor
    · intro e;simpa [d,c,e,add_assoc,eq] using h.c.arc (i+2)
    intro e;simpa [d,c,h.ht.1 _ _ e,add_assoc,eq] using h.c.arc (i+2)
  obtain ⟨u,z,ne⟩ := exists_mem_ne (show 1 < (afford D C U (i+a')).card by
    have := affordAll h (i+a');omega) v
  obtain ⟨w,y⟩ := card_pos.mp (show 0 < (afford D C U (i+d) \ {u,v}).card by
    have := affordAll h (i+d)
    have l := le_card_sdiff ({u,v} : Finset V) (afford D C U (i+d))
    simp [ne] at l;omega)
  obtain ⟨y,o⟩ := mem_sdiff.mp y
  obtain ⟨z,l⟩ := mem_filter.mp z
  obtain ⟨y,r⟩ := mem_filter.mp y
  refine ⟨i+a',i+b,i+c,i+d,?_,?_,?_,?_,?_,?_,f.1,f.2,g.1,g.2,
    u,(mem_sdiff.mp z).1,v,vu,w,(mem_sdiff.mp y).1,ne,?_,?_,l,m,n,r⟩ <;>
    simp only [mem_insert,mem_singleton,ne_eq,add_right_inj] at * <;> grind


theorem sevenThree [keyTour : Fact TournamentInput] (h : Nine D T U C) (hk : k = 7) (s : (ends T).card = 3)
    (heavy : ∃ i ∈ ends T, 2 ≤ (preds T i).card) : False := by
  by_cases rev : ∃ z p, Bundle T {z} p false
  · obtain ⟨z,p,t⟩ := rev
    exact twoInner h (by omega) s.ge (by omega) (smallLight h hk s (reverseHigh h hk t)).1
  push Not at rev
  have cap := sevenDegree h hk s heavy rev
  obtain ⟨z,p,l⟩ := h.leaf
  have e : T.Adj p z := l.sense _ rfl
  have zp := (shadow h.ht e).ne.symm
  have leaf : adjacent T z = {p} := by
    ext j;rw [nearEq h.ht,mem_singleton];exact l.leaf _ rfl _
  let A : Finset (Fin k) := {p,z}
  have a : A.card = 2 := by simp [A,zp.symm]
  have b : Rope T A z p := by
    refine ⟨by simp [A],by simp [A],(nearEq h.ht ..).mpr (shadow h.ht e),?_⟩
    intro i m n j t
    have eq : i = z := mem_singleton.mp ((mem_insert.mp m).resolve_left n)
    rw [eq,leaf,mem_singleton] at t; simp [A,t]
  obtain ⟨x,nx,ap,r⟩ := advance h.ht cap b (by omega)
  have c := card_insert_of_notMem nx
  obtain ⟨y,ny,ax,u⟩ := advance h.ht cap r (by omega)
  have d := card_insert_of_notMem ny
  obtain ⟨j,nj,ay,vv⟩ := advance h.ht cap u (by omega)
  have cnt := card_insert_of_notMem nj
  obtain ⟨v,nv,aj,r4⟩ := advance h.ht cap vv (by omega)
  have cv := card_insert_of_notMem nv
  obtain ⟨w,nw,av,q⟩ := advance h.ht cap r4 (by omega)
  have size := card_insert_of_notMem nw
  have all : insert w (insert v (insert j (insert y (insert x A)))) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  simp only [A,mem_insert,mem_singleton,not_or] at nx ny nj nv nw
  have cover (i : Fin k) : i = w ∨ i = v ∨ i = j ∨ i = y ∨ i = x ∨ i = p ∨ i = z := by
    have t : i ∈ insert w (insert v (insert j (insert y (insert x A)))) := by rw [all];exact mem_univ _
    simpa [A] using t
  have aw : adjacent T w = {v} := by
    ext i
    rw [mem_singleton]
    refine ⟨?_,fun t => t.symm ▸ q.2.2.1⟩
    intro m
    have edge := (nearEq h.ht ..).mp m
    have n := edge.ne
    have t := (nearEq h.ht ..).mpr edge.symm
    rcases cover i with a|a|a|a|a|a|a
    · exact (n a.symm).elim
    · exact a
    · rw [a,aj] at t;simp at t;grind
    · rw [a,ay] at t;simp at t;grind
    · rw [a,ax] at t;simp at t;grind
    · rw [a,ap] at t;simp at t;grind
    rw [a,leaf] at t;simp at t;grind
  have e' : T.Adj v w := by
    have t := (nearEq h.ht ..).mp q.2.2.1
    rcases ((fromRel_adj ..).mp t).2 with g|g
    · apply False.elim
      apply rev w v
      refine ⟨Set.singleton_nonempty _,(Ne.symm nw.1),?_,fun a m => by obtain rfl := Set.mem_singleton_iff.mp m;exact g⟩
      intro a m u
      obtain rfl := Set.mem_singleton_iff.mp m
      rw [← nearEq h.ht,aw,mem_singleton]
    exact g
  by_cases yy : T.Adj y x
  · exact tip h (by omega) cap zp (Ne.symm nx.2) (Ne.symm nx.1) ny.1 ny.2.1 ny.2.2 leaf ap ax yy e
  by_cases yj : T.Adj y j
  · exact tip h (by omega) cap nw.1 nw.2.1 nv.1 (Ne.symm nj.1) (Ne.symm nv.2.1) (Ne.symm nw.2.2.1)
      aw (av.trans (pair_comm ..)) (aj.trans (pair_comm ..)) yj e'
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,px,xp,vj,jv,U₀,h₀,U₁,h₁,U₂,h₂,n01,n02,n12,r0,r1,r2,r3⟩ :=
    pathRoom (p:=p) (x:=x) (j:=j) (q:=v) h
  let f (i : Fin k) := if i=z then U₀ else if i=p then C a else if i=x then C b else
    if i=y then U₁ else if i=j then C c else if i=v then C d else U₂
  have fz : f z = U₀ := by simp [f]
  have fp : f p = C a := by simp [f,zp.symm]
  have fx : f x = C b := by simp [f,nx.1,nx.2]
  have fy : f y = U₁ := by simp [f,ny.1,ny.2.1,ny.2.2]
  have fj : f j = C c := by simp [f,nj.1,nj.2.1,nj.2.2.1,nj.2.2.2]
  have fv : f v = C d := by simp [f,nv.1,nv.2.1,nv.2.2.1,nv.2.2.2.1,nv.2.2.2.2]
  have fw : f w = U₂ := by simp [f,nw.1,nw.2.1,nw.2.2.1,nw.2.2.2.1,nw.2.2.2.2.1,nw.2.2.2.2.2]
  apply h.bad
  refine ⟨f,?_,?_⟩
  · have inj := h.c.inj
    have nab := mt (@inj a b) ab
    have nac := mt (@inj a c) ac
    have nad := mt (@inj a d) ad
    have nbc := mt (@inj b c) bc
    have nbd := mt (@inj b d) bd
    have ncd := mt (@inj c d) cd
    have co (i) : C i ≠ U₀ ∧ C i ≠ U₁ ∧ C i ≠ U₂ := by
      have := h.c.out i
      grind
    intro i t m
    have := cover t
    have := co a
    have := co b
    have := co c
    have := co d
    rcases cover i with g|g|g|g|g|g|g <;> grind
  intro i t m
  have mem := (nearEq h.ht ..).mpr (shadow h.ht m)
  have g := h.ht.1 _ _ e
  have g' := h.ht.1 _ _ e'
  rcases cover i with eq|eq|eq|eq|eq|eq|eq <;>
    simp only [eq,aw,av,aj,ay,ax,ap,leaf,mem_singleton,mem_insert] at mem <;> grind

end BurrGA.Zeta

namespace BurrGA.Zeta
open Finset SimpleGraph BurrGA.Alfa BurrGA.Beta BurrGA.Gama BurrGA.Delta BurrGA.Epsilon
open BurrGA
open scoped Classical
variable {V I : Type} {k : ℕ} {D : Digraph V} {T : Digraph (Fin k)}
variable {U H X Y : Finset V} {C : Fin 5 → V} {z p i j w : Fin k}
variable {A B S K : Finset (Fin k)} {f g : Fin k → V}

variable [Fintype V]

theorem impossible [keyTour : Fact TournamentInput] (h : Nine D T U C) : False := by
  have k6 := (facts h).2.2.2.2.2
  obtain ⟨z,p,e⟩ := h.leaf
  have arc : T.Adj p z := e.sense _ rfl
  have lt : (ends T).card < k := by
    simpa using card_lt_card (show ends T ⊂ univ from ⟨subset_univ _,fun w => notEnd arc (w (mem_univ _))⟩)
  by_cases st : (ends T).card = k-1
  · exact sixStar h k6 st
  by_cases ks : k = 6
  · by_cases t : (ends T).card = 4
    · exact sixFour h ks t
    exact sixSmall h ks (by omega)
  by_cases small : (ends T).card ≤ 2
  · exact few h (by omega) small
  by_cases pair : (ends T).card = k-2
  · exact twoCase h (by omega) pair
  by_cases t : (ends T).card ≤ 4
  · by_cases big : 8 ≤ k
    · exact middle h big (by omega) t
    by_cases light : ∀ i ∈ ends T, (preds T i).card ≤ 1
    · exact twoInner h (by omega) (by omega) t light
    push Not at light
    have heavy : ∃ i ∈ ends T, 2 ≤ (preds T i).card := light
    by_cases sr : (ends T).card = 3
    · exact sevenThree h (by omega) sr heavy
    exact sevenFour h (by omega) (by omega) heavy
  by_cases hk : 9 ≤ k
  · exact five h hk (by omega)
  by_cases light : ∀ i ∈ ends T, (preds T i).card ≤ 1
  · exact fiveLight h (by omega) (by omega) light
  push Not at light
  have := fullCount D C U
  have := h.price
  have := h.sz
  exact terminalTwo h (by omega) (by omega) light (by omega)

theorem nineExact [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (leaf : Bundle T {z} p true) (hk : 3 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : U.card = 2*k-5)
    (cheap : bill D C U + (zeroes D C U).card ≤ 9) : ContainsSubdigraph D T := by
  by_contra bad
  exact impossible (T := T) (D := D) (U := U) (C := C)
    ⟨ht,o,bad,c,tr,sz,⟨z,p,leaf⟩,cheap,hk⟩

theorem nine [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (leaf : Bundle T {z} p true) (hk : 2 ≤ k)
    (c : Ring D U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (cheap : bill D C U + (zeroes D C U).card ≤ 9) : ContainsSubdigraph D T := by
  obtain ⟨X,sub,b⟩ := exists_subset_card_eq sz
  have h : Ring D X C := ⟨c.inj,fun i m => c.out i (sub m),c.arc,fun _ m => c.join _ (sub m)⟩
  by_cases small : k = 2
  · obtain ⟨q,t⟩ := pairInfo h (restrictTour tr sub) o 0
    obtain ⟨f,i,_,e⟩ := place hk ht (by omega : (pair C X 0).card = 2*k-2) q
    exact ⟨f,i,e⟩
  apply nineExact ht o leaf (by omega) h (restrictTour tr sub) b
  exact le_trans (Nat.add_le_add (sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _))
    (card_le_card (filter_subset_filter _ sub))) cheap

theorem bothNine [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (o : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    {b : Bool} (leaf : Bundle T {z} p b) (hk : 2 ≤ k)
    (c : Ring (turned D b) U C) (tr : Tour D.Adj U) (sz : 2*k-5 ≤ U.card)
    (cheap : bill (turned D b) C U + (zeroes (turned D b) C U).card ≤ 9) :
    ContainsSubdigraph D T := by
  have ht' : IsOrientedTree (turned T b) :=
    ⟨turnedAsym ht.1 b,by rw [sameShadow];exact ht.2⟩
  have f : Bundle (turned T b) {z} p true :=
    ⟨leaf.ne,leaf.root,by rw [sameShadow];exact leaf.leaf,leaf.sense⟩
  obtain ⟨g,gi,ge⟩ := nine ht' (turnedAsym o b) f hk c (reverseTour tr b) sz cheap
  refine ⟨g,gi,?_⟩
  cases b
  · exact fun i j => ge j i
  exact ge

def Checkpoints (D : Digraph V) (T : Digraph (Fin k)) :=
  (∀ r A B, Pivot T r A B → ∀ (U : Finset V), Tour D.Adj U →
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    A.card+(SumnerCut.outLeaves (flip T.Adj) A).card ≤ a+1 →
    B.card+(SumnerCut.outLeaves T.Adj B).card ≤ b+1 → U.card+1 < a+b) ∧
  ∀ (b : Bool) (z p : Fin k), Bundle T {z} p b → ∀ U : Finset V, ∀ C : Fin 5 → V,
    Ring (turned D b) U C → Tour D.Adj U → 2*k-5 ≤ U.card →
    10 ≤ bill (turned D b) C U + (zeroes (turned D b) C U).card

theorem checkpoints [keyTour : Fact TournamentInput] (ht : IsOrientedTree T) (hk : 2 ≤ k) (o : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (bad : ¬ContainsSubdigraph D T) : Checkpoints D T := by
  constructor
  · intro r A B p U tr a b ha hb la lb
    by_contra! sz
    exact bad (double ht tr p ha hb sz la lb)
  intro b z p l U C r t sz
  by_contra! n
  exact bad (bothNine ht o l hk r t sz (by omega))
end BurrGA.Zeta
