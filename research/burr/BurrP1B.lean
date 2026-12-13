import Burr
import Full28
import Mathlib.Combinatorics.Hall.Finite

/-!
Burr P1B, @rafajero. Partial results only. Lean 4.33.1.
Use the two submissions below as modules Burr and Full28, respectively,
with their corresponding OMAStatements modules as supplied by the repository.
https://github.com/rafajero/open-math-agents/blob/a377dc70e731f5871f580a3c40e4b72afca10e5c/reductions/opg-oriented-trees-in-n-chromatic-digraphs.R3.lean
https://github.com/rafajero/open-math-agents/blob/307672645cd65c45d380074ec5e85167f630b77a/proofs/wp-sumner-s-conjecture.lean
The reduction was checked separately by the official checker, PR #287158.
The argument for the Paley obstruction below uses two finite calculations.
-/

/- Apply the verified relation version of Sumner, PR #286846, to the Burr reduction. -/
namespace BurrP1
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3

theorem sumnerInstance : H1 := by
  intro k hk R h0 h1 h2 T ht
  exact OMA.solution k hk R ⟨h0,h1,h2⟩ T.Adj ⟨fun i h => ht.1 i i h h,ht.1,ht.2⟩

theorem blockTheorem {k : ℕ} (hk : 2 ≤ k)
    {V : Type} (D : Digraph V) (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (R : Fin (2*k-2) → Fin (2*k-2) → Prop)
    (h0 : ∀ i, ¬ R i i) (h1 : ∀ i j, i ≠ j → R i j ∨ R j i)
    (h2 : ∀ i j, R i j → ¬R j i)
    (p : Fin (2*k-2)) (B : Fin (2*k-2) → Set V)
    (ne : ∀ i, (B i).Nonempty) (sep : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (step : ∀ i j, i ≠ j → i ≠ p → ∀ y ∈ B j, ∃ x ∈ B i,
      (R i j → D.Adj x y) ∧ (R j i → D.Adj y x)) :
    ContainsSubdigraph D T :=
  viaBlocks sumnerInstance hk D T ht R h0 h1 h2 p B ne sep step

#print axioms sumnerInstance
#print axioms blockTheorem
end BurrP1

open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
theorem BurrP1.burr_of_residual : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3.H2 → type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main :=
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3.main BurrP1.sumnerInstance
#print axioms liftTree
#print axioms viaBlocks
#print axioms prunedTree
#print axioms blocked
#print axioms inducedShadow
#print axioms placeCore
#print axioms orientHost
#print axioms critical
#print axioms OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3.main
#print axioms BurrP1.burr_of_residual
#check BurrP1.burr_of_residual

/- Hall conditions for every fixed core embedding. -/
namespace BurrP1
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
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

#print axioms extend_iff_hall
#print axioms tight_defect
#print axioms defect_at_core
end BurrP1

/- A second use of Sumner. Embedding into a transitive tournament supplies
   a topological ordering. Two forests of prescribed sizes can then be
   placed independently on opposite sides of a complete directed cut. -/
namespace BurrP1
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open SimpleGraph Finset
open scoped Classical

theorem initial_part {k : ℕ} (hk : 2 ≤ k) (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (a : ℕ) (ha : a ≤ k) :
    ∃ S : Set (Fin k), S.ncard = a ∧ ∀ i j, T.Adj i j → j ∈ S → i ∈ S := by
  classical
  obtain ⟨f,_,ord⟩ := sumnerInstance k hk (· < ·) lt_irrefl
    (fun _ _ h => lt_or_gt_of_ne h) (fun _ _ h => not_lt_of_ge h.le) T ht
  induction a with
  | zero => exact ⟨∅,Set.ncard_empty _,fun _ _ _ h => h.elim⟩
  | succ a ih =>
    obtain ⟨S,hs,down⟩ := ih (by omega)
    have c := Set.ncard_compl S
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at c
    obtain ⟨x,hx⟩ := (Set.ncard_pos (s := Sᶜ)).mp (by omega)
    obtain ⟨v,hv,low⟩ := (univ.filter fun i => i ∉ S).exists_min_image f
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨insert v S,?_,?_⟩
    · rw [Set.ncard_insert_of_notMem (mem_filter.mp hv).2,hs]
    · rintro i j e (rfl | hj)
      · apply Set.mem_insert_of_mem
        by_contra hi
        exact (not_lt_of_ge (low i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (ord i _ e)
      · exact Set.mem_insert_of_mem _ (down i j e hj)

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

theorem directed_join {k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (sz : a + b = k)
    (A B : Set V) (dis : Disjoint A B) (all : ∀ x ∈ A, ∀ y ∈ B, D.Adj x y)
    (ua : universalAt D A a) (ub : universalAt D B b)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  classical
  obtain ⟨S,card,down⟩ := initial_part (by omega) T ht a (by omega)
  have card' : Sᶜ.ncard = b := by
    rw [Set.ncard_compl S,Nat.card_eq_fintype_card,Fintype.card_fin]
    omega
  obtain ⟨f,fi,fa,fe⟩ := forest_part D T ht S card ha A ua
  obtain ⟨g,gi,gb,ge⟩ := forest_part D T ht Sᶜ card' hb B ub
  let h (i) := if hi : i ∈ S then f ⟨i,hi⟩ else g ⟨i,hi⟩
  have diff (i : ↥S) (j : ↥Sᶜ) : f i ≠ g j :=
    fun eq => Set.disjoint_left.mp dis (fa i) (eq.symm ▸ gb j)
  refine ⟨h,?_,?_⟩
  · intro i j eq
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [h,dif_pos,hi,hj] at eq
    · exact congrArg Subtype.val (fi eq)
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    · exact congrArg Subtype.val (gi eq)
  · intro i j arc
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [h,dif_pos,hi,hj]
    · exact fe _ _ arc
    · exact all _ (fa _) _ (gb _)
    · exact (hi (down i j arc hj)).elim
    · exact ge _ _ arc

theorem universal_one (A : Set V) (ha : A.Nonempty) : universalAt D A 1 := by
  obtain ⟨x,hx⟩ := ha
  intro U ht
  refine ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _,fun _ => hx,?_⟩
  intro i j arc
  obtain rfl := Subsingleton.elim i j
  exact (ht.1 _ _ arc arc).elim

theorem universal_tournament {m : ℕ} (hm : 2 ≤ m) (A : Set V)
    (v : Fin (2*m-2) → V) (vi : Function.Injective v) (va : ∀ i, v i ∈ A)
    (o : ∀ i j, D.Adj (v i) (v j) → ¬D.Adj (v j) (v i))
    (c : ∀ i j, i ≠ j → D.Adj (v i) (v j) ∨ D.Adj (v j) (v i)) :
    universalAt D A m := by
  intro T ht
  obtain ⟨g,gi,ge⟩ := sumnerInstance m hm (fun i j => D.Adj (v i) (v j))
    (fun i e => o i i e e) c o T ht
  exact ⟨v ∘ g,vi.comp gi,fun _ => va _,ge⟩

/-- Saving one vertex over the full tournament threshold when there is a
source or sink. The tree need not have a leaf of the corresponding sign. -/
theorem extreme_tournament {k : ℕ} (hk : 3 ≤ k) (x : V) (A : Set V) (hx : x ∉ A)
    (v : Fin (2*(k-1)-2) → V) (vi : Function.Injective v) (va : ∀ i, v i ∈ A)
    (o : ∀ i j, D.Adj (v i) (v j) → ¬D.Adj (v j) (v i))
    (c : ∀ i j, i ≠ j → D.Adj (v i) (v j) ∨ D.Adj (v j) (v i))
    (dir : (∀ y ∈ A, D.Adj x y) ∨ (∀ y ∈ A, D.Adj y x))
    (T : Digraph (Fin k)) (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  have ua := universal_tournament D (m := k-1) (by omega) A v vi va o c
  have ux := universal_one D {x} (Set.singleton_nonempty x)
  have dis : Disjoint {x} A := Set.disjoint_singleton_left.mpr hx
  rcases dir with h|h
  · exact directed_join D (a := 1) (b := k-1) (by omega) (by omega) (by omega)
      {x} A dis (by rintro _ rfl; exact h) ux ua T ht
  · exact directed_join D (a := k-1) (b := 1) (by omega) (by omega) (by omega)
      A {x} dis.symm (by rintro y hy _ rfl; exact h y hy) ua ux T ht

/-- Sufficient for an induction on k. No colour inequality is needed
between the two sides apart from their own smaller Burr thresholds. -/
theorem split_of_chromatic [Fintype V] {k a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (sz : a+b=k) (smaller : ∀ m < k, 2 ≤ m →
      ∀ (U : Type) [Fintype U] (E : Digraph U),
        ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber →
        ∀ F : Digraph (Fin m), IsOrientedTree F → ContainsSubdigraph E F)
    (A B : Set V) (neA : A.Nonempty) (neB : B.Nonempty) (dis : Disjoint A B)
    (all : ∀ x ∈ A, ∀ y ∈ B, D.Adj x y)
    (ca : ((2*a-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber)
    (cb : ((2*b-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce B).chromaticNumber)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T) : ContainsSubdigraph D T := by
  classical
  have atSide (m : ℕ) (hm : 0 < m) (lt : m < k) (S : Set V) (ne : S.Nonempty)
      (chi : ((2*m-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce S).chromaticNumber) :
      universalAt D S m := by
    by_cases e : m = 1
    · subst m; exact universal_one D S ne
    let E : Digraph ↥S := ⟨fun i j => D.Adj i.val j.val⟩
    have ce : ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
      change _ ≤ (fromRel (fun i j : ↥S => D.Adj i.val j.val)).chromaticNumber
      rwa [inducedShadow]
    intro F tr
    obtain ⟨g,gi,ge⟩ := smaller m lt (by omega) ↥S E ce F tr
    exact ⟨fun i => (g i).val,fun _ _ eq => gi (Subtype.ext eq),fun i => (g i).property,ge⟩
  exact directed_join D ha hb sz A B dis all (atSide a ha (by omega) A neA ca)
    (atSide b hb (by omega) B neB cb) T ht

#print axioms initial_part
#print axioms complete_forest
#print axioms forest_part
#print axioms directed_join
#print axioms universal_one
#print axioms universal_tournament
#print axioms extreme_tournament
#print axioms split_of_chromatic
end BurrP1

/- Finite part of the obstruction to solving R3.H2 by excluding all degree
   witnesses. Translate the first deleted vertex to 0 modulo 11. -/
namespace BurrP1.Paley11
def hit (x y : Fin 11) : Nat :=
  match (y.val+11-x.val)%11 with
  | 1 | 3 | 4 | 5 | 9 => 1
  | _ => 0

set_option maxHeartbeats 2000000 in
theorem pair : ∀ a : Fin 11, ∃ x : Fin 11,
    x ≠ 0 ∧ x ≠ a ∧ hit x 0 + hit x a < 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem four : ∀ a b c : Fin 11, ∃ x : Fin 11,
    x ≠ 0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ hit x 0 + hit x a + hit x b + hit x c < 2 := by
  decide +kernel
#print axioms pair
#print axioms four
end BurrP1.Paley11
