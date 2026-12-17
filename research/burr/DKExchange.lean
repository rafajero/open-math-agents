import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
/- Burr P6 DH • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. Self-contained continuation of DGPair.
   New section begins at offers. See expandThree, fiveChain and expandFork. -/

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

/- Burr P5 DG by Rafael Jerônimo de Lima e Silva with Codex.
   Standalone research module for the merged reduction by @zxcipo753.
   The next helpers are reused from our H1 (bef817c), DEHall (5227d1a)
   and DFFan (e6400f7). New results begin at readyEdge. -/
namespace OutwardChain
open scoped Classical
variable {k : ℕ}
set_option maxHeartbeats 1200000 in
lemma parents {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) :
    (∀ x, ¬ T.Adj x r) ∧ ∀ x y z, T.Adj x z → T.Adj y z → x=y := by
  let R (x y : Fin k) := T.Adj y x
  let G := fromRel R
  have symm : G = fromRel T.Adj := by
    ext x y
    simp only [G,fromRel_adj,R,or_comm]
  have gt : G.IsTree := symm.symm ▸ tree.2
  let L x := univ.filter (R x)
  have sum : (∑ x, (L x).card)+1=k := by
    have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees R
      (fun x y => tree.1 y x) univ
    change (∑ x, (univ.filter (G.Adj x)).card) = 2*∑ x, (L x).card at a
    have w (x : Fin k) : (univ.filter (G.Adj x)).card = G.degree x := by
      rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    simp only [w] at a
    have b := gt.card_edgeFinset
    rw [Fintype.card_fin] at b
    have d := G.sum_degrees_eq_twice_card_edges
    omega
  let need x := if x=r then 0 else 1
  have lower (x) : need x ≤ (L x).card := by
    unfold need
    split
    · exact Nat.zero_le _
    next ne =>
      obtain ⟨y,_,e⟩ := (root x).cases_tail.resolve_left ne
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have total : (∑ x, need x)+1=k := by
    have e := sum_erase_add univ need (mem_univ r)
    have a : (∑ x∈univ.erase r, need x) = (univ.erase r).card :=
      (sum_congr rfl (fun x hx => show need x = 1 from if_neg (mem_erase.mp hx).1)).trans
        (by simp)
    have b := card_erase_add_one (mem_univ r)
    rw [card_univ,Fintype.card_fin] at b
    have : need r=0 := if_pos rfl
    omega
  have tight (x) : (L x).card ≤ need x := by
    by_contra! gt'
    have := sum_lt_sum (s:=univ) (fun z _ => lower z) ⟨x,mem_univ x,gt'⟩
    omega
  constructor
  · intro x edge
    have z := tight r
    have t : 0 < (L r).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,edge⟩⟩
    rw [show need r=0 from if_pos rfl] at z
    omega
  intro x y z e h
  exact card_le_one.mp ((tight z).trans (by unfold need;split <;> omega)) x (mem_filter.mpr ⟨mem_univ _,e⟩)
    y (mem_filter.mpr ⟨mem_univ _,h⟩)

set_option maxHeartbeats 1200000 in
lemma rootLive {T : Digraph (Fin k)} (hk : 2 ≤ k) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) : r∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
  have other : ∃ v : Fin k, r ≠ v := by
    by_cases z : r.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have : r.val=1 := congrArg Fin.val e;omega⟩
    exact ⟨⟨0,by omega⟩,fun e => z (congrArg Fin.val e)⟩
  obtain ⟨v,hv⟩ := other
  obtain ⟨w,e,_⟩ := (root v).cases_head.resolve_left hv
  exact mem_filter.mpr ⟨mem_univ _,w,e⟩

end OutwardChain

namespace OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
def Core (A : V → V → Prop) (T : Digraph (Fin k)) (g : Fin k → V) :=
  Set.InjOn g (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T : Set (Fin k)) ∧
    ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T → A (g i) (g j)

abbrev Leaves (T : Digraph (Fin k)) := ↥((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)ᶜ : Finset (Fin k))
end OutwardCuts

namespace OutwardFan
open OutwardChain OutwardCuts
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k d : ℕ}

noncomputable def deg (A : V → V → Prop) (x : V) := (univ.filter (A x)).card

set_option maxHeartbeats 1200000 in
/-- A directed edge only needs to be paid for if the two palettes can meet. -/
theorem intervals (ori : ∀ x y, A x y → ¬ A y x) {p : ℕ} (hp : 0 < p)
    (lo hi : V → ℕ) (cap : ∀ x, hi x < p)
    (cost : ∀ x, lo x + 2 * (univ.filter (fun y =>
      A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y)).card ≤ hi x) :
    (fromRel A).Colorable p := by
  let R (x y : V) := A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y
  have anti (x y) (h : R x y) (g : R y x) := ori _ _ h.1 g.1
  let L (x : V) := univ.filter fun i : Fin p => lo x ≤ i.val ∧ i.val ≤ hi x
  have bound (U : Finset V) (x : V) : 2 * (U.filter (R x)).card < (L x).card := by
    have sub : Ico (lo x) (hi x + 1) ⊆ (L x).image Fin.val := by
      intro i h
      obtain ⟨l,u⟩ := mem_Ico.mp h
      have := cap x
      exact mem_image.mpr ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,l,by change i ≤ hi x;omega⟩,rfl⟩
    have hc := (card_le_card sub).trans card_image_le
    rw [Nat.card_Ico] at hc
    have c : lo x + 2 * (univ.filter (R x)).card ≤ hi x := cost x
    have := card_le_card (filter_subset_filter (R x) (subset_univ U))
    omega
  have sparse (U : Finset V) (_ : U ⊆ univ) (ne : U.Nonempty) :
      ∃ x ∈ U, (U.filter ((fromRel R).Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (bound U x).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees R anti U).symm
  obtain ⟨f,mem,diff⟩ :=
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor (fromRel R) hp L univ sparse
  have sep (x y) (e : A x y) (eq : f x = f y) : False := by
    have a := (mem_filter.mp (mem x (mem_univ _))).2
    have b := (mem_filter.mp (mem y (mem_univ _))).2
    rw [eq] at a
    have ne : x ≠ y := by rintro rfl;exact ori x x e e
    exact diff x (mem_univ _) y (mem_univ _) ⟨ne,Or.inl ⟨e,b.1.trans a.2,a.1.trans b.2⟩⟩ eq
  refine ⟨Coloring.mk f ?_⟩
  intro x y adj eq
  rcases ((fromRel_adj _ _ _).mp adj).2 with h | h
  · exact sep x y h eq
  exact sep y x h eq.symm

noncomputable def tier (A : V → V → Prop) (k : ℕ) (x : V) (i : ℕ) :=
  univ.filter fun y => A x y ∧ k ≤ deg A y + i + 2

def Ready (A : V → V → Prop) (k d : ℕ) (x : V) :=
  k ≤ deg A x + 2 ∧ ∀ i < d, i < (tier A k x i).card

set_option maxHeartbeats 1200000 in
/-- The first failed threshold pays for every outgoing edge to an overlapping
palette. A ready vertex can even be required to have a tall predecessor. -/
theorem fanRoot (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (hd : d ≤ k-2) :
    ∃ u x, k ≤ deg A u + 2 ∧ A u x ∧ Ready A k d x := by
  by_contra no
  have chooseCut (x : V) : ∃ i : ℕ, i ≤ k-2 ∧
      (k ≤ deg A x + 2 → ¬ Ready A k d x → i < d ∧ (tier A k x i).card ≤ i) := by
    by_cases h : k ≤ deg A x + 2 ∧ ¬ Ready A k d x
    · have hn : ¬ ∀ i < d, i < (tier A k x i).card := fun a => h.2 ⟨h.1,a⟩
      push Not at hn
      obtain ⟨i,hi,he⟩ := hn
      exact ⟨i,by omega,fun _ _ => ⟨hi,he⟩⟩
    exact ⟨0,Nat.zero_le _,fun t r => (h ⟨t,r⟩).elim⟩
  choose a ha using chooseCut
  let lo (x : V) := if k ≤ deg A x + 2 then (if Ready A k d x then 0 else 1)
    else 2*(k-2-deg A x)
  let hi (x : V) := if k ≤ deg A x + 2 then (if Ready A k d x then 0 else 2*a x+1)
    else 2*k-4
  let paid (x : V) := univ.filter fun y => A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y
  have cap (x : V) : hi x < 2*k-3 := by
    unfold hi
    split
    next tx =>
      split
      · omega
      next nx => have := (ha x).2 tx nx;omega
    omega
  have cost (x : V) : lo x + 2 * (paid x).card ≤ hi x := by
    by_cases tx : k ≤ deg A x + 2
    · by_cases rx : Ready A k d x
      · have nil : paid x = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          intro y h
          obtain ⟨_,e,le,_⟩ := mem_filter.mp h
          simp only [hi,if_pos tx,if_pos rx,lo] at le
          split at le
          next ty =>
            split at le
            next ry => exact no ⟨x,y,tx,e,ry⟩
            omega
          omega
        simp [nil,lo,hi,tx,rx]
      have sub : paid x ⊆ tier A k x (a x) := by
        intro y h
        obtain ⟨hy,e,le,_⟩ := mem_filter.mp h
        simp only [hi,if_pos tx,if_neg rx,lo] at le
        refine mem_filter.mpr ⟨hy,e,?_⟩
        split at le <;> omega
      have := (card_le_card sub).trans ((ha x).2 tx rx).2
      simp only [lo,hi,if_pos tx,if_neg rx]
      omega
    have h : (paid x).card ≤ deg A x :=
      card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
    simp only [lo,hi,if_neg tx]
    omega
  have col := intervals ori (p := 2*k-3) (by omega) lo hi cap cost
  have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ 2*k-3 := by exact_mod_cast h
  omega

set_option maxHeartbeats 1200000 in
/-- Pick the children in order from nested lists by Hall. -/
theorem selectFan {x : V} (rx : Ready A k d x) :
    ∃ f : Fin d → V, Function.Injective f ∧
      ∀ i, A x (f i) ∧ k ≤ deg A (f i) + i.val + 2 := by
  let F (i : Fin d) := tier A k x i.val
  have hall (S : Finset (Fin d)) : S.card ≤ (S.biUnion F).card := by
    by_cases live : S.Nonempty
    · obtain ⟨i,hi,top⟩ := S.exists_max_image Fin.val live
      have sz : S.card ≤ i.val + 1 := by
        have ht := card_le_card_of_injOn (s := S) (t := range (i.val+1)) Fin.val
          (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (top j hj))) Fin.val_injective.injOn
        rwa [card_range] at ht
      have sub : F i ⊆ S.biUnion F := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      have num : i.val+1 ≤ (F i).card := rx.2 i.val i.isLt
      exact sz.trans (num.trans (card_le_card sub))
    · rw [not_nonempty_iff_eq_empty.mp live,card_empty];exact Nat.zero_le _
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  exact ⟨f,inj,fun i => (mem_filter.mp (mem i)).2⟩

variable {T : Digraph (Fin k)} {r : Fin k} {g : Fin k → V}

set_option maxHeartbeats 1200000 in
/-- Internal images consume at most c−1 exits, and at most c−2 at a
vertex which already has a predecessor. -/
theorem outside (ori : ∀ x y, A x y → ¬ A y x)
    (S : Finset V) {x : V} (hx : x ∈ S) (n : ℕ)
    (save : n = 1 ∨ (n = 2 ∧ ∃ y ∈ S, A y x)) :
    deg A x + n ≤ (univ.filter fun z => z ∉ S ∧ A x z).card + S.card := by
  let F := univ.filter fun z => z ∉ S ∧ A x z
  have sub : insert x (univ.filter (A x)) ⊆ F ∪ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact mem_union_right _ hx
    by_cases hS : z ∈ S
    · exact mem_union_right _ hS
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hS,(mem_filter.mp h).2⟩)
  have no : x ∉ univ.filter (A x) := fun e => ori _ _ (mem_filter.mp e).2 (mem_filter.mp e).2
  unfold deg
  change _ ≤ F.card + S.card
  rcases save with rfl|⟨rfl,y,hy,e⟩
  · have h := (card_le_card sub).trans (card_union_le _ _)
    rwa [card_insert_of_notMem no] at h
  have ne : y ≠ x := by rintro rfl;exact ori _ _ e e
  have ny : y ∉ univ.filter (A x) := fun h => ori _ _ e (mem_filter.mp h).2
  have h := (card_le_card (insert_subset (mem_union_right F hy) sub)).trans (card_union_le _ _)
  rw [card_insert_of_notMem (by simp [ne,ny]),card_insert_of_notMem no] at h
  omega

set_option maxHeartbeats 1200000 in
omit [Fintype V] in
/-- If every list has size at least M−d, and for
each i a different designated leaf has at least M−i choices, use Hall.
No hypotheses on intersections are needed. -/
theorem gradedHall {I : Type} [Fintype I] (F : I → Finset V)
    (floorAll : ∀ j, Fintype.card I ≤ (F j).card + d)
    (w : Fin d → I) (unique : Function.Injective w)
    (floorTop : ∀ i, Fintype.card I ≤ (F (w i)).card + i.val) :
    ∀ L : Finset I, L.card ≤ (L.biUnion F).card := by
  intro L
  by_contra! bad
  have cap (j) (hj : j ∈ L) : (F j).card < L.card :=
    (card_le_card (show F j ⊆ L.biUnion F from fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩)).trans_lt bad
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt bad)
  let e := Fintype.card I - L.card
  have top := card_le_univ L
  have ed : e < d := by
    have := floorAll j
    have := cap j hj
    unfold e
    omega
  let v (i : Fin (e+1)) := w ⟨i.val,by omega⟩
  have iv : Function.Injective v := by
    intro a b h
    exact Fin.ext (congrArg (fun x : Fin d => x.val) (unique h))
  have off : Set.MapsTo v (univ : Finset (Fin (e+1))) (Lᶜ : Finset I) := by
    intro a _
    apply mem_compl.mpr
    intro h
    have small := cap (v a) h
    have big : Fintype.card I ≤ (F (v a)).card + a.val := floorTop ⟨a.val,by omega⟩
    have := a.isLt
    unfold e at *
    omega
  have count := card_le_card_of_injOn v off iv.injOn
  rw [card_univ,Fintype.card_fin,card_compl] at count
  unfold e at count
  omega

set_option maxHeartbeats 1200000 in
theorem leafBound (ori : ∀ x y, A x y → ¬ A y x) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (ok : Core A T g)
    (j : Leaves T) {i : Fin k} (arc : T.Adj i j.val) {n : ℕ}
    (save : n = 1 ∨ (n = 2 ∧ ∃ p, T.Adj p i)) {q : ℕ}
    (big : k ≤ deg A (g i) + n + q) :
    Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g j).card + q := by
  let S := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image g
  have hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,j.val,arc⟩
  have gi : g i ∈ S := mem_image_of_mem _ hi
  have pay : n = 1 ∨ (n = 2 ∧ ∃ y ∈ S, A y (g i)) := by
    rcases save with one|⟨two,p,e⟩
    · exact .inl one
    exact .inr ⟨two,g p,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,i,e⟩),ok.2 _ _ e hi⟩
  have sub : (univ.filter fun z => z ∉ S ∧ A (g i) z) ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g j := by
    intro z hz
    obtain ⟨h,free,e⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨h,free,fun a ha => ?_⟩
    rw [(parents tree root).2 _ _ _ ha arc]
    exact e
  have room := outside ori S gi n pay
  have sz : S.card ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card := card_image_le
  have := card_le_card sub
  unfold Leaves
  rw [Fintype.card_coe,card_compl,Fintype.card_fin]
  omega

set_option maxHeartbeats 1200000 in
/-- The fan may have one further internal vertex before its centre.
The root, centre and each tip support arbitrary numbers of direct leaves. -/
theorem expandFan (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {b : Fin k} (stem : b = r ∨ T.Adj r b)
    (fan : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, i = r ∨ i = b ∨ T.Adj b i)
    (live : ∃ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, T.Adj b i) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let C := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).filter (T.Adj b)
  have prior := parents tree root
  have nz : C.Nonempty := by
    obtain ⟨i,hi,e⟩ := live
    exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  have pos := card_pos.mpr nz
  have spec (i) (hi : i ∈ C) : i ≠ b ∧ i ≠ r ∧ T.Adj b i := by
    have e := (mem_filter.mp hi).2
    exact ⟨by rintro rfl;exact tree.1 _ _ e e,by rintro rfl;exact prior.1 _ e,e⟩
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (mem_filter.mp i.property).1
    have no : j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
      intro ij
      rcases fan j ij with rfl|rfl|bj
      · exact prior.1 _ e
      · exact tree.1 _ _ (spec _ i.property).2.2 e
      exact (spec _ i.property).1 (prior.2 _ _ _ e bj)
    exact ⟨⟨j,mem_compl.mpr no⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (prior.2 _ _ _ h (edge j))
  have bc : b ∉ C := fun h => (spec _ h).1 rfl
  have bi : b ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    obtain ⟨i,_,e⟩ := live
    exact mem_filter.mpr ⟨mem_univ _,i,e⟩
  have sz : C.card ≤ k-2 := by
    have le := card_le_card (insert_subset bi (filter_subset (T.Adj b) (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)))
    rw [card_insert_of_notMem bc] at le
    obtain ⟨i,hi⟩ := nz
    have lt := card_lt_univ_of_notMem (mem_compl.mp (leaf ⟨i,hi⟩).property)
    rw [Fintype.card_fin] at lt
    omega
  obtain ⟨u,x,hu,ux,rx⟩ := fanRoot ori hk chi sz
  obtain ⟨f,inj,ff⟩ := selectFan rx
  let idx := C.equivFin
  let g (i : Fin k) := if h : i ∈ C then f (idx ⟨i,h⟩) else if i=b then x else u
  have gb : g b = x := by simp [g,bc]
  have gr (ne : r ≠ b) : g r = u := by
    have nr : r ∉ C := fun h => (spec r h).2.1 rfl
    simp [g,nr,ne]
  have gf (i : ↥C) : g i.val = f (idx i) := by simp [g,i.property]
  have off (i) (hi : i ∉ C) : g i = x ∨ g i = u := by
    simp only [g,dif_neg hi];split <;> simp
  have uxne : u ≠ x := by rintro rfl;exact ori _ _ ux ux
  have apart (i) (hi : i ∈ C) (j) (hj : j ∉ C) : g i ≠ g j := by
    have e : A x (g i) := by rw [gf ⟨i,hi⟩];exact (ff _).1
    intro eq
    rw [eq] at e
    rcases off _ hj with h|h
    · rw [h] at e;exact ori _ _ e e
    rw [h] at e;exact ori _ _ ux e
  have ok : Core A T g := by
    constructor
    · intro i hi j hj eq
      by_cases ci : i ∈ C
      · by_cases cj : j ∈ C
        · rw [gf ⟨i,ci⟩,gf ⟨j,cj⟩] at eq
          exact congrArg Subtype.val (idx.injective (inj eq))
        exact (apart _ ci _ cj eq).elim
      by_cases cj : j ∈ C
      · exact (apart _ cj _ ci eq.symm).elim
      have casesOff (t) (ht : t ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (ct : t ∉ C) : t = b ∨ t = r := by
        rcases fan _ ht with h|h|e
        · exact .inr h
        · exact .inl h
        exact (ct (mem_filter.mpr ⟨ht,e⟩)).elim
      simp only [g,dif_neg ci,dif_neg cj] at eq
      have := casesOff _ hi ci
      have := casesOff _ hj cj
      split_ifs at eq <;> grind
    intro i j e hj
    rcases fan _ hj with hr|hb|bj
    · subst j;exact (prior.1 _ e).elim
    · subst j
      rcases stem with h|h
      · subst b;exact (prior.1 _ e).elim
      have ne : r ≠ b := by rintro rfl;exact tree.1 _ _ h h
      rw [prior.2 _ _ _ e h,gr ne,gb]
      exact ux
    rw [prior.2 _ _ _ e bj,gb,gf ⟨j,mem_filter.mpr ⟨hj,bj⟩⟩]
    exact (ff _).1
  refine ⟨g,ok.1,ok.2,?_⟩
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g j).card + (idx i).val := by
    apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,b,(spec _ i.property).2.2⟩)
    rw [gf]
    have h := (ff (idx i)).2
    omega
  refine gradedHall (d := C.card) _ ?_ (fun i => leaf (idx.symm i))
    (ileaf.comp idx.symm.injective) ?_
  · intro j
    have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
    by_cases ci : i ∈ C
    · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
    have := rx.1
    rcases off _ ci with h|h <;> rw [h] <;> omega
  intro i
  simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))

end OutwardFan

/- Burr P5 DG. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Two ready centres and simultaneous graded representatives. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k d : ℕ}
set_option maxHeartbeats 1200000 in
theorem readyEdge (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (hd : d ≤ k-2) :
    ∃ u x, Ready A k d u ∧ A u x ∧ Ready A k d x := by
  by_contra no
  have chooseCut (x : V) : ∃ i : ℕ, i ≤ k-2 ∧
      (k ≤ deg A x + 2 → ¬ Ready A k d x → i < d ∧ (tier A k x i).card ≤ i) := by
    by_cases h : k ≤ deg A x + 2 ∧ ¬ Ready A k d x
    · have hn : ¬ ∀ i < d, i < (tier A k x i).card := fun a => h.2 ⟨h.1,a⟩
      push Not at hn
      obtain ⟨i,hi,he⟩ := hn
      exact ⟨i,by omega,fun _ _ => ⟨hi,he⟩⟩
    exact ⟨0,Nat.zero_le _,fun t r => (h ⟨t,r⟩).elim⟩
  choose a ha using chooseCut
  let lo (x : V) := if k ≤ deg A x + 2 then (if Ready A k d x then 0 else 1)
    else 2*(k-2-deg A x)
  let hi (x : V) := if k ≤ deg A x + 2 then (if Ready A k d x then 0 else 2*a x+1)
    else 2*k-4
  let paid (x : V) := univ.filter fun y => A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y
  have cap (x : V) : hi x < 2*k-3 := by
    unfold hi
    split
    next tx =>
      split
      · omega
      next nx => have := (ha x).2 tx nx;omega
    omega
  have cost (x : V) : lo x + 2 * (paid x).card ≤ hi x := by
    by_cases tx : k ≤ deg A x + 2
    · by_cases rx : Ready A k d x
      · have nil : paid x = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          intro y h
          obtain ⟨_,e,le,_⟩ := mem_filter.mp h
          simp only [hi,if_pos tx,if_pos rx,lo] at le
          split at le
          next ty =>
            split at le
            next ry => exact no ⟨x,y,rx,e,ry⟩
            omega
          omega
        simp [nil,lo,hi,tx,rx]
      have sub : paid x ⊆ tier A k x (a x) := by
        intro y h
        obtain ⟨hy,e,le,_⟩ := mem_filter.mp h
        simp only [hi,if_pos tx,if_neg rx,lo] at le
        refine mem_filter.mpr ⟨hy,e,?_⟩
        split at le <;> omega
      have := (card_le_card sub).trans ((ha x).2 tx rx).2
      simp only [lo,hi,if_pos tx,if_neg rx]
      omega
    have h : (paid x).card ≤ deg A x :=
      card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
    simp only [lo,hi,if_neg tx]
    omega
  have col := intervals ori (p := 2*k-3) (by omega) lo hi cap cost
  have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ 2*k-3 := by exact_mod_cast h
  omega


set_option maxHeartbeats 1200000 in
omit [Fintype V] in
/-- A single flexible request t absorbs every collision. The other
requests can have unrelated lists. The order is chosen with the images. -/
theorem gradedExchange {I : Type} (C : Finset I) (t : I) (ht : t ∈ C)
    (F : I → Finset V) (cost : V → ℕ)
    (wide : ∀ i < C.card, i < ((F t).filter fun z => cost z ≤ i).card)
    (rest : ∀ j ∈ C, ∀ i < C.card, i ≤ ((F j).filter fun z => cost z ≤ i).card) :
    ∃ f : I → V, ∃ rank : I → ℕ, Set.InjOn f C ∧ Set.InjOn rank C ∧
      ∀ j ∈ C, f j ∈ F j ∧ cost (f j) ≤ rank j ∧ rank j < C.card := by
  induction C using Finset.strongInductionOn with
  | _ C step =>
    by_cases nz : ∃ j ∈ C, j ≠ t
    · obtain ⟨j,hjC,ne⟩ := nz
      let S := C.erase j
      have ih := step S (erase_ssubset hjC)
      have old : t ∈ S := mem_erase.mpr ⟨ne.symm,ht⟩
      have hj : j ∉ S := notMem_erase _ _
      have rebuild : C = insert j S := (insert_erase hjC).symm
      rw [rebuild,card_insert_of_notMem hj] at wide rest ⊢
      obtain ⟨f,r,fi,ri,ok⟩ := ih old (fun i h => wide i (by omega))
        (fun l hl i h => rest l (mem_insert_of_mem hl) i (by omega))
      have count : (S.image f).card = S.card := card_image_iff.mpr fi
      by_cases room : ∃ z ∈ F j, cost z ≤ S.card ∧ z ∉ S.image f
      · obtain ⟨z,zj,cz,free⟩ := room
        have nf (i) (hi : i ∈ S) : z ≠ f i := fun e => free (e.symm ▸ mem_image_of_mem f hi)
        have nr (i) (hi : i ∈ S) : S.card ≠ r i := (ok i hi).2.2.ne'
        refine ⟨fun i => if i=j then z else f i,fun i => if i=j then S.card else r i,?_,?_,?_⟩
        · intro a ha b hb eq
          simp only [mem_coe,mem_insert] at ha hb
          dsimp only at eq; split_ifs at eq <;> grind [Set.InjOn]
        · intro a ha b hb eq
          simp only [mem_coe,mem_insert] at ha hb
          dsimp only at eq; split_ifs at eq <;> grind [Set.InjOn]
        intro i hi
        by_cases e : i = j
        · simp [e,zj,cz]
        have h := ok i ((mem_insert.mp hi).resolve_left e)
        simp only [if_neg e]
        exact ⟨h.1,h.2.1,by have := h.2.2;omega⟩
      have sub : ((F j).filter fun z => cost z ≤ S.card) ⊆ S.image f := by
        intro z hz
        obtain ⟨mem,le⟩ := mem_filter.mp hz
        by_contra bad
        exact room ⟨z,mem,le,bad⟩
      have eq := eq_of_subset_of_card_le sub (count.le.trans (rest j (mem_insert_self _ _) _ (by omega)))
      have usable := (mem_filter.mp (eq.symm ▸ mem_image_of_mem f old :
        f t ∈ (F j).filter fun z => cost z ≤ S.card)).1
      obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card
        (count.trans_lt (wide S.card (by omega)))
      obtain ⟨zt,cz⟩ := mem_filter.mp hz
      have nf (i) (hi : i ∈ S) : z ≠ f i := fun e => free (e.symm ▸ mem_image_of_mem f hi)
      have nr (i) (hi : i ∈ S) : S.card ≠ r i := (ok i hi).2.2.ne'
      have swap {W : Type} (g : I → W) (w : W) (inj : Set.InjOn g S)
          (nw : ∀ i ∈ S, w ≠ g i) :
          Set.InjOn (fun i => if i=j then g t else if i=t then w else g i) (insert j S : Finset I) := by
        intro a ha b hb same
        simp only [mem_coe,mem_insert] at ha hb
        dsimp only at same; split_ifs at same <;> grind [Set.InjOn]
      refine ⟨_,_,swap f z fi nf,swap r S.card ri nr,?_⟩
      intro i hi
      by_cases e : i=j
      · subst i
        simp only [eq_self,ite_true]
        exact ⟨usable,(ok t old).2.1,lt_trans (ok t old).2.2 (Nat.lt_succ_self _)⟩
      simp only [if_neg e]
      split
      next h => subst i;exact ⟨zt,cz,by omega⟩
      have h := ok i ((mem_insert.mp hi).resolve_left e)
      exact ⟨h.1,h.2.1,by have := h.2.2;omega⟩
    have eq : C = {t} := by ext i; simp; grind
    rw [eq] at wide ⊢
    obtain ⟨v,hv⟩ := card_pos.mp (wide 0 (by simp))
    obtain ⟨m,l⟩ := mem_filter.mp hv
    exact ⟨fun _ => v,fun _ => 0,by simp,by simp,by simp [m,l]⟩

set_option maxHeartbeats 1200000 in
/-- Any allocation to two adjacent centres with at least one tip at the second. -/
theorem pairedTips {I : Type} (C : Finset I) (side : I → Prop)
    (live : ∃ t ∈ C, side t)
    (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (sz : C.card ≤ k-2) :
    ∃ x y, A x y ∧ k ≤ deg A x + 2 ∧ k ≤ deg A y + 2 ∧
    ∃ f : I → V, ∃ rank : I → ℕ, Set.InjOn f C ∧ Set.InjOn rank C ∧
      ∀ j ∈ C, f j ≠ x ∧ f j ≠ y ∧ A (if side j then y else x) (f j) ∧
        k ≤ deg A (f j) + rank j + 2 ∧ rank j < C.card := by
  obtain ⟨x,y,rx,xy,ry⟩ := readyEdge ori hk chi sz
  obtain ⟨t,ht,st⟩ := live
  let F (j : I) := univ.filter fun z => A (if side j then y else x) z ∧ z ≠ y
  let cost (z : V) := k - 2 - deg A z
  have rich (j : I) (sj : side j) (i : ℕ) (hi : i < C.card) :
      i < ((F j).filter fun z => cost z ≤ i).card := by
    apply lt_of_lt_of_le (ry.2 i hi)
    apply card_le_card
    intro z hz
    obtain ⟨u,yz,m⟩ := mem_filter.mp hz
    have ne : z ≠ y := by rintro rfl;exact ori _ _ yz yz
    simp only [F,cost,if_pos sj]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,yz,ne⟩,by omega⟩
  have rest (j : I) (_ : j ∈ C) (i : ℕ) (hi : i < C.card) :
      i ≤ ((F j).filter fun z => cost z ≤ i).card := by
    by_cases sj : side j
    · exact (rich j sj i hi).le
    have sub : tier A k x i ⊆ insert y ((F j).filter fun z => cost z ≤ i) := by
      intro z hz
      obtain ⟨u,xz,m⟩ := mem_filter.mp hz
      by_cases e : z = y
      · simp [e]
      simp only [F,cost,if_neg sj]
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨u,xz,e⟩,by omega⟩)
    have cap := (rx.2 i hi).trans_le ((card_le_card sub).trans (card_insert_le _ _))
    omega
  obtain ⟨f,r,fi,ri,ok⟩ := gradedExchange C t ht F cost (rich t st) rest
  refine ⟨x,y,xy,rx.1,ry.1,f,r,fi,ri,?_⟩
  intro j hj
  obtain ⟨m,h,l⟩ := ok j hj
  obtain ⟨_,e,ne⟩ := mem_filter.mp m
  unfold cost at h
  refine ⟨?_,ne,e,by omega,l⟩
  intro same
  rw [same] at e
  split at e
  · exact ori _ _ xy e
  exact ori _ _ e e

variable {T : Digraph (Fin k)} {r : Fin k}

set_option maxHeartbeats 1200000 in
/-- The root and its child may each have arbitrarily many internal children
that bear leaves. No bound on the multiplicities of direct leaves. -/
theorem expandPair (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {b : Fin k} (rb : T.Adj r b)
    (cover : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, i = r ∨ i = b ∨ T.Adj r i ∨ T.Adj b i)
    (live : ∃ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, T.Adj b i) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let C := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).filter fun i => i ≠ r ∧ i ≠ b
  have prior := parents tree root
  have nr : r ≠ b := by rintro rfl;exact tree.1 _ _ rb rb
  have rb0 : r ∉ C := by simp [C]
  have bb0 : b ∉ C := by simp [C]
  obtain ⟨t,ti,bt⟩ := live
  have tc : t ∈ C := mem_filter.mpr ⟨ti,(by rintro rfl;exact prior.1 b bt),
    (by rintro rfl;exact tree.1 _ _ bt bt)⟩
  have pos := card_pos.mpr (show C.Nonempty from ⟨t,tc⟩)
  have spec (i) (hi : i ∈ C) : T.Adj r i ∨ T.Adj b i := by
    obtain ⟨m,a,c⟩ := mem_filter.mp hi
    exact ((cover i m).resolve_left a).resolve_left c
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (mem_filter.mp i.property).1
    obtain ⟨_,a,c⟩ := mem_filter.mp i.property
    have no : j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
      intro ij
      rcases cover j ij with h|h|u|v
      · subst j;exact prior.1 _ e
      · subst j;exact a (prior.2 _ _ _ e rb)
      · exact a (prior.2 _ _ _ e u)
      exact c (prior.2 _ _ _ e v)
    exact ⟨⟨j,mem_compl.mpr no⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (prior.2 _ _ _ h (edge j))
  have bi : b ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,t,bt⟩
  have sz : C.card ≤ k-2 := by
    have le := card_le_univ (insert r (insert b C))
    rw [card_insert_of_notMem (by simp [nr,rb0]),card_insert_of_notMem bb0,Fintype.card_fin] at le
    omega
  obtain ⟨x,y,xy,hx,hy,f,p,fi,pi,ok⟩ :=
    pairedTips C (T.Adj b) ⟨t,tc,bt⟩ ori hk chi sz
  let index (i : ↥C) : Fin C.card := ⟨p i.val,(ok i i.property).2.2.2.2⟩
  have mono : Function.Injective index :=
    fun i j e => Subtype.ext (pi i.property j.property (congrArg Fin.val e))
  let idx : ↥C ≃ Fin C.card := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mono,by simp⟩)
  let g (i : Fin k) := if i ∈ C then f i else if i=r then x else y
  have gr : g r = x := by simp [g,rb0]
  have gb : g b = y := by simp [g,bb0,nr.symm]
  have gf (i) (hi : i ∈ C) : g i = f i := by simp [g,hi]
  have off (i) (hi : i ∉ C) : g i = x ∨ g i = y := by
    simp only [g,if_neg hi];split <;> simp
  have apart (i) (hi : i ∈ C) (j) (hj : j ∉ C) : g i ≠ g j := by
    rw [gf _ hi]
    rcases off j hj with h|h
    · rw [h];exact (ok i hi).1
    rw [h];exact (ok i hi).2.1
  have valid : Core A T g := by
    constructor
    · intro i hi j hj eq
      by_cases ci : i ∈ C
      · by_cases cj : j ∈ C
        · rw [gf _ ci,gf _ cj] at eq
          exact fi ci cj eq
        exact (apart _ ci _ cj eq).elim
      by_cases cj : j ∈ C
      · exact (apart _ cj _ ci eq.symm).elim
      have ne : x ≠ y := by rintro rfl;exact ori _ _ xy xy
      have oi : i = r ∨ i = b := by simp [C] at ci;tauto
      have oj : j = r ∨ j = b := by simp [C] at cj;tauto
      grind
    intro i j e hj
    by_cases jr : j=r
    · subst j;exact (prior.1 _ e).elim
    by_cases jb : j=b
    · subst j;rw [prior.2 _ _ _ e rb,gr,gb];exact xy
    have cj : j ∈ C := mem_filter.mpr ⟨hj,jr,jb⟩
    have h := (ok j cj).2.2.1
    rw [gf _ cj]
    split at h
    next u => rw [prior.2 _ _ _ e u,gb];exact h
    next u => rw [prior.2 _ _ _ e ((spec _ cj).resolve_right u),gr];exact h
  refine ⟨g,valid.1,valid.2,?_⟩
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g j).card + (idx i).val := by
    have parent : ∃ v, T.Adj v i.val := by
      rcases spec _ i.property with h|h
      · exact ⟨r,h⟩
      exact ⟨b,h⟩
    apply leafBound ori tree root valid j e (n := 2) (.inr ⟨rfl,parent⟩)
    rw [gf _ i.property]
    change k ≤ deg A (f i.val) + 2 + p i.val
    have := (ok i i.property).2.2.2.1
    omega
  refine gradedHall (d := C.card) _ ?_ (fun i => leaf (idx.symm i))
    (ileaf.comp idx.symm.injective) ?_
  · intro j
    have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
    by_cases ci : i ∈ C
    · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    apply leafBound ori tree root valid j e (n := 1) (.inl rfl)
    rcases off _ ci with h|h <;> rw [h] <;> omega
  intro i
  simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))

set_option maxHeartbeats 1200000 in
/-- Exact simultaneous choice for any number of lists. Representatives
and grades are both injective. Only prefixes of grades need testing. -/
theorem jointHall {I : Type} [Fintype I] (F : I → Finset V) (cost : V → ℕ) (m : ℕ) :
    (∀ S : Finset I, ∀ q ≤ m, S.card + q ≤
        ((S.biUnion F).filter fun z => cost z < q).card + m) ↔
    ∃ f : I → V, ∃ r : I → ℕ, Function.Injective f ∧ Function.Injective r ∧
      ∀ j, f j ∈ F j ∧ cost (f j) ≤ r j ∧ r j < m := by
  constructor
  · intro cuts
    let G : I ⊕ V → Finset (V ⊕ ℕ) := Sum.elim
      (fun i => (F i).disjSum ∅) (fun z => ({z} : Finset V).disjSum (Ico (cost z) m))
    have hall (U : Finset (I ⊕ V)) : U.card ≤ (U.biUnion G).card := by
      obtain ⟨q,hq,lo⟩ := (insert m (U.toRight.image cost)).exists_min_image id
        ⟨m,mem_insert_self _ _⟩
      have qm : q ≤ m := lo _ (mem_insert_self _ _)
      let B := (U.toLeft.biUnion F).filter fun z => cost z < q
      have dj : Disjoint B U.toRight := by
        apply Finset.disjoint_left.mpr
        intro z hz hu
        exact (not_le.mpr (mem_filter.mp hz).2) (lo _ (mem_insert_of_mem (mem_image_of_mem cost hu)))
      have sub : (B ∪ U.toRight).disjSum (Ico q m) ⊆ U.biUnion G := by
        rintro (z|p) h
        · rcases mem_union.mp (inl_mem_disjSum.mp h) with hz|hz
          · obtain ⟨i,hi,zi⟩ := mem_biUnion.mp (mem_filter.mp hz).1
            exact mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp hi,inl_mem_disjSum.mpr zi⟩
          exact mem_biUnion.mpr ⟨.inr z,mem_toRight.mp hz,inl_mem_disjSum.mpr (mem_singleton_self _)⟩
        have hp := inr_mem_disjSum.mp h
        rcases mem_insert.mp hq with e|e
        · have := mem_Ico.mp hp;omega
        obtain ⟨z,hz,eq⟩ := mem_image.mp e
        rw [← eq] at hp
        exact mem_biUnion.mpr ⟨.inr z,mem_toRight.mp hz,inr_mem_disjSum.mpr hp⟩
      have le := card_le_card sub
      rw [card_disjSum,card_union_of_disjoint dj,Nat.card_Ico] at le
      have ct : U.toLeft.card + q ≤ B.card + m := cuts U.toLeft q qm
      have := card_toLeft_add_card_toRight (u := U)
      omega
    obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp hall
    have first (i : I) : ∃ z ∈ F i, g (.inl i) = .inl z := by
      have h := mem (.inl i)
      cases e : g (.inl i) with
      | inl z => rw [e] at h;exact ⟨z,inl_mem_disjSum.mp h,rfl⟩
      | inr p => rw [e] at h;exact (notMem_empty _ (inr_mem_disjSum.mp h)).elim
    choose f hf ef using first
    have fi : Function.Injective f := by
      intro a b e
      have h := ef a
      rw [e,← ef b] at h
      exact Sum.inl.inj (inj h)
    have second (i : I) : ∃ p ∈ Ico (cost (f i)) m, g (.inr (f i)) = .inr p := by
      have h := mem (.inr (f i))
      cases e : g (.inr (f i)) with
      | inr p => rw [e] at h;exact ⟨p,inr_mem_disjSum.mp h,rfl⟩
      | inl z =>
        rw [e] at h
        have eq : z = f i := mem_singleton.mp (inl_mem_disjSum.mp h)
        rw [eq,← ef i] at e
        cases inj e
    choose r hr er using second
    refine ⟨f,r,fi,?_,fun i => ⟨hf i,mem_Ico.mp (hr i)⟩⟩
    intro a b e
    have h := er a
    rw [e,← er b] at h
    exact fi (Sum.inr.inj (inj h))
  rintro ⟨f,r,fi,ri,h⟩ S q qm
  let L := S.filter fun j => r j < q
  have small : L.image f ⊆ (S.biUnion F).filter fun z => cost z < q := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,u,(h i).1⟩,lt_of_le_of_lt (h i).2.1 v⟩
  have big : (S \ L).image r ⊆ Ico q m := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact mem_Ico.mpr ⟨le_of_not_gt fun t => v (mem_filter.mpr ⟨u,t⟩),(h i).2.2⟩
  have lo := card_le_card small
  have up := card_le_card big
  rw [card_image_of_injective _ fi] at lo
  rw [card_image_of_injective _ ri,Nat.card_Ico] at up
  have := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
  omega

set_option maxHeartbeats 1200000 in
/-- A full set of leaf representatives allows us to hold back just one
leaf of a tall non-root parent, yielding the official Prepared witness. -/
theorem holdBack (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {g : Fin k → V} (ok : Core A T g)
    (hall : ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g)).card)
    {p i : Fin k} (pi : T.Adj p i) (j : Leaves T) (ij : T.Adj i j.val)
    (tall : k ≤ deg A (g i) + 2) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T := by
  obtain ⟨f,hf,allowed⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g)).mp hall
  let G (u : Fin k) := if h : u ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T then g u else f ⟨u,mem_compl.mpr h⟩
  have sep (u : Fin k) (hu : u ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (v : Leaves T) : g u ≠ f v :=
    fun e => (mem_filter.mp (allowed v)).2.1 (mem_image.mpr ⟨u,hu,e⟩)
  have inj : Function.Injective G := by
    intro u v e
    by_cases hu : u ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T <;> by_cases hv : v ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
    · exact ok.1 hu hv (by simpa [G,hu,hv] using e)
    · exact (sep u hu ⟨v,mem_compl.mpr hv⟩ (by simpa [G,hu,hv] using e)).elim
    · exact (sep v hv ⟨u,mem_compl.mpr hu⟩ (by simpa [G,hu,hv] using e.symm)).elim
    · simp only [G,dif_neg hu,dif_neg hv] at e
      exact congrArg Subtype.val (hf e)
  have arcs (u v) (e : T.Adj u v) : A (G u) (G v) := by
    have hu : u ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,v,e⟩
    by_cases hv : v ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
    · simpa [G,hu,hv] using ok.2 u v e hv
    simp only [G,dif_pos hu,dif_neg hv]
    exact (mem_filter.mp (allowed ⟨v,mem_compl.mpr hv⟩)).2.2 u e
  have keep (u v) (e : T.Adj u v) : u ∈ univ.erase j.val :=
    mem_erase.mpr ⟨fun h => mem_compl.mp j.property (h ▸ (show u ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T from
      mem_filter.mpr ⟨mem_univ _,v,e⟩)),mem_univ _⟩
  refine ⟨univ.erase j.val,G,fun _ => i,inj.injOn,?_,?_,j.val,notMem_erase _ _,p,keep _ _ pi,arcs _ _ pi⟩
  · intro u v e
    refine ⟨keep _ _ e,?_⟩
    by_cases eq : v = j.val
    · subst v;exact .inr ⟨notMem_erase _ _,(parents tree root).2 _ _ _ ij e⟩
    exact .inl ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,arcs _ _ e⟩
  intro _ _
  refine ⟨keep _ _ ij,?_⟩
  have hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,_,ij⟩
  change k-2 ≤ deg A (G i)
  simp only [G,dif_pos hi]
  omega


noncomputable def freeDeg (A : V → V → Prop) (B : Finset V) (v : V) :=
  (univ.filter fun z => z ∉ B ∧ A v z).card

set_option maxHeartbeats 1200000 in
/-- With the older centres B fixed, at most d-1 other tips compete
with the free exits of the current tip. -/
theorem freeLeaf (ori : ∀ x y, A x y → ¬ A y x) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    {g G : Fin k → V}
    (same : ∀ i, i ∉ C → G i = g i)
    {i : Fin k} (ci : i ∈ C) (j : Leaves T) (ij : T.Adj i j.val)
    {q : ℕ} (pay : k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) (G i) +
      (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + q) :
    Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + q := by
  let B := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g
  let W := univ.filter fun v => v ∉ B ∧ A (G i) v
  have cover : W ⊆ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j) ∪ (C.erase i).image G := by
    intro v hv
    obtain ⟨u,out,e⟩ := mem_filter.mp hv
    by_cases inside : v ∈ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image G
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp inside
      have cl : l ∈ C := by
        by_contra no
        exact out (mem_image.mpr ⟨l,mem_sdiff.mpr ⟨hl,no⟩,(same l no).symm⟩)
      have ne : l ≠ i := by rintro rfl;exact ori _ _ e e
      exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne,cl⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨u,inside,fun a h => ?_⟩)
    rw [(parents tree root).2 _ _ _ h ij]
    exact e
  have size := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [card_erase_of_mem ci] at size
  have := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr (show C.Nonempty from ⟨i,ci⟩)
  change k ≤ W.card + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + q at pay
  unfold Leaves
  rw [Fintype.card_coe,card_compl,Fintype.card_fin]
  omega

set_option maxHeartbeats 1200000 in
/-- Simultaneous cuts on arbitrary terminal branches of a partial core.
The partial map g is fixed only on internal vertices outside C. -/
theorem cutsPay (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (nz : C.Nonempty) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (prior : ∀ i ∈ C, ∃ p, T.Adj p i)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card)
    (F : ↥C → Finset V)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (pay : ∀ i z, z ∈ F i → k ≤ deg A z + 2 + cost z ∨
      k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + cost z)
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T ∧ ((∀ z, cost z = 0 → k ≤ deg A z + 2) → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T) := by
  obtain ⟨f,p,fi,pi,good⟩ := (jointHall F cost C.card).mp cuts
  let index (i : ↥C) : Fin C.card := ⟨p i,(good i).2.2⟩
  have mono : Function.Injective index := fun _ _ e => pi (congrArg Fin.val e)
  let idx : ↥C ≃ Fin C.card := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mono,by simp⟩)
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed _ _ (good i).1).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
  have ok : Core A T G := by
    constructor
    · intro i hi j hj eq
      by_cases a : i ∈ C <;> by_cases b : j ∈ C
      · rw [gf ⟨i,a⟩,gf ⟨j,b⟩] at eq
        exact congrArg Subtype.val (fi eq)
      · exact (sep ⟨i,a⟩ _ (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)).elim
      · exact (sep ⟨j,b⟩ _ (mem_sdiff.mpr ⟨hi,a⟩) (by simpa [G,a,b] using eq.symm)).elim
      exact inj (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)
    intro i j e hj
    have a : i ∉ C := fun hi => terminal i hi j e hj
    by_cases b : j ∈ C
    · simpa [G,a,b] using (allowed _ _ (good ⟨j,b⟩).1).2 i e
    simpa [G,a,b] using arcs _ _ e (mem_sdiff.mpr ⟨hj,b⟩)
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + (idx i).val := by
    have le : cost (f i) ≤ (idx i).val := (good i).2.1
    rcases pay i _ (good i).1 with h|h
    · apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,prior _ i.property⟩)
      rw [gf];omega
    apply freeLeaf ori tree root C sub (g := g) (fun a ha => by simp [G,ha]) i.property j e
    rw [gf];omega
  have hall : ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G)).card := by
    refine gradedHall (d := C.card) _ ?_ (fun i => leaf (idx.symm i))
      (ileaf.comp idx.symm.injective) ?_
    · intro j
      have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
      obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
      by_cases ci : i ∈ C
      · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
      apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
      simp only [G,dif_neg ci]
      exact base i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) j e
    intro i
    simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))
  refine ⟨⟨G,ok.1,ok.2,hall⟩,?_⟩
  intro tall
  let zero : Fin C.card := ⟨0,card_pos.mpr nz⟩
  let i := idx.symm zero
  obtain ⟨u,ui⟩ := prior _ i.property
  apply holdBack tree root ok hall ui (leaf i) (edge i)
  rw [gf]
  have eq : p i = 0 := congrArg Fin.val (idx.apply_symm_apply zero)
  apply tall
  have := (good i).2.1
  omega

set_option maxHeartbeats 1200000 in
/-- Simultaneous cuts on arbitrary terminal branches of a partial core.
The partial map g is fixed only on internal vertices outside C. -/
theorem cutsPrepare (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (nz : C.Nonempty) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (prior : ∀ i ∈ C, ∃ p, T.Adj p i)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card)
    (F : ↥C → Finset V)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => k-2-deg A z < q).card + C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T ∧ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T := by
  obtain ⟨out,high⟩ := cutsPay ori hk tree root C nz sub terminal prior g inj arcs base F allowed
    (fun z => k-2-deg A z) (by intro i z _;left;omega) cuts
  exact ⟨out,high (by intro z h;omega)⟩

set_option maxHeartbeats 1200000 in
/-- If a set of at most three vertices contains all tall vertices and
is closed under predecessors, a parent with three strict ancestors cannot
be the parent of a postponed leaf in Prepared. -/
theorem deepBlock (incoming : ∀ j, j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T → ∃ i, T.Adj i j) (B : Finset V) (small : B.card ≤ 3)
    (high : ∀ v, k ≤ deg A v + 2 → v ∈ B)
    (closed : ∀ u v, A u v → v ∈ B → u ∈ B)
    (deep : ∀ i j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T →
      ∃ a b c, T.Adj a b ∧ T.Adj b c ∧ T.Adj c i ∧
        4 ≤ ({a,b,c,i} : Finset (Fin k)).card) : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T := by
  rintro ⟨S,g,p,inj,arcs,big,j,out,_⟩
  have leaf : j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro h
    obtain ⟨_,w,e⟩ := mem_filter.mp h
    exact out (arcs _ _ e).1
  obtain ⟨i,ij⟩ := incoming j leaf
  obtain ⟨a,b,c,ab,bc,ci,large⟩ := deep i j ij leaf
  have hi := (arcs i j ij).1
  have hc := (arcs c i ci).1
  have hb := (arcs b c bc).1
  have ha := (arcs a b ab).1
  have edge {u v} (e : T.Adj u v) (hv : v ∈ S) : A (g u) (g v) :=
    ((arcs u v e).2.resolve_right (fun h => h.1 hv)).2
  have eq := ((arcs i j ij).2.resolve_left (fun h => out h.1)).2
  have bound : k-2 ≤ deg A (g (p j)) := (big j out).2
  rw [eq] at bound
  have ti := high (g i) (by omega)
  have tc := closed _ _ (edge ci hi) ti
  have tb := closed _ _ (edge bc hc) tc
  have ta := closed _ _ (edge ab hb) tb
  have sub : ({a,b,c,i} : Finset (Fin k)) ⊆ S := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hi)))
  have maps : Set.MapsTo g (↑({a,b,c,i} : Finset (Fin k))) B := by
    intro v h
    simp only [mem_coe,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have le := card_le_card_of_injOn g maps (inj.mono (show (↑({a,b,c,i} : Finset (Fin k))) ⊆ (↑S : Set (Fin k)) from sub))
  omega

noncomputable def centres (T : Digraph (Fin k)) :=
  univ.filter fun u => ∃ v ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, T.Adj u v

set_option maxHeartbeats 1200000 in
theorem twoCentres (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (br : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T)
    (few : (centres T).card ≤ 2) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have pred (v) (iv : v ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (nr : v ≠ r) : ∃ u ∈ centres T, T.Adj u v := by
    obtain ⟨u,_,e⟩ := (root v).cases_tail.resolve_left nr
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,v,iv,e⟩,e⟩
  obtain ⟨a,b,c,_,ab,_,ib,_⟩ := br
  have ra : r ∈ centres T := by
    have ac : a ∈ centres T := mem_filter.mpr ⟨mem_univ _,b,ib,ab⟩
    by_contra bad
    have parent (u) (hu : u ∈ centres T) : ∃ v ∈ centres T, T.Adj v u := by
      obtain ⟨_,i,_,e⟩ := mem_filter.mp hu
      exact pred u (mem_filter.mpr ⟨mem_univ _,i,e⟩) (by rintro rfl;exact bad hu)
    obtain ⟨p,hp,pa⟩ := parent a ac
    obtain ⟨q,hq,qp⟩ := parent p hp
    have qa : q ≠ a := by rintro rfl;exact tree.1 _ _ pa qp
    have qn : q ≠ p := by rintro rfl;exact tree.1 _ _ qp qp
    have pn : p ≠ a := by rintro rfl;exact tree.1 _ _ pa pa
    have le := (card_le_card (insert_subset hq (insert_subset hp (singleton_subset_iff.mpr ac)))).trans few
    simp [qa,qn,pn] at le
  by_cases live : ∃ y ∈ centres T, y ≠ r
  · obtain ⟨y,hy,yr⟩ := live
    have cover (v) (hv : v ∈ centres T) : v = r ∨ v = y := by
      by_contra! h
      have le := (card_le_card (insert_subset hv (insert_subset hy (singleton_subset_iff.mpr ra)))).trans few
      simp [h.1,h.2,yr] at le
    obtain ⟨z,iz,yz⟩ := (mem_filter.mp hy).2
    obtain ⟨u,hu,uy⟩ := pred y (mem_filter.mpr ⟨mem_univ _,z,yz⟩) yr
    have ru := (cover _ hu).resolve_right (by rintro rfl;exact tree.1 _ _ uy uy)
    subst u
    refine expandPair ori hk chi tree root uy ?_ ⟨z,iz,yz⟩
    intro i hi
    by_cases ir : i=r
    · exact .inl ir
    obtain ⟨p,hp,e⟩ := pred _ hi ir
    rcases cover _ hp with rfl|rfl
    · exact .inr (.inr (.inl e))
    exact .inr (.inr (.inr e))
  refine expandFan ori hk chi tree root (b := r) (.inl rfl) ?_ (mem_filter.mp ra).2
  intro i hi
  by_cases ir : i=r
  · exact .inl ir
  obtain ⟨p,hp,e⟩ := pred _ hi ir
  have eq : p = r := by by_contra h;exact live ⟨p,hp,h⟩
  subst p
  exact .inr (.inr e)
def ManyCentres : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ r, (∀ v, Relation.ReflTransGen T.Adj r v) →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine T →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T →
      OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T → 3 ≤ (centres T).card → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

set_option maxHeartbeats 1200000 in
theorem manyCentres_iff :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ ManyCentres := by
  constructor
  · intro h k hk V _ A ori chi T tree r root s p br _
    exact h k hk V A ori chi T tree ⟨r,root⟩ s p br
  intro h k hk V _ A ori chi T tree reach s p br
  obtain ⟨r,root⟩ := reach
  by_cases few : (centres T).card ≤ 2
  · exact twoCentres ori hk chi tree root br few
  exact h k hk V A ori chi T tree r root s p br (by omega)
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

noncomputable def offers (A : V → V → Prop) (B : Finset V) (x : V) (k t i : ℕ) :=
  univ.filter fun y => y ∉ B ∧ A x y ∧ k ≤ freeDeg A B y + t + i

def Stock (A : V → V → Prop) (B : Finset V) (x : V) (k t m : ℕ) : Prop :=
  k ≤ freeDeg A B x + t ∧ ∀ i < m, i < (offers A B x k t i).card

def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

set_option maxHeartbeats 1500000 in
theorem nextStock (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 2 ≤ t) (hm : 0 < m) (room : m+t ≤ k)
    (B : Finset V) (paint : Paint A B (2*t-3)) :
    ∃ x, x ∉ B ∧ Stock A B x k t m := by
  obtain ⟨f,small,proper⟩ := paint
  by_contra! fail
  have cut (v : V) : ∃ i < m, v ∉ B → k ≤ freeDeg A B v + t →
      (offers A B v k t i).card ≤ i := by
    by_cases h : v ∉ B ∧ k ≤ freeDeg A B v + t
    · have n : ¬∀ i < m, i < (offers A B v k t i).card :=
        fun g => fail v h.1 ⟨h.2,g⟩
      push Not at n
      obtain ⟨i,hi,w⟩ := n
      exact ⟨i,hi,fun _ _ => w⟩
    exact ⟨0,hm,fun a b => (h ⟨a,b⟩).elim⟩
  choose a ha using cut
  let H v := k ≤ freeDeg A B v + t
  let lo v := if v ∈ B then f v else if H v then 2*t-3 else 2*(k-2-freeDeg A B v)
  let hi v := if v ∈ B then f v else if H v then 2*t-3+2*a v else 2*k-4
  let P v := univ.filter fun w => A v w ∧ lo w ≤ hi v ∧ lo v ≤ hi w
  have floor (v) (n : v ∉ B) : 2*t-3 ≤ lo v := by
    simp only [lo,if_neg n,H];split <;> omega
  have cap (v) : hi v < 2*k-3 := by
    unfold hi
    have := (ha v).1
    split
    next b => have := small v b;omega
    split <;> omega
  have cost (v) : lo v + 2 * (P v).card ≤ hi v := by
    by_cases b : v ∈ B
    · have nil : P v = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro w h
        obtain ⟨_,e,l,u⟩ := mem_filter.mp h
        by_cases c : w ∈ B
        · simp only [lo,hi,if_pos b,if_pos c] at l u
          exact proper _ b _ c e (by omega)
        have := floor w c
        have := small v b
        simp only [hi,if_pos b] at l
        omega
      simp [nil,lo,hi,b]
    have off (w) (h : w ∈ P v) : w ∉ B := by
      intro c
      have := floor v b
      have := small w c
      have le := (mem_filter.mp h).2.2.2
      simp only [hi,if_pos c] at le
      omega
    by_cases tall : H v
    · have sub : P v ⊆ offers A B v k t (a v) := by
        intro w h
        obtain ⟨u,e,l,_⟩ := mem_filter.mp h
        have c := off w h
        refine mem_filter.mpr ⟨u,c,e,?_⟩
        simp only [lo,hi,if_neg c,if_neg b,if_pos tall] at l
        unfold H at *
        split at l <;> omega
      have := (card_le_card sub).trans ((ha v).2 b tall)
      simp only [lo,hi,if_neg b,if_pos tall]
      omega
    have h : (P v).card ≤ freeDeg A B v :=
      card_le_card (fun w h => mem_filter.mpr ⟨mem_univ _,off w h,(mem_filter.mp h).2.1⟩)
    simp only [lo,hi,if_neg b,if_neg tall]
    unfold H at tall
    omega
  have col := intervals ori (p := 2*k-3) (by omega) lo hi cap cost
  have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ 2*k-3 := by exact_mod_cast h
  omega

noncomputable def beforeSet (B : Finset V) (f : V → ℕ) (x : V) :=
  B.filter fun v => f v < f x

def Ordered (A : V → V → Prop) (B : Finset V) (f : V → ℕ) (k t m : ℕ) :=
  Set.InjOn f (B : Set V) ∧ ∀ x ∈ B, Stock A (beforeSet B f x) x k t m

theorem orderedPool (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 2 ≤ t) (hm : 0 < m) (room : m+t ≤ k) :
    ∃ B f, Ordered A B f k t m ∧ ¬Paint A B (2*t-3) := by
  let L := univ.filter fun B : Finset V => ∃ f, Ordered A B f k t m
  have start : ∅ ∈ L := mem_filter.mpr ⟨mem_univ _,fun _ => 0,by simp [Set.InjOn],by simp⟩
  obtain ⟨B,hb,top⟩ := exists_max_image L Finset.card ⟨_,start⟩
  obtain ⟨f,inj,good⟩ := (mem_filter.mp hb).2
  refine ⟨B,f,⟨inj,good⟩,?_⟩
  intro paint
  obtain ⟨z,nz,ok⟩ := nextStock ori chi ht hm room B paint
  let g x := if x=z then B.sup f + 1 else f x
  have old (x) (hx : x ∈ B) : g x = f x := if_neg (by rintro rfl;exact nz hx)
  have high (x) (hx : x ∈ B) : g x < g z := by
    rw [old x hx,show g z = B.sup f + 1 from if_pos rfl]
    exact Nat.lt_succ_of_le (le_sup hx)
  have add : insert z B ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,g,?_,?_⟩
    · intro u hu v hv eq
      rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
      · rfl
      · exact ((high _ b).ne eq.symm).elim
      · exact ((high _ a).ne eq).elim
      rw [old _ a,old _ b] at eq
      exact inj a b eq
    intro x hx
    rcases mem_insert.mp hx with rfl|b
    · have eq : beforeSet (insert x B) g x = B := by
        ext w
        simp only [beforeSet,mem_filter,mem_insert]
        exact ⟨fun h => h.1.resolve_left (by rintro rfl; exact (lt_irrefl _ h.2)),
          fun h => ⟨.inr h,high _ h⟩⟩
      rw [eq]; exact ok
    have eq : beforeSet (insert z B) g x = beforeSet B f x := by
      ext w
      simp only [beforeSet,mem_filter,mem_insert,old _ b]
      by_cases c : w ∈ B
      · simp [c,old _ c]
      have h := high _ b
      rw [old _ b] at h
      simp [c];grind
    rw [eq]; exact good _ b
  have := top _ add
  rw [card_insert_of_notMem nz] at this
  omega
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
noncomputable def price (A : V → V → Prop) (Z : Finset V) (k : ℕ) (v : V) :=
  k - 4 - freeDeg A Z v

noncomputable def avail (A : V → V → Prop) (Z : Finset V) (x : V) (k q : ℕ) :=
  univ.filter fun v => v ∉ Z ∧ A x v ∧ price A Z k v < q

theorem transfer (ori : ∀ x y, A x y → ¬ A y x)
    {B Z : Finset V} {x : V} (h : Stock A B x k t m)
    (R D : Finset V)
    (outside : ∀ u ∈ Z, u ∉ B → u ≠ x → u ∈ R)
    (spent : ∀ u ∈ R, A x u → u ∈ D)
    (q : ℕ) (hq : q ≤ m) :
    q ≤ (avail A Z x k q).card + D.card + (t+R.card-4) := by
  let a := t + R.card - 4
  by_cases low : q ≤ a
  · omega
  let i := q-a-1
  have hi := h.2 i (by unfold i;omega)
  have sub : offers A B x k t i ⊆ avail A Z x k q ∪ D := by
    intro w hw
    obtain ⟨u,b,e,paid⟩ := mem_filter.mp hw
    by_cases wz : w ∈ Z
    · exact mem_union_right _ (spent _ (outside _ wz b (by rintro rfl;exact ori _ _ e e)) e)
    have bound : freeDeg A B w ≤ freeDeg A Z w + R.card := by
      let W := univ.filter fun v => v ∉ Z ∧ A w v
      have incl : (univ.filter fun v => v ∉ B ∧ A w v) ⊆ W ∪ R := by
        intro v hv
        obtain ⟨l,vb,wv⟩ := mem_filter.mp hv
        by_cases ve : v ∈ Z
        · exact mem_union_right _ (outside _ ve vb (by rintro rfl;exact ori _ _ e wv))
        exact mem_union_left _ (mem_filter.mpr ⟨l,ve,wv⟩)
      exact (card_le_card incl).trans (card_union_le _ _)
    refine mem_union_left _ (mem_filter.mpr ⟨u,wz,e,?_⟩)
    unfold price
    unfold i a at *
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  unfold i a at *
  omega

theorem rawTransfer (ori : ∀ x y, A x y → ¬ A y x)
    {Z : Finset V} (size : Z.card = 3) {x : V} (xz : x ∈ Z) (h : Ready A k m x)
    (D : Finset V) (spent : ∀ u ∈ Z, A x u → u ∈ D)
    (q : ℕ) (hq : q ≤ m) :
    q ≤ (avail A Z x k q).card + D.card := by
  by_cases ze : q=0
  · omega
  have hi := h.2 (q-1) (by omega)
  have sub : tier A k x (q-1) ⊆ avail A Z x k q ∪ D := by
    intro w hw
    obtain ⟨u,e,paid⟩ := mem_filter.mp hw
    by_cases wz : w ∈ Z
    · exact mem_union_right _ (spent _ wz e)
    have le := outside ori (insert w Z) (mem_insert_self _ _) 2
      (.inr ⟨rfl,x,mem_insert_of_mem xz,e⟩)
    rw [card_insert_of_notMem wz,size] at le
    have inc : (univ.filter fun v => v ∉ insert w Z ∧ A w v).card ≤ freeDeg A Z w :=
      card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _,
        fun h => (mem_filter.mp hv).2.1 (mem_insert_of_mem h),(mem_filter.mp hv).2.2⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨u,wz,e,?_⟩)
    unfold price
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

def Budget (A : V → V → Prop) (k m : ℕ) (Z : Finset V) (x : V) (d : ℕ) :=
  ∀ q ≤ m, q ≤ (avail A Z x k q).card + d

theorem totalDegree {B : Finset V} {x : V} (h : Stock A B x k t m) :
    k ≤ deg A x + t := by
  have le : freeDeg A B x ≤ deg A x :=
    card_le_card fun _ hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
  exact h.1.trans (by omega)

omit [Fintype V] in
theorem directedPath {B : Finset V} {p : ℕ} (hp : 2 ≤ p) (bad : ¬ Paint A B p) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, A x y ∧ A y z := by
  by_contra! h
  apply bad
  refine ⟨fun x => if ∃ y ∈ B, A y x then 1 else 0,fun x _ => by dsimp only; split <;> omega,?_⟩
  intro x hx y hy e
  dsimp only
  rw [if_pos (show ∃ v ∈ B, A v y from ⟨x,hx,e⟩),if_neg]
  · decide
  rintro ⟨w,hw,we⟩
  exact h w hw x hx y hy we e

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

def Joint (A : V → V → Prop) (k a b c : ℕ) (x y z : V) : Prop :=
  ∀ (u v w : Prop) (q : ℕ), q ≤ a+b+c →
    (u ∨ v ∨ w) →
    (u → 0 < a) → (v → 0 < b) → (w → 0 < c) →
    (u ∧ q ≤ (avail A {x,y,z} x k q).card + (if v then 0 else b) + (if w then 0 else c)) ∨
    (v ∧ q ≤ (avail A {x,y,z} y k q).card + (if u then 0 else a) + (if w then 0 else c)) ∨
    (w ∧ q ≤ (avail A {x,y,z} z k q).card + (if u then 0 else a) + (if v then 0 else b))

def Fitted (A : V → V → Prop) (k a b c : ℕ) :=
  ∃ x y z, A x y ∧ A y z ∧
    k ≤ deg A x + 1 + (a+b+c) ∧ k ≤ deg A y + 1 + (a+b+c) ∧
    k ≤ deg A z + 1 + (a+b+c) ∧ Joint A k a b c x y z

variable {a b c : ℕ} {T : Digraph (Fin k)} {r s t₀ : Fin k}

structure Triple (T : Digraph (Fin k)) (r s t₀ : Fin k) (C : Finset (Fin k))
    (a b c : ℕ) : Prop where
  rs : T.Adj r s
  st : T.Adj s t₀
  sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t₀}
  cover : ∀ i ∈ C, T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i
  left : (C.filter (T.Adj r)).card = a
  mid : (C.filter (T.Adj s)).card = b
  last : (C.filter (T.Adj t₀)).card = c
  live : 0 < c

set_option maxHeartbeats 2000000 in
theorem payTriple (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : Triple T r s t₀ C a b c)
    (fitted : Fitted A k a b c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨x,y,z,xy,yz,hx,hy,hz,good⟩ := fitted
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st : s ≠ t₀ := by have e := shape.st; rintro rfl;exact tree.1 _ _ e e
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := shape.core
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [shape.core] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have pos := shape.live
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have zn : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  have xz : x ≠ z := by rintro rfl;exact ori _ _ xy yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [shape.core];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v
  refine (cutsPay ori hk tree root C (card_pos.mp (by omega)) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ (price A {x,y,z} k) ?_ ?_).1
  · intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e shape.rs)
    exact is' (uniq _ _ _ e shape.st)
  · intro i ci
    rcases all i ci with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  · rw [shape.core]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i j e h
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e shape.rs,gr,gs];exact xy
    rw [uniq _ _ _ e shape.st,gs,gt];exact yz
  · intro i h _ _
    rw [shape.core] at h
    rw [total]
    simp only [mem_insert,mem_singleton] at h
    grind
  · intro i v h
    rw [core]
    exact (mem_filter.mp h).2
  · intro i v _
    right
    rw [core,count]
    unfold price
    omega
  intro S q hq
  rw [total] at hq ⊢
  by_cases nz : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
  let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
  let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
  have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
    split
    · exact card_le_card_of_injOn Subtype.val
        (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    next h =>
      have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
        (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      simp [num,eq]
  have size : S.card ≤ num r + num s + num t₀ := by
    let L (i : Fin k) := S.filter fun j => T.Adj i j.val
    have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
      intro j h
      simp only [L,mem_union,mem_filter]
      have := all j.val j.property
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have seen : P r ∨ P s ∨ P t₀ := by
    obtain ⟨j,hj⟩ := nz
    rcases all j.val j.property with e|e|e
    · exact .inl ⟨j,hj,e⟩
    · exact .inr (.inl ⟨j,hj,e⟩)
    exact .inr (.inr ⟨j,hj,e⟩)
  have positive (i) (h : P i) : 0 < (C.filter (T.Adj i)).card := by
    obtain ⟨j,_,e⟩ := h
    exact card_pos.mpr ⟨j.val,mem_filter.mpr ⟨j.property,e⟩⟩
  have inc (i) (h : P i) : (avail A {x,y,z} (g i) k q).card ≤
      ((S.biUnion F).filter fun z' => price A {x,y,z} k z' < q).card := by
    obtain ⟨j,hj,e⟩ := h
    apply card_le_card
    intro v hv
    obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,cost⟩
  have l := bound r
  have d := bound s
  have w := bound t₀
  rw [shape.left] at l
  rw [shape.mid] at d
  rw [shape.last] at w
  rcases good (P r) (P s) (P t₀) q hq seen
    (by rw [← shape.left];exact positive r)
    (by rw [← shape.mid];exact positive s) (fun _ => pos) with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
  · have i := inc _ h
    rw [gr] at i
    split_ifs at * <;> omega
  · have i := inc _ h
    rw [gs] at i
    split_ifs at * <;> omega
  have i := inc _ h
  rw [gt] at i
  split_ifs at * <;> omega
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

variable {B : Finset V} {f : V → ℕ} {x y z : V}

theorem endBudget (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (_xy : A x y) (yz : A y z) (nx : ¬A z x)
    (earlier : f x < f z ∨ f y < f z) : Budget A k m {x,y,z} z 0 := by
  have chooseR : ∃ r, ∀ u ∈ ({x,y,z} : Finset V), u ∉ beforeSet B f z → u ≠ z → u ∈ ({r} : Finset V) := by
    rcases earlier with h|h
    · exact ⟨y,by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind⟩
    exact ⟨x,by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind⟩
  have no : ∀ u ∈ ({x,y,z} : Finset V), ¬A z u := by
    have := ori _ _ yz
    have nz : ¬A z z := fun e => ori _ _ e e
    simp only [mem_insert,mem_singleton];grind
  obtain ⟨r,hr⟩ := chooseR
  intro q hq
  have e := transfer ori (ord.2 z hz) ({r} ∩ {x,y,z}) ∅
    (Z := {x,y,z}) (fun u a b c => mem_inter.mpr ⟨hr u a b c,a⟩)
    (fun u h e => (no u (mem_inter.mp h).2 e).elim) q hq
  have le := card_le_card (show ({r} : Finset V) ∩ {x,y,z} ⊆ {r} from inter_subset_left)
  rw [card_singleton] at le
  rw [card_empty] at e
  omega

theorem endBonus (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (hz : z ∈ B)
    (yz : A y z) (nx : ¬A z x)
    {w : V} (hw : w ∈ B) (zw : A z w) (low : f w < f z)
    (wx : ¬A w x) (wy : ¬A w y) : Budget A k m {x,y,z} z 0 := by
  have wy' : w ≠ y := by rintro rfl;exact ori _ _ yz zw
  have wx' : w ≠ x := by rintro rfl;exact nx zw
  have wz : w ≠ z := by rintro rfl;exact ori _ _ zw zw
  have no : ∀ u ∈ ({x,y,z} : Finset V), ¬A z u := by
    have := ori _ _ yz
    have nz : ¬A z z := fun e => ori _ _ e e
    simp only [mem_insert,mem_singleton];grind
  let Z : Finset V := {x,y,z}
  have dw : deg A w ≤ freeDeg A Z w := by
    apply card_le_card
    intro u hu
    have e := (mem_filter.mp hu).2
    have := ori _ _ zw
    exact mem_filter.mpr ⟨mem_univ _,by simp only [Z,mem_insert,mem_singleton];grind,e⟩
  have kw := totalDegree (ord.2 _ hw)
  intro q hq
  by_cases lq : q = 0
  · omega
  have aw : w ∈ avail A Z z k q := mem_filter.mpr
    ⟨mem_univ _,by simp [Z,wx',wy',wz],zw,by unfold price;omega⟩
  by_cases sq : q = 1
  · have := card_pos.mpr (show (avail A Z z k q).Nonempty from ⟨w,aw⟩)
    change q ≤ (avail A Z z k q).card + 0
    omega
  let O := offers A (beforeSet B f z) z k 3 (q-2)
  have h : q-2 < O.card := (ord.2 z hz).2 _ (by omega)
  have wo : w ∉ O := fun a => (mem_filter.mp a).2.1 (mem_filter.mpr ⟨hw,low⟩)
  have sub : insert w O ⊆ avail A Z z k q := by
    intro v hv
    rcases mem_insert.mp hv with rfl|j
    · exact aw
    obtain ⟨u,_,e,d⟩ := mem_filter.mp j
    have bound : freeDeg A (beforeSet B f z) v ≤ freeDeg A Z v + 2 := by
      let W := univ.filter fun i => i ∉ Z ∧ A v i
      have incl : (univ.filter fun i => i ∉ beforeSet B f z ∧ A v i) ⊆ W ∪ {x,y} := by
        intro i hi
        obtain ⟨l,_,vi⟩ := mem_filter.mp hi
        have := ori _ _ e
        simp only [mem_union,W,mem_filter,Z,mem_insert,mem_singleton];grind
      have two : ({x,y} : Finset V).card ≤ 2 := by
        have := card_insert_le x ({y} : Finset V)
        simpa using this
      exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left two _))
    exact mem_filter.mpr ⟨u,fun g => no _ g e,e,by unfold price; omega⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem wo] at le
  change q ≤ (avail A Z z k q).card + 0
  omega

omit [Fintype V] in
theorem pathFour (bad : ¬Paint A B 3) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, ∃ w ∈ B, A x y ∧ A y z ∧ A z w := by
  by_contra! h
  let P v := ∃ u ∈ B, A u v
  let Q v := ∃ u ∈ B, P u ∧ A u v
  apply bad
  refine ⟨fun v => if Q v then 2 else if P v then 1 else 0,fun _ _ => by dsimp only;split_ifs <;> decide,?_⟩
  intro x hx y hy e
  have p : P y := ⟨x,hx,e⟩
  have q : P x → Q y := fun u => ⟨x,hx,u,e⟩
  have n : ¬Q x := by
    rintro ⟨v,hv,⟨u,hu,uv⟩,vx⟩
    exact h _ hu _ hv _ hx _ hy uv vx e
  dsimp only
  split_ifs <;> first | decide | grind


theorem fullEnd (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (bad : ¬Paint A B 3) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, A x y ∧ A y z ∧ Budget A k m {x,y,z} z 0 := by
  by_contra! fail
  have top {a b c} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
      (ab : A a b) (bc : A b c) (ac : f a ≤ f c) (bl : f b ≤ f c) : False := by
    have af := ac.lt_of_ne (fun e => ori _ _ ab (by rw [ord.1 ha hc e];exact bc))
    have bf := bl.lt_of_ne (fun e => ori _ _ bc (by rw [ord.1 hb hc e];rw [ord.1 hb hc e] at bc;exact bc))
    apply fail _ ha _ hb _ hc ab bc
    intro q hq
    have g := transfer ori (ord.2 _ hc) ∅ ∅ (Z := {a,b,c})
      (by simp only [mem_insert,mem_singleton,beforeSet,mem_filter];grind)
      (by simp) q hq
    simpa using g
  have tri {a b c} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
      (ab : A a b) (bc : A b c) (ca : A c a) : False := by
    have := top ha hb hc ab bc
    have p := top hb hc ha bc ca
    have r := top hc ha hb ca ab
    grind
  have down {a b c} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
      (ab : A a b) (bc : A b c) : f c < f b := by
    apply lt_of_not_ge
    intro le
    have ne : f b ≠ f c := by
      intro eq
      have e := ord.1 hb hc eq
      subst c
      exact ori _ _ bc bc
    exact fail _ ha _ hb _ hc ab bc (endBudget ori ord ha hb hc ab bc
      (tri ha hb hc ab bc) (.inr (le.lt_of_ne ne)))
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd⟩ := pathFour bad
  have dc := down hb hc hd bc cd
  have da : ¬A d a := by
    intro e
    have := down hc hd ha cd e
    have i := down hd ha hb e ab
    have j := down ha hb hc ab bc
    omega
  exact fail _ ha _ hb _ hc ab bc (endBonus ori ord hc bc (tri ha hb hc ab bc)
    hd cd dc da (tri hb hc hd bc cd))

theorem fittedEnd (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 2 ≤ m) (room : m+3 ≤ k) : Fitted A k 0 0 m := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < m) room
  obtain ⟨x,hx,y,hy,z,hz,xy,yz,h⟩ := fullEnd ori ord bad
  have d (v) (hv : v ∈ B) : k ≤ deg A v + 1 + (0+0+m) := by
    have := totalDegree (ord.2 v hv)
    omega
  refine ⟨x,y,z,xy,yz,d _ hx,d _ hy,d _ hz,?_⟩
  intro u v w q hq nz pu pv _
  exact .inr (.inr ⟨by grind,by have := h q (by omega);simp_all only [ite_self]⟩)

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

variable {B : Finset V} {f : V → ℕ} {x y z : V} {a b c : ℕ}

omit [Fintype V] in
theorem middlePath (ori : ∀ x y, A x y → ¬ A y x)
    (inj : Set.InjOn f (B : Set V)) (bad : ¬Paint A B 3) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, A x y ∧ A y z ∧
      ((f x < f y ∧ f x < f z) ∨ (¬A z x ∧ (f x < f y ∨ f z < f y))) := by
  have ne {u v} (hu : u ∈ B) (hv : v ∈ B) (uv : A u v) : f u ≠ f v := by
    intro e
    have eq := inj hu hv e
    subst v
    exact ori _ _ uv uv
  by_contra! fail
  have tri {u v w} (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
      (uv : A u v) (vw : A v w) (wu : A w u) : False := by
    have n := ne hu hv uv
    have o := ne hv hw vw
    have p := ne hw hu wu
    have i := fail u hu v hv w hw uv vw
    have j := fail v hv w hw u hu vw wu
    have l := fail w hw u hu v hv wu uv
    grind
  obtain ⟨i,hi,j,hj,l,hl,n,hn,ij,jl,ln⟩ := pathFour bad
  have u := fail _ hi _ hj _ hl ij jl
  have v := fail _ hj _ hl _ hn jl ln
  have e := ne hj hl jl
  have g := tri hi hj hl ij jl
  have d := tri hj hl hn jl ln
  grind

theorem tripleRows (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z)
    (caseP : (f x < f y ∧ f x < f z) ∨ (¬A z x ∧ (f x < f y ∨ f z < f y))) :
    Budget A k m {x,y,z} x 3 ∧
    ((Budget A k m {x,y,z} y 0 ∧ Budget A k m {x,y,z} z 1) ∨
     (Budget A k m {x,y,z} y 1 ∧ Budget A k m {x,y,z} z 0)) := by
  have ne : f y ≠ f z := by
    intro e
    have eq := ord.1 hy hz e
    subst z
    exact ori _ _ yz yz
  have n := ori _ _ xy
  have o := ori _ _ yz
  let Z : Finset V := {x,y,z}
  have hxy : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have hyz : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  constructor
  · intro q hq
    have g := transfer ori (ord.2 _ hx) {y,z} {y,z} (Z:=Z)
      (by simp only [Z,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
    simp [hyz,Z] at g
    omega
  rcases ne.lt_or_gt with lt|lt
  · have l : f x < f y := by grind
    right
    constructor
    · intro q hq
      have g := transfer ori (ord.2 _ hy) {z} {z} (Z:=Z)
        (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
      simpa [Z] using g
    intro q hq
    have g := transfer ori (ord.2 _ hz) ∅ ∅ (Z:=Z)
      (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (by simp) q hq
    simpa [Z] using g
  left
  constructor
  · intro q hq
    have g := transfer ori (ord.2 _ hy) {x} ∅ (Z:=Z)
      (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind)
      (by simp only [mem_singleton];grind) q hq
    simpa [Z] using g
  intro q hq
  by_cases h : f x < f z
  · have g := transfer ori (ord.2 _ hz) {y} ∅ (Z:=Z)
      (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind)
      (by simp only [mem_singleton];grind) q hq
    simp [Z] at g
    omega
  have nx : ¬ A z x := by grind
  have g := transfer ori (ord.2 _ hz) {x,y} ∅ (Z:=Z)
    (by simp only [Z,mem_insert,mem_singleton];grind)
    (by simp only [mem_insert,mem_singleton];grind) q hq
  simpa [Z,hxy] using g

theorem fittedMiddle (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hb : 0 < b) (hc : 0 < c) (ha : a = 0 ∨ 3 ≤ b+c)
    (room : a+b+c+3 ≤ k) : Fitted A k a b c := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+b+c) room
  obtain ⟨x,hx,y,hy,z,hz,xy,yz,g⟩ := middlePath ori ord.1 bad
  obtain ⟨l,h⟩ := tripleRows ori ord hx hy hz xy yz g
  have d (v) (hv : v ∈ B) : k ≤ deg A v + 1 + (a+b+c) := by
    have := totalDegree (ord.2 v hv)
    omega
  refine ⟨x,y,z,xy,yz,d _ hx,d _ hy,d _ hz,?_⟩
  intro u v w q hq nz pu _ _
  have i := l q hq
  rcases h with ⟨r,s⟩|⟨r,s⟩ <;> specialize r q hq <;> specialize s q hq <;>
    split_ifs <;> grind

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

variable {B : Finset V} {f : V → ℕ} {x y z : V} {a b c : ℕ}

omit [Fintype V] in
theorem longFork (bad : ¬Paint A B 3)
    (up : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, A x y → A y z → f x < f y) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, ∃ w ∈ B, A x y ∧ A y z ∧ A z w ∧
      ∃ v ∈ B, A x v ∧ v ≠ y ∧ v ≠ z := by
  let L := B.powerset.filter fun C => ¬Paint A C 3
  obtain ⟨C,h,lo⟩ := exists_min_image L Finset.card
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  have sub := mem_powerset.mp (mem_filter.mp h).1
  have n := (mem_filter.mp h).2
  let S := C.filter fun i => ∃ j ∈ C, ∃ l ∈ C, ∃ r ∈ C, A i j ∧ A j l ∧ A l r
  obtain ⟨i,hi,j,hj,l,hl,r,hr,e⟩ := pathFour n
  obtain ⟨a,ha,low⟩ := exists_min_image S f ⟨i,mem_filter.mpr ⟨hi,j,hj,l,hl,r,hr,e⟩⟩
  obtain ⟨ac,b,bc,c,cc,d,dc,ab,bd,cd⟩ := mem_filter.mp ha
  have sourceA (v) (vc : v ∈ C) (va : A v a) : False :=
    (up _ (sub vc) _ (sub ac) _ (sub bc) va ab).not_ge
      (low v (mem_filter.mpr ⟨vc,a,ac,b,bc,c,cc,va,ab,bd⟩))
  refine ⟨a,sub ac,b,sub bc,c,sub cc,d,sub dc,ab,bd,cd,?_⟩
  by_contra! only
  have paint : Paint A (C.erase a) 3 := by
    by_contra fail
    exact (card_erase_lt_of_mem ac).not_ge
      (lo _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),fail⟩))
  obtain ⟨g,small,diff⟩ := paint
  have spare : ∃ i : ℕ, i < 3 ∧ i ≠ g b ∧ i ≠ g c := by
    by_contra! none
    have u := none 0 (by decide)
    have v := none 1 (by decide)
    have w := none 2 (by decide)
    grind
  obtain ⟨t,ht,p,q⟩ := spare
  apply n
  refine ⟨fun v => if v=a then t else g v,?_,?_⟩
  · intro v hv
    dsimp only
    split
    · exact ht
    next na => exact small _ (mem_erase.mpr ⟨na,hv⟩)
  intro v hv u hu vu
  have ua : u ≠ a := by rintro rfl;exact sourceA _ hv vu
  dsimp only
  rw [if_neg ua]
  split
  next va =>
    subst v
    by_cases ub : u = b
    · rwa [ub]
    rw [only _ (sub hu) vu ub];exact q
  next va => exact diff _ (mem_erase.mpr ⟨va,hv⟩) _ (mem_erase.mpr ⟨ua,hu⟩) vu

theorem turnBack (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) (back : f y < f x) (cy : A z x → f y < f z) :
    (Budget A k m {x,y,z} x 0 ∧ Budget A k m {x,y,z} z 1) ∨
    (Budget A k m {x,y,z} x 1 ∧ Budget A k m {x,y,z} z 0) := by
  let Z : Finset V := {x,y,z}
  have ne : f x ≠ f z := fun e => ori _ _ xy (by rw [ord.1 hx hz e];exact yz)
  have o := ori _ _ yz
  have hxy : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  rcases ne.lt_or_gt with l|l
  · right
    constructor
    · intro q hq
      have g := transfer ori (ord.2 _ hx) {z} {z} (Z:=Z)
        (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
      simpa [Z] using g
    intro q hq
    have g := transfer ori (ord.2 _ hz) ∅ ∅ (Z:=Z)
      (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (by simp) q hq
    simpa [Z] using g
  have xx : Budget A k m Z x 0 := by
    intro q hq
    have g := transfer ori (ord.2 _ hx) ∅ ∅ (Z:=Z)
      (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (by simp) q hq
    simpa [Z] using g
  by_cases zx : A z x
  · by_cases p : f y < f z
    · left
      refine ⟨xx,?_⟩
      intro q hq
      have g := transfer ori (ord.2 _ hz) {x} {x} (Z:=Z)
        (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
      simpa [Z] using g
    exact (p (cy zx)).elim
  left
  refine ⟨xx,?_⟩
  intro q hq
  have g := transfer ori (ord.2 _ hz) {x,y} ∅ (Z:=Z)
    (by simp only [Z,mem_insert,mem_singleton];grind)
    (by simp only [mem_insert,mem_singleton];grind) q hq
  simpa [Z,hxy] using g


theorem spareOne (ori : ∀ x y, A x y → ¬ A y x)
    {v : V} (xv : A x v) (vy : v ≠ y) (vz : v ≠ z)
    (degree : k ≤ deg A v + 3) (q : ℕ) (hq : 2 ≤ q) :
    0 < (avail A {x,y,z} x k q).card := by
  have vx : v ≠ x := by rintro rfl;exact ori _ _ xv xv
  have h := outside ori (insert v {x,y,z}) (mem_insert_self _ _) 2
    (.inr ⟨rfl,x,by simp,xv⟩)
  have z3 : ({x,y,z} : Finset V).card ≤ 3 := by
    have i := card_insert_le x ({y,z} : Finset V)
    have j := card_insert_le y ({z} : Finset V)
    rw [card_singleton] at j
    omega
  rw [card_insert_of_notMem (by simp [vx,vy,vz])] at h
  have inc : (univ.filter fun u => u ∉ insert v {x,y,z} ∧ A v u).card ≤ freeDeg A {x,y,z} v :=
    card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ _,
      fun l => (mem_filter.mp hu).2.1 (mem_insert_of_mem l),(mem_filter.mp hu).2.2⟩)
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by simp [vx,vy,vz],xv,by unfold price;omega⟩⟩

theorem fittedSides (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ha : 0 < a) (hc : 0 < c) (wide : a = 1 ∨ 3 ≤ b+c)
    (room : a+b+c+3 ≤ k) : Fitted A k a b c := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+b+c) room
  have d (v) (hv : v ∈ B) : k ≤ deg A v + 1 + (a+b+c) := by
    have := totalDegree (ord.2 v hv)
    omega
  by_contra no
  have up (i) (hi : i ∈ B) (j) (hj : j ∈ B) (l) (hl : l ∈ B)
      (ij : A i j) (jl : A j l) (ji : f j < f i) (cy : A l i → f j < f l) : False := by
    apply no
    refine ⟨i,j,l,ij,jl,d _ hi,d _ hj,d _ hl,?_⟩
    have h := turnBack ori ord hi hj hl ij jl ji cy
    have li : l ≠ i := by rintro rfl;exact ori _ _ ij jl
    have lo := ori _ _ ij
    intro u v w q hq nz _ _ _
    have g := transfer ori (ord.2 _ hj) {l,i} {l} (Z:={i,j,l})
      (by simp only [mem_insert,mem_singleton];grind)
      (by simp only [mem_insert,mem_singleton];grind) q hq
    simp [li] at g
    rcases h with ⟨r,s⟩|⟨r,s⟩ <;> specialize r q hq <;> specialize s q hq <;>
      split_ifs <;> grind
  have inc (i) (hi : i ∈ B) (j) (hj : j ∈ B) (l) (hl : l ∈ B)
      (ij : A i j) (jl : A j l) : f i < f j := by
    have ne : f i ≠ f j := by
      intro e
      have eq := ord.1 hi hj e
      subst j
      exact ori _ _ ij ij
    apply lt_of_not_ge
    intro ji
    apply up _ hi _ hj _ hl ij jl (ji.lt_of_ne ne.symm)
    intro li
    have nl : f j ≠ f l := by
      intro e
      have eq := ord.1 hj hl e
      subst l
      exact ori _ _ jl jl
    apply lt_of_not_ge
    intro lj
    exact up _ hj _ hl _ hi jl li (lj.lt_of_ne nl.symm) (fun _ => by omega)
  obtain ⟨i,hi,j,hj,l,hl,r,hr,ij,jl,lr,v,hv,iv,vj,vl⟩ := longFork bad inc
  have h := inc _ hi _ hj _ hl ij jl
  have g := inc _ hj _ hl _ hr jl lr
  have rows := tripleRows ori ord hi hj hl ij jl (.inl ⟨h,h.trans g⟩)
  have e : Budget A k (a+b+c) {i,j,l} l 0 := by
    intro q hq
    have t' := transfer ori (ord.2 _ hl) ∅ ∅ (Z:={i,j,l})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind) (by simp) q hq
    simpa using t'
  apply no
  refine ⟨i,j,l,ij,jl,d _ hi,d _ hj,d _ hl,?_⟩
  intro p u w q hq nz _ _ _
  have r1 := rows.1 q hq
  have r2 : q ≤ (avail A {i,j,l} j k q).card + 1 := by
    rcases rows.2 with ⟨le,_⟩|⟨le,_⟩ <;> specialize le q hq <;> omega
  have r3 := e q hq
  have r4 := spareOne ori iv vj vl (totalDegree (ord.2 v hv)) q
  split_ifs <;> grind

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

variable {a b c : ℕ} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

theorem readyThree (ori : ∀ x y, A x y → ¬ A y x) (hc : 0 < c)
    {x y z : V} (xy : A x y) (yz : A y z) (xz : ¬ A x z) (zx : ¬ A z x)
    (hx : Ready A k (a+b+c) x) (hy : Ready A k (a+b+c) y) (hz : Ready A k (a+b+c) z) :
    Fitted A k a b c := by
  have n := ori _ _ xy
  have o := ori _ _ yz
  have no (u) : ¬A u u := fun e => ori _ _ e e
  have size : ({x,y,z} : Finset V).card = 3 := by
    have p : x ≠ y := by rintro rfl;exact no _ xy
    have l : y ≠ z := by rintro rfl;exact no _ yz
    have d : x ≠ z := by rintro rfl;exact ori _ _ xy yz
    simp [p,l,d]
  refine ⟨x,y,z,xy,yz,hx.1.trans (by omega),hy.1.trans (by omega),hz.1.trans (by omega),?_⟩
  intro u v w q hq nz _ _ _
  have xx := no x
  have yy := no y
  have zz := no z
  have g := rawTransfer ori size (by simp) hx {y}
    (by simp only [mem_insert,mem_singleton];grind) q hq
  have i := rawTransfer ori size (by simp) hy {z}
    (by simp only [mem_insert,mem_singleton];grind) q hq
  have j := rawTransfer ori size (by simp) hz ∅
    (by simp only [mem_insert,mem_singleton];grind) q hq
  rw [card_singleton] at g i
  rw [card_empty] at j
  split_ifs <;> grind

theorem tripleSize (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a b c) :
    (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = a+b+c+3 ∧ a+b+c+3 ≤ k := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st : s ≠ t₀ := by have e := shape.st; rintro rfl;exact tree.1 _ _ e e
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have h := card_sdiff_add_card_eq_card shape.sub
  rw [shape.core,total] at h
  simp [rs,rt,st] at h
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  omega

def Covered (a b c : ℕ) := 2 ≤ a+b+c ∧ (a ≤ 1 ∨ 3 ≤ b+c)

theorem expandThree (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a b c) (scope : Covered a b c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have room := (tripleSize tree root shape).2
  have hc := shape.live
  unfold Covered at scope
  apply payTriple ori hk tree root shape
  by_cases e : a = 0
  · subst a
    by_cases g : b = 0
    · subst b
      exact fittedEnd ori chi (by omega) (by omega)
    exact fittedMiddle ori chi (by omega) hc (.inl rfl) room
  exact fittedSides ori chi (by omega) hc (by omega) room

theorem fiveChain (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a b c) (five : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 5) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have size := (tripleSize tree root shape).1
  have hc := shape.live
  exact expandThree ori hk chi tree root shape (by unfold Covered;omega)

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}

variable {B : Finset V} {f : V → ℕ}

omit [Fintype V] in
theorem forestCount (R : V → V → Prop) [DecidableRel R] (anti : ∀ x y, R x y → ¬ R y x)
    (C S : Finset V) (sub : S ⊆ C) (ne : C.Nonempty)
    (desc : ∀ x ∈ C, ∀ y ∈ C, R x y → f y < f x)
    (one : ∀ x ∈ C, (C.filter (R x)).card ≤ 1)
    (extra : S.card ≤ (C.filter fun x => ¬∃ y ∈ C, R x y).card)
    (dense : ∀ x ∈ C, x ∉ S → 2 ≤ (C.filter ((fromRel R).Adj x)).card)
    (high : ∀ x ∈ C, 3 ≤ (C.filter ((fromRel A).Adj x)).card)
    (incl : ∀ x ∈ C, (C.filter (A x)).card ≤ (C.filter (R x)).card + 1)
    (ori : ∀ x y, A x y → ¬A y x) : False := by
  let U := C \ S
  let D := C.filter fun x => ¬∃ y ∈ C, R x y
  let N x := (C.filter ((fromRel R).Adj x)).card
  have part := card_sdiff_add_card_eq_card sub
  have bound : ∑ x ∈ C, (C.filter (R x)).card ≤ U.card := by
    have e := sum_filter_add_sum_filter_not C (fun x => ¬∃ y ∈ C, R x y) (fun x => (C.filter (R x)).card)
    have n : ∑ x ∈ D, (C.filter (R x)).card = 0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (eq_empty_of_forall_notMem fun j hj =>
        (mem_filter.mp hi).2 ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    have l := sum_le_card_nsmul (C.filter fun x => ¬¬∃ y ∈ C, R x y)
      (fun x => (C.filter (R x)).card) 1 (fun x hx => one _ (mem_filter.mp hx).1)
    have a := card_filter_add_card_filter_not (s:=C) (fun x => ¬∃ y ∈ C, R x y)
    simp only [smul_eq_mul,mul_one] at l
    unfold D at n
    unfold U
    omega
  have tot : ∑ x ∈ C, N x ≤ 2*U.card := by
    unfold N
    rw [OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees R anti C]
    exact Nat.mul_le_mul_left _ bound
  have dn (x) (h : x ∈ U) := dense x (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have low : 2*U.card ≤ ∑ x ∈ U, N x := by
    simpa [mul_comm,N] using sum_le_sum dn
  have add : ∑ x ∈ U, N x + ∑ x ∈ S, N x = ∑ x ∈ C, N x := sum_sdiff sub
  have ns (x) (hx : x ∈ S) : N x = 0 := by
    have le := single_le_sum (f:=N) (fun i _ => Nat.zero_le _) hx
    omega
  by_cases nz : U.Nonempty
  · obtain ⟨v,hv,minimal⟩ := exists_min_image U f nz
    have sparse : ∑ x ∈ U, (U.filter (R x)).card < U.card := by
      have l := sum_lt_sum (s:=U) (f:=fun x => (U.filter (R x)).card) (g:=fun _ => 1)
        (fun x h => (card_le_card (filter_subset_filter _ (sdiff_subset : U ⊆ C))).trans (one x (mem_sdiff.mp h).1))
        (show ∃ x ∈ U, (U.filter (R x)).card < 1 from ⟨v,hv,by
          rw [show U.filter (R v) = ∅ from eq_empty_of_forall_notMem fun j hj => by
            obtain ⟨hj,e⟩ := mem_filter.mp hj
            exact (desc v (mem_sdiff.mp hv).1 j (mem_sdiff.mp hj).1 e).not_ge (minimal _ hj)]
          simp⟩)
      simpa using l
    have eq (x) (hx : x ∈ U) : N x = (U.filter ((fromRel R).Adj x)).card := by
      apply congrArg Finset.card
      ext y
      simp only [mem_filter,U,mem_sdiff]
      refine ⟨fun h => ⟨⟨h.1,fun hy => ?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      have g : 0 < N y := card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h.2.symm⟩⟩
      exact g.ne' (ns y hy)
    rw [sum_congr rfl eq,OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees R anti U] at low
    exact sparse.not_ge (Nat.le_of_mul_le_mul_left low (by decide))
  have u := not_nonempty_iff_eq_empty.mp nz
  have out : ∑ x ∈ C, (C.filter (A x)).card ≤ C.card := by
    have le := sum_le_sum incl
    rw [sum_add_distrib] at le
    simp only [u,card_empty] at bound
    simpa [Nat.eq_zero_of_le_zero bound] using le
  have top := sum_le_sum high
  rw [OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori C] at top
  simp only [sum_const,smul_eq_mul] at top
  change C.card * 3 ≤ 2 * ∑ x ∈ C, (C.filter (A x)).card at top
  have := card_pos.mpr ne
  omega


set_option maxHeartbeats 2200000 in
omit [Fintype V] in
theorem goodFork (ori : ∀ x y, A x y → ¬ A y x)
    (inj : Set.InjOn f (B : Set V)) (bad : ¬Paint A B 3) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, A x y ∧ A x z ∧ f y < f z ∧
      (f x < f y ∨ ¬ A y z) := by
  by_contra! fail
  apply bad
  suffices sparse : ∀ C ⊆ B, C.Nonempty →
      ∃ v ∈ C, (C.filter ((fromRel A).Adj v)).card < (univ : Finset (Fin 3)).card by
    obtain ⟨g,_,diff⟩ := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor
      (fromRel A) (by decide : 0 < 3) (fun _ => univ) B sparse
    exact ⟨fun v => (g v).val,fun v _ => (g v).isLt,fun i hi j hj e eq =>
      diff _ hi _ hj ⟨by rintro rfl;exact ori _ _ e e,.inl e⟩ (Fin.ext eq)⟩
  intro C sub ne
  by_contra! high
  simp only [card_univ,Fintype.card_fin] at high
  have pair {x y z} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
      (xy : A x y) (xz : A x z) (lt : f y < f z) : f y < f x ∧ A y z := by
    have h := fail _ (sub hx) _ (sub hy) _ (sub hz) xy xz lt
    have e : f x ≠ f y := by
      intro eq
      have g := inj (sub hx) (sub hy) eq
      subst y
      exact ori _ _ xy xy
    exact ⟨by omega,h.2⟩
  let M (x y : V) := A x y ∧ ∀ z ∈ C, A x z → f z ≤ f y
  let R (x y : V) := A x y ∧ ¬ M x y
  let S := C.filter fun y => ∃ x ∈ C, M x y
  have mn {x y z} (hy : y ∈ C) (hz : z ∈ C) (e : M x y) (g : M x z) : y = z :=
    inj (sub hy) (sub hz) (le_antisymm (g.2 _ hy e.1) (e.2 _ hz g.1))
  have lastV {x y} (hy : y ∈ C) (e : A x y) : ∃ z ∈ C, M x z := by
    obtain ⟨z,hz,b⟩ := exists_max_image (C.filter (A x)) f ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
    exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,fun u hu g => b _ (mem_filter.mpr ⟨hu,g⟩)⟩
  have side {x y z} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (e : R x y) (g : M x z) :
      f y < f x ∧ M y z := by
    have yz := (g.2 y hy e.1).lt_of_ne (fun eq => e.2 (by rw [inj (sub hy) (sub hz) eq];exact g))
    obtain ⟨p,q⟩ := pair hx hy hz e.1 g.1 yz
    refine ⟨p,q,fun v hv yv => le_of_not_gt fun lt => ?_⟩
    have i := (pair hy hz hv q yv lt).1
    omega
  have ds (x) (hx : x ∈ C) (y) (hy : y ∈ C) (e : R x y) : f y < f x := by
    obtain ⟨z,hz,g⟩ := lastV hy e.1
    exact (side hx hy hz e g).1
  have one (x) (hx : x ∈ C) : (C.filter (R x)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨ic,ei⟩ := mem_filter.mp hi
    obtain ⟨jc,ej⟩ := mem_filter.mp hj
    obtain ⟨z,hz,g⟩ := lastV ic ei.1
    have p := (side hx ic hz ei g).2
    have q := (side hx jc hz ej g).2
    have h := (g.2 _ ic ei.1).lt_of_ne (fun e => ei.2 (by rw [inj (sub ic) (sub hz) e];exact g))
    have l := (g.2 _ jc ej.1).lt_of_ne (fun e => ej.2 (by rw [inj (sub jc) (sub hz) e];exact g))
    apply inj (sub ic) (sub jc)
    rcases lt_trichotomy (f i) (f j) with ij|ij|ij
    · have a := (pair hx ic jc ei.1 ej.1 ij).2
      have := (pair ic jc hz a p.1 l).1
      omega
    · exact ij
    have a := (pair hx jc ic ej.1 ei.1 ij).2
    have := (pair jc ic hz a q.1 h).1
    omega
  have ex (v) (hv : v ∈ S) : ∃ i ∈ C, M i v ∧ ¬∃ j ∈ C, R i j := by
    obtain ⟨vc,p,hp,e⟩ := mem_filter.mp hv
    obtain ⟨i,hi,h⟩ := exists_min_image (C.filter fun j => M j v) f
      ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
    obtain ⟨ic,iv⟩ := mem_filter.mp hi
    refine ⟨i,ic,iv,?_⟩
    rintro ⟨j,hj,ij⟩
    have w := side ic hj vc ij iv
    exact w.1.not_ge (h j (mem_filter.mpr ⟨hj,w.2⟩))
  have spare (x) (_hx : x ∈ C) :
      (C.filter (A x)).card ≤ (C.filter (R x)).card + 1 := by
    by_cases h : ∃ z ∈ C, M x z
    · obtain ⟨z,hz,g⟩ := h
      apply le_trans _ (card_insert_le z _)
      apply card_le_card
      intro v hv
      obtain ⟨vc,e⟩ := mem_filter.mp hv
      by_cases p : M x v
      · exact mem_insert.mpr (.inl (mn vc hz p g))
      exact mem_insert_of_mem (mem_filter.mpr ⟨vc,e,p⟩)
    have nn : C.filter (A x) = ∅ := eq_empty_of_forall_notMem (fun _ hv =>
      h (lastV (mem_filter.mp hv).1 (mem_filter.mp hv).2))
    simp [nn]
  refine forestCount R (fun i j e g => ori _ _ e.1 g.1) C S (filter_subset _ _) ne ds one ?_ ?_ high spare ori
  · choose! g hg mg ng using ex
    exact card_le_card_of_injOn g (fun i hi => mem_filter.mpr ⟨hg _ hi,ng _ hi⟩)
      (fun i hi j hj eq => mn (mem_filter.mp hi).1 (mem_filter.mp hj).1
        (mg i hi) (by rw [eq];exact mg j hj))
  intro v hv ns
  let N := C.filter ((fromRel R).Adj v)
  have h := high v hv
  have le : (C.filter ((fromRel A).Adj v)).card ≤ N.card + 1 := by
    have aux (z) (g : ∀ i ∈ C, M v i → i = z) :
        C.filter ((fromRel A).Adj v) ⊆ insert z N := by
      intro i hi
      obtain ⟨ic,e⟩ := mem_filter.mp hi
      obtain ⟨neq,p|p⟩ := (fromRel_adj _ _ _).mp e
      · by_cases m : M v i
        · exact mem_insert.mpr (.inl (g i ic m))
        exact mem_insert_of_mem (mem_filter.mpr ⟨ic,neq,.inl ⟨p,m⟩⟩)
      exact mem_insert_of_mem (mem_filter.mpr ⟨ic,neq,.inr ⟨p,fun m =>
        ns (mem_filter.mpr ⟨hv,i,ic,m⟩)⟩⟩)
    by_cases e : ∃ z ∈ C, M v z
    · obtain ⟨z,hz,g⟩ := e
      exact (card_le_card (aux z (fun _ ic m => mn ic hz m g))).trans (card_insert_le _ _)
    exact (card_le_card (aux v (fun i ic m => (e ⟨i,ic,m⟩).elim))).trans (card_insert_le _ _)
  change 2 ≤ N.card
  omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
def ForkFit (A : V → V → Prop) (k a b c : ℕ) :=
  ∃ x y z, A x y ∧ A x z ∧ y ≠ z ∧
    k ≤ deg A x + 1 + (a+b+c) ∧ k ≤ deg A y + 1 + (a+b+c) ∧
    k ≤ deg A z + 1 + (a+b+c) ∧ Joint A k a b c x y z

variable {a b c : ℕ} {T : Digraph (Fin k)} {r s t₀ : Fin k}

structure ForkShape (T : Digraph (Fin k)) (r s t₀ : Fin k) (C : Finset (Fin k))
    (a b c : ℕ) : Prop where
  rs : T.Adj r s
  st : T.Adj r t₀
  sep : s ≠ t₀
  sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t₀}
  cover : ∀ i ∈ C, T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i
  left : (C.filter (T.Adj r)).card = a
  mid : (C.filter (T.Adj s)).card = b
  last : (C.filter (T.Adj t₀)).card = c
  live : 0 < c

set_option maxHeartbeats 2000000 in
theorem payForkShape (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : ForkShape T r s t₀ C a b c)
    (fitted : ForkFit A k a b c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨x,y,z,xy,yz,zn,hx,hy,hz,good⟩ := fitted
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st := shape.sep
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := shape.core
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [shape.core] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have pos := shape.live
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy

  have xz : x ≠ z := by rintro rfl;exact ori _ _ yz yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [shape.core];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v
  refine (cutsPay ori hk tree root C (card_pos.mp (by omega)) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ (price A {x,y,z} k) ?_ ?_).1
  · intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e shape.rs)
    exact ir (uniq _ _ _ e shape.st)
  · intro i ci
    rcases all i ci with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  · rw [shape.core]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i j e h
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e shape.rs,gr,gs];exact xy
    rw [uniq _ _ _ e shape.st,gr,gt];exact yz
  · intro i h _ _
    rw [shape.core] at h
    rw [total]
    simp only [mem_insert,mem_singleton] at h
    grind
  · intro i v h
    rw [core]
    exact (mem_filter.mp h).2
  · intro i v _
    right
    rw [core,count]
    unfold price
    omega
  intro S q hq
  rw [total] at hq ⊢
  by_cases nz : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
  let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
  let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
  have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
    split
    · exact card_le_card_of_injOn Subtype.val
        (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    next h =>
      have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
        (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      simp [num,eq]
  have size : S.card ≤ num r + num s + num t₀ := by
    let L (i : Fin k) := S.filter fun j => T.Adj i j.val
    have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
      intro j h
      simp only [L,mem_union,mem_filter]
      have := all j.val j.property
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have seen : P r ∨ P s ∨ P t₀ := by
    obtain ⟨j,hj⟩ := nz
    rcases all j.val j.property with e|e|e
    · exact .inl ⟨j,hj,e⟩
    · exact .inr (.inl ⟨j,hj,e⟩)
    exact .inr (.inr ⟨j,hj,e⟩)
  have positive (i) (h : P i) : 0 < (C.filter (T.Adj i)).card := by
    obtain ⟨j,_,e⟩ := h
    exact card_pos.mpr ⟨j.val,mem_filter.mpr ⟨j.property,e⟩⟩
  have inc (i) (h : P i) : (avail A {x,y,z} (g i) k q).card ≤
      ((S.biUnion F).filter fun z' => price A {x,y,z} k z' < q).card := by
    obtain ⟨j,hj,e⟩ := h
    apply card_le_card
    intro v hv
    obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,cost⟩
  have l := bound r
  have d := bound s
  have w := bound t₀
  rw [shape.left] at l
  rw [shape.mid] at d
  rw [shape.last] at w
  rcases good (P r) (P s) (P t₀) q hq seen
    (by rw [← shape.left];exact positive r)
    (by rw [← shape.mid];exact positive s) (fun _ => pos) with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
  · have i := inc _ h
    rw [gr] at i
    split_ifs at * <;> omega
  · have i := inc _ h
    rw [gs] at i
    split_ifs at * <;> omega
  have i := inc _ h
  rw [gt] at i
  split_ifs at * <;> omega

variable {C : Finset (Fin k)}
theorem forkSize (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ForkShape T r s t₀ C a b c) :
    (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = a+b+c+3 ∧ a+b+c+3 ≤ k := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st := shape.sep
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have h := card_sdiff_add_card_eq_card shape.sub
  rw [shape.core,total] at h
  simp [rs,rt,st] at h
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  omega

theorem expandFork (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ForkShape T r s t₀ C a b c) (hb : 0 < b)
    (scope : a = 0 ∨ 3 ≤ b+c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have room := (forkSize tree root shape).2
  have hc := shape.live
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+b+c) room
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,lt,g⟩ := goodFork ori ord.1 bad
  have d (v) (hv : v ∈ B) : k ≤ deg A v + 1 + (a+b+c) := by
    have := totalDegree (ord.2 v hv)
    omega
  have n := ori _ _ xy
  have o := ori _ _ xz
  have ne : y ≠ z := by rintro rfl;omega
  have xn : x ≠ z := by rintro rfl;exact o xz
  refine payForkShape ori hk tree root shape ⟨x,y,z,xy,xz,ne,d _ hx,d _ hy,d _ hz,?_⟩
  intro u v w q hq nz pu _ _
  let Z : Finset V := {x,y,z}
  have l := transfer ori (ord.2 _ hx) {y,z} {y,z} (Z:=Z)
    (by simp only [Z,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
  simp [ne,Z] at l
  have j := transfer ori (ord.2 _ hz) {x} ∅ (Z:=Z)
    (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind)
    (by simp only [mem_singleton];grind) q hq
  simp [Z] at j
  have i : q ≤ (avail A {x,y,z} y k q).card + 1 := by
    rcases g with p|p
    · have h := transfer ori (ord.2 _ hy) {z} {z} (Z:=Z)
        (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
      simpa [Z] using h
    have h := transfer ori (ord.2 _ hy) {x,z} ∅ (Z:=Z)
      (by simp only [Z,mem_insert,mem_singleton];grind)
      (by simp only [mem_insert,mem_singleton];grind) q hq
    simpa [Z,xn] using h
  split_ifs <;> grind

end OutwardFan
/- Burr P6 DI • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. New section from cutsSave. See expandTwoLast and narrowThree. -/

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
variable {T : Digraph (Fin k)} {r : Fin k}
set_option maxHeartbeats 1600000 in
theorem cutsSave (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (nz : C.Nonempty) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (prior : ∀ i ∈ C, ∃ p, T.Adj p i)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + C.card))
    (F : ↥C → Finset V)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (pay : ∀ i z, z ∈ F i → k ≤ deg A z + 2 + cost z ∨
      k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + cost z)
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T ∧ ((∀ z, cost z = 0 → k ≤ deg A z + 2) → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T) := by
  obtain ⟨f,p,fi,pi,good⟩ := (jointHall F cost C.card).mp cuts
  let index (i : ↥C) : Fin C.card := ⟨p i,(good i).2.2⟩
  have mono : Function.Injective index := fun _ _ e => pi (congrArg Fin.val e)
  let idx : ↥C ≃ Fin C.card := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mono,by simp⟩)
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed _ _ (good i).1).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
  have ok : Core A T G := by
    constructor
    · intro i hi j hj eq
      by_cases a : i ∈ C <;> by_cases b : j ∈ C
      · rw [gf ⟨i,a⟩,gf ⟨j,b⟩] at eq
        exact congrArg Subtype.val (fi eq)
      · exact (sep ⟨i,a⟩ _ (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)).elim
      · exact (sep ⟨j,b⟩ _ (mem_sdiff.mpr ⟨hi,a⟩) (by simpa [G,a,b] using eq.symm)).elim
      exact inj (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)
    intro i j e hj
    have a : i ∉ C := fun hi => terminal i hi j e hj
    by_cases b : j ∈ C
    · simpa [G,a,b] using (allowed _ _ (good ⟨j,b⟩).1).2 i e
    simpa [G,a,b] using arcs _ _ e (mem_sdiff.mpr ⟨hj,b⟩)
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + (idx i).val := by
    have le : cost (f i) ≤ (idx i).val := (good i).2.1
    rcases pay i _ (good i).1 with h|h
    · apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,prior _ i.property⟩)
      rw [gf];omega
    apply freeLeaf ori tree root C sub (g := g) (fun a ha => by simp [G,ha]) i.property j e
    rw [gf];omega
  have hall : ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G)).card := by
    refine gradedHall (d := C.card) _ ?_ (fun i => leaf (idx.symm i))
      (ileaf.comp idx.symm.injective) ?_
    · intro j
      have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
      obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
      by_cases ci : i ∈ C
      · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
      rcases base i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) j e with d|⟨p,d⟩
      · apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
        simpa only [G,dif_neg ci] using d
      apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,p⟩)
      simpa only [G,dif_neg ci] using d
    intro i
    simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))
  refine ⟨⟨G,ok.1,ok.2,hall⟩,?_⟩
  intro tall
  let zero : Fin C.card := ⟨0,card_pos.mpr nz⟩
  let i := idx.symm zero
  obtain ⟨u,ui⟩ := prior _ i.property
  apply holdBack tree root ok hall ui (leaf i) (edge i)
  rw [gf]
  have eq : p i = 0 := congrArg Fin.val (idx.apply_symm_apply zero)
  apply tall
  have := (good i).2.1
  omega


def Relaxed (A : V → V → Prop) (k a b c : ℕ) :=
  ∃ x y z, A x y ∧ A y z ∧
    k ≤ deg A x + 1 + (a+b+c) ∧ k ≤ deg A y + 2 + (a+b+c) ∧
    k ≤ deg A z + 1 + (a+b+c) ∧ Joint A k a b c x y z

variable {a b c : ℕ} {T : Digraph (Fin k)} {r s t₀ : Fin k}

set_option maxHeartbeats 2000000 in
theorem payRelaxed (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : Triple T r s t₀ C a b c)
    (fitted : Relaxed A k a b c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨x,y,z,xy,yz,hx,hy,hz,good⟩ := fitted
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st : s ≠ t₀ := by have e := shape.st; rintro rfl;exact tree.1 _ _ e e
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := shape.core
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [shape.core] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have pos := shape.live
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have zn : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  have xz : x ≠ z := by rintro rfl;exact ori _ _ xy yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [shape.core];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v
  refine (cutsSave ori hk tree root C (card_pos.mp (by omega)) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ (price A {x,y,z} k) ?_ ?_).1
  · intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e shape.rs)
    exact is' (uniq _ _ _ e shape.st)
  · intro i ci
    rcases all i ci with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  · rw [shape.core]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i j e h
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e shape.rs,gr,gs];exact xy
    rw [uniq _ _ _ e shape.st,gs,gt];exact yz
  · intro i h _ _
    rw [shape.core] at h
    rw [total]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · left; rwa [gr]
    · right; exact ⟨⟨_,shape.rs⟩,by rwa [gs]⟩
    left; rwa [gt]
  · intro i v h
    rw [core]
    exact (mem_filter.mp h).2
  · intro i v _
    right
    rw [core,count]
    unfold price
    omega
  intro S q hq
  rw [total] at hq ⊢
  by_cases nz : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
  let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
  let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
  have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
    split
    · exact card_le_card_of_injOn Subtype.val
        (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    next h =>
      have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
        (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      simp [num,eq]
  have size : S.card ≤ num r + num s + num t₀ := by
    let L (i : Fin k) := S.filter fun j => T.Adj i j.val
    have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
      intro j h
      simp only [L,mem_union,mem_filter]
      have := all j.val j.property
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have seen : P r ∨ P s ∨ P t₀ := by
    obtain ⟨j,hj⟩ := nz
    rcases all j.val j.property with e|e|e
    · exact .inl ⟨j,hj,e⟩
    · exact .inr (.inl ⟨j,hj,e⟩)
    exact .inr (.inr ⟨j,hj,e⟩)
  have positive (i) (h : P i) : 0 < (C.filter (T.Adj i)).card := by
    obtain ⟨j,_,e⟩ := h
    exact card_pos.mpr ⟨j.val,mem_filter.mpr ⟨j.property,e⟩⟩
  have inc (i) (h : P i) : (avail A {x,y,z} (g i) k q).card ≤
      ((S.biUnion F).filter fun z' => price A {x,y,z} k z' < q).card := by
    obtain ⟨j,hj,e⟩ := h
    apply card_le_card
    intro v hv
    obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,cost⟩
  have l := bound r
  have d := bound s
  have w := bound t₀
  rw [shape.left] at l
  rw [shape.mid] at d
  rw [shape.last] at w
  rcases good (P r) (P s) (P t₀) q hq seen
    (by rw [← shape.left];exact positive r)
    (by rw [← shape.mid];exact positive s) (fun _ => pos) with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
  · have i := inc _ h
    rw [gr] at i
    split_ifs at * <;> omega
  · have i := inc _ h
    rw [gs] at i
    split_ifs at * <;> omega
  have i := inc _ h
  rw [gt] at i
  split_ifs at * <;> omega
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
variable {B P : Finset V} {f : V → ℕ} {x y z u v : V}

theorem payExit (ori : ∀ x y, A x y → ¬ A y x) (xv : A x v)
    (vu : v ≠ u) (vz : v ≠ z) (q : ℕ) (pos : 0 < q)
    (ok : k ≤ deg A v + q + 1 ∨ (k ≤ deg A v + q + 2 ∧ ¬ A v z)) :
    v ∈ avail A {x,u,z} x k q := by
  have vx : v ≠ x := by rintro rfl;exact ori _ _ xv xv
  have n := ori _ _ xv
  refine mem_filter.mpr ⟨mem_univ _,by simp [vx,vu,vz],xv,?_⟩
  let F := univ.filter fun j => j ∉ ({x,u,z} : Finset V) ∧ A v j
  have le (D : Finset V) (h : ∀ w ∈ ({x,u,z} : Finset V), A v w → w ∈ D) :
      deg A v ≤ freeDeg A {x,u,z} v + D.card := by
    have sub : univ.filter (A v) ⊆ F ∪ D := by
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      by_cases e : j ∈ ({x,u,z} : Finset V)
      · exact mem_union_right _ (h _ e b)
      exact mem_union_left _ (mem_filter.mpr ⟨a,e,b⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  unfold price
  rcases ok with d|⟨d,no⟩
  · have r := le {u,z} (by simp only [mem_insert,mem_singleton]; grind)
    have := card_insert_le u ({z} : Finset V)
    rw [card_singleton] at this
    omega
  have r := le {u} (by simp only [mem_insert,mem_singleton]; grind)
  rw [card_singleton] at r
  omega

theorem swapBudget (ori : ∀ x y, A x y → ¬ A y x)
    (h : Stock A P x k 3 m) (low : ∀ w, A x w → A w z →
      k ≤ deg A w + m + 2 → deg A u ≤ deg A w) :
    Budget A k m {x,u,z} x (if A x z then 2 else 1) := by
  intro q hq
  by_cases small : q ≤ 1
  · split <;> omega
  let D := if A x z then ({z} : Finset V) else ∅
  have dd : D.card ≤ 1 := by unfold D;split <;> simp
  have lost (w) (e : A x w) (eq : w = z) : w ∈ D := by subst w;simp [D,e]
  have base (i w) (e : w ∈ offers A P x k 3 i) :
      A x w ∧ k ≤ deg A w + 3 + i := by
    obtain ⟨_,_,a,b⟩ := mem_filter.mp e
    have h' : freeDeg A P w ≤ deg A w :=
      card_le_card fun _ hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
    exact ⟨a,by omega⟩
  let F := avail A {x,u,z} x k q
  have eq : (if A x z then 2 else 1) = D.card + 1 := by unfold D;split <;> simp
  rw [eq]
  change q ≤ F.card + (D.card + 1)
  by_cases bad : deg A u + 1 + q < k
  · have sub : offers A P x k 3 (q-2) ⊆ F ∪ D := by
      intro w hw
      obtain ⟨e,g⟩ := base _ _ hw
      by_cases wz : w=z
      · exact mem_union_right _ (lost w e wz)
      have wu : w ≠ u := by rintro rfl;omega
      exact mem_union_left _ (payExit ori e wu wz q (by omega) (.inl (by omega)))
    have := (card_le_card sub).trans (card_union_le _ _)
    have := h.2 (q-2) (by omega)
    omega
  have sub : offers A P x k 3 (q-1) ⊆ insert u (F ∪ D) := by
    intro w hw
    obtain ⟨e,g⟩ := base _ _ hw
    by_cases wu : w=u
    · exact mem_insert.mpr (.inl wu)
    apply mem_insert_of_mem
    by_cases wz : w=z
    · exact mem_union_right _ (lost w e wz)
    apply mem_union_left
    apply payExit ori e wu wz q (by omega)
    by_cases t : A w z
    · have := low w e t (by omega)
      exact .inl (by omega)
    exact .inr ⟨by omega,t⟩
  have := card_le_card sub
  have := card_insert_le u (F ∪ D)
  have := card_union_le F D
  have := h.2 (q-1) (by omega)
  omega

theorem swapLast (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (hx : x ∈ B) (hz : z ∈ B)
    (lt : f x < f z) (uz : A u z) : Budget A k m {x,u,z} z 0 := by
  intro q hq
  have n := ori _ _ uz
  have h := transfer ori (ord.2 z hz) {u} ∅ (Z:={x,u,z})
    (by simp only [mem_insert,mem_singleton,beforeSet,mem_filter];grind)
    (by simp only [mem_singleton];grind) q hq
  simpa using h

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
variable {a b c : ℕ} {B : Finset V} {f : V → ℕ} {x y z : V}

theorem swapRoute (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 (a+0+c)) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) (lt : f x < f z)
    (hc : 0 < c) (hm : 2 ≤ a+0+c) (ok : A x z → 2 ≤ c) :
    Relaxed A k a 0 c := by
  let I := univ.filter fun u => A x u ∧ A u z ∧ k ≤ deg A u + (a+0+c) + 2
  have d (v) (hv : v ∈ B) := totalDegree (ord.2 v hv)
  have dy := d y hy
  obtain ⟨u,hu,lo⟩ := exists_min_image I (deg A)
    ⟨y,mem_filter.mpr ⟨mem_univ _,xy,yz,by omega⟩⟩
  obtain ⟨_,xu,uz,du⟩ := mem_filter.mp hu
  have s := swapBudget ori (ord.2 _ hx) (z:=z) (u:=u)
    (fun w e g h => lo w (mem_filter.mpr ⟨mem_univ _,e,g,h⟩))
  have t' := swapLast ori ord hx hz lt uz
  have dx := d _ hx
  have dz := d _ hz
  refine ⟨x,u,z,xu,uz,by omega,by omega,by omega,?_⟩
  intro p r w q hq nz _ pr _
  specialize s q hq
  specialize t' q hq
  split_ifs at * <;> grind

theorem forcedOrder (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 (a+b+c)) (ha : 0 < a) (hc : 0 < c)
    (no : ¬ Fitted A k a b c) :
    ∀ i ∈ B, ∀ j ∈ B, ∀ l ∈ B, A i j → A j l → f i < f j := by
  have d (v) (hv : v ∈ B) : k ≤ deg A v + 1 + (a+b+c) := by
    have := totalDegree (ord.2 v hv)
    omega
  have up (i) (hi : i ∈ B) (j) (hj : j ∈ B) (l) (hl : l ∈ B)
      (ij : A i j) (jl : A j l) (ji : f j < f i) (cy : A l i → f j < f l) : False := by
    apply no
    refine ⟨i,j,l,ij,jl,d _ hi,d _ hj,d _ hl,?_⟩
    have h := turnBack ori ord hi hj hl ij jl ji cy
    have li : l ≠ i := by rintro rfl;exact ori _ _ ij jl
    have lo := ori _ _ ij
    intro u v w q hq nz _ _ _
    have g := transfer ori (ord.2 _ hj) {l,i} {l} (Z:={i,j,l})
      (by simp only [mem_insert,mem_singleton];grind)
      (by simp only [mem_insert,mem_singleton];grind) q hq
    simp [li] at g
    rcases h with ⟨r,s⟩|⟨r,s⟩ <;> specialize r q hq <;> specialize s q hq <;>
      split_ifs <;> grind
  have inc (i) (hi : i ∈ B) (j) (hj : j ∈ B) (l) (hl : l ∈ B)
      (ij : A i j) (jl : A j l) : f i < f j := by
    have ne : f i ≠ f j := by
      intro e
      have eq := ord.1 hi hj e
      subst j
      exact ori _ _ ij ij
    apply lt_of_not_ge
    intro ji
    apply up _ hi _ hj _ hl ij jl (ji.lt_of_ne ne.symm)
    intro li
    have nl : f j ≠ f l := by
      intro e
      have eq := ord.1 hj hl e
      subst l
      exact ori _ _ jl jl
    apply lt_of_not_ge
    intro lj
    exact up _ hj _ hl _ hi jl li (lj.lt_of_ne nl.symm) (fun _ => by omega)
  exact inc

theorem noRelaxed (h : ¬Relaxed A k a b c) : ¬ Fitted A k a b c := by
  rintro ⟨x,y,z,e,g,i,j,l,w⟩
  exact h ⟨x,y,z,e,g,i,by omega,l,w⟩

theorem twoLast (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ha : 0 < a) (hc : 2 ≤ c) (room : a+0+c+3 ≤ k) : Relaxed A k a 0 c := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+0+c) room
  by_contra h
  have inc := forcedOrder ori ord ha (by omega) (noRelaxed h)
  obtain ⟨i,hi,j,hj,l,hl,r,hr,ij,jl,lr⟩ := pathFour bad
  exact h (swapRoute ori ord hi hj hl ij jl
    ((inc i hi j hj l hl ij jl).trans (inc j hj l hl r hr jl lr)) (by omega) (by omega) (fun _ => hc))

variable {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
theorem expandTwoLast (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 0 c) (hc : 2 ≤ c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_cases ha : 0 < a
  · exact payRelaxed ori hk tree root shape (twoLast ori chi ha hc (tripleSize tree root shape).2)
  exact expandThree ori hk chi tree root shape (by unfold Covered;omega)
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
variable {P B : Finset V} {x y z : V} {a b c : ℕ} {f : V → ℕ}

/-- A failure at loss two forces an exact degree layer, not just a low neighbour. -/
def DoubleHit (A : V → V → Prop) (k m : ℕ) (x y z : V) :=
  A x y ∧ A x z ∧ ∃ q, 3 ≤ q ∧ q ≤ m ∧
    (avail A {x,y,z} x k q).card + 3 = q ∧
    ∃ v, A x v ∧ A v y ∧ A v z ∧ deg A v + q + 2 = k

theorem tightTwo (ori : ∀ x y, A x y → ¬ A y x)
    (h : Stock A P x k 3 m) (ne : y ≠ z)
    (fail : ¬Budget A k m {x,y,z} x 2) : DoubleHit A k m x y z := by
  unfold Budget at fail
  push Not at fail
  obtain ⟨q,hq,lt⟩ := fail
  have g := transfer ori h {y,z} {y,z} (Z:={x,y,z})
    (by simp only [mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
  simp [ne] at g
  let F := avail A {x,y,z} x k q
  have small : F.card + 2 < q := lt
  have hi := h.2 (q-2) (by omega)
  have base (i w) (e : w ∈ offers A P x k 3 i) :
      A x w ∧ k ≤ deg A w + 3 + i := by
    obtain ⟨_,_,a,b⟩ := mem_filter.mp e
    have h' : freeDeg A P w ≤ deg A w :=
      card_le_card fun _ hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
    exact ⟨a,by omega⟩
  have forced (v w : V) (hw : v = y ∧ w = z ∨ v = z ∧ w = y) : A x v := by
    by_contra n
    have sub : offers A P x k 3 (q-2) ⊆ insert w F := by
      intro j hj
      obtain ⟨e,d⟩ := base _ _ hj
      by_cases jw : j=w
      · exact mem_insert.mpr (.inl jw)
      have jv : j ≠ v := by rintro rfl;exact n e
      exact mem_insert_of_mem (payExit ori e (by grind) (by grind) q (by omega) (.inl (by omega)))
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  refine ⟨forced _ _ (.inl ⟨rfl,rfl⟩),forced _ _ (.inr ⟨rfl,rfl⟩),q,by omega,hq,by omega,?_⟩
  have missing : ¬ offers A P x k 3 (q-1) ⊆ insert y (insert z F) := by
    intro sub
    have := card_le_card sub
    have := card_insert_le y (insert z F)
    have := card_insert_le z F
    have := h.2 (q-1) (by omega)
    omega
  obtain ⟨v,hv,n⟩ := not_subset.mp missing
  simp only [mem_insert,not_or] at n
  obtain ⟨e,d⟩ := base _ _ hv
  have low : deg A v + q + 1 < k := by
    by_contra! l
    exact n.2.2 (payExit ori e n.1 n.2.1 q (by omega) (.inl l))
  have vz : A v z := by
    by_contra nz
    exact n.2.2 (payExit ori e n.1 n.2.1 q (by omega) (.inr ⟨by omega,nz⟩))
  have vy : A v y := by
    by_contra ny
    have p := payExit (k:=k) ori e n.2.1 n.1 q (by omega) (.inr ⟨by omega,ny⟩)
    rw [show ({x,z,y} : Finset V) = {x,y,z} by ext;simp;tauto] at p
    exact n.2.2 p
  exact ⟨v,e,vy,vz,by omega⟩

theorem jointTwo (h : Budget A k (a+b+c) {x,y,z} x 2)
    (i : Budget A k (a+b+c) {x,y,z} y 1)
    (j : Budget A k (a+b+c) {x,y,z} z 0)
    (hb : 0 < b) (hc : 0 < c) : Joint A k a b c x y z := by
  intro u v w q hq nz _ _ _
  specialize h q hq
  specialize i q hq
  specialize j q hq
  split_ifs <;> grind

theorem chainBlock (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (room : a+b+c+3 ≤ k) (no : ¬Fitted A k a b c) :
    ∃ i j l, A j l ∧ DoubleHit A k (a+b+c) i j l ∧
      k ≤ deg A i + 3 ∧ k ≤ deg A j + 3 ∧ k ≤ deg A l + 3 := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+b+c) room
  have inc := forcedOrder ori ord ha hc no
  obtain ⟨i,hi,j,hj,l,hl,r,hr,ij,jl,lr⟩ := pathFour bad
  have h := inc i hi j hj l hl ij jl
  have g := inc j hj l hl r hr jl lr
  have di := totalDegree (ord.2 _ hi)
  have dj := totalDegree (ord.2 _ hj)
  have dl := totalDegree (ord.2 _ hl)
  refine ⟨i,j,l,jl,tightTwo ori (ord.2 _ hi) (by rintro rfl;exact ori _ _ jl jl) ?_,di,dj,dl⟩
  intro budget
  have t' := swapLast ori ord hi hl (h.trans g) jl
  have u : Budget A k (a+b+c) {i,j,l} j 1 := by
    intro q hq
    have w := transfer ori (ord.2 _ hj) {l} {l} (Z:={i,j,l})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
    simpa using w
  exact no ⟨i,j,l,ij,jl,by omega,by omega,by omega,jointTwo budget u t' hb hc⟩

theorem forkBlock (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hb : 0 < b) (hc : 0 < c) (room : a+b+c+3 ≤ k) (no : ¬ForkFit A k a b c) :
    ∃ i j l, j ≠ l ∧ DoubleHit A k (a+b+c) i j l ∧
      k ≤ deg A i + 3 ∧ k ≤ deg A j + 3 ∧ k ≤ deg A l + 3 := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+b+c) room
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,lt,g⟩ := goodFork ori ord.1 bad
  have d (v) (hv : v ∈ B) : k ≤ deg A v + 1 + (a+b+c) := by
    have := totalDegree (ord.2 v hv)
    omega
  have n := ori _ _ xy
  have o := ori _ _ xz
  have ne : y ≠ z := by rintro rfl;omega
  have xn : x ≠ z := by rintro rfl;exact o xz
  refine ⟨x,y,z,ne,tightTwo ori (ord.2 _ hx) ne ?_,totalDegree (ord.2 _ hx),totalDegree (ord.2 _ hy),totalDegree (ord.2 _ hz)⟩
  intro budget
  apply no
  refine ⟨x,y,z,xy,xz,ne,d _ hx,d _ hy,d _ hz,?_⟩
  intro u v w q hq nz _ _ _
  let Z : Finset V := {x,y,z}
  have l := budget q hq
  have j := transfer ori (ord.2 _ hz) {x} ∅ (Z:=Z)
    (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind)
    (by simp only [mem_singleton];grind) q hq
  simp [Z] at j
  have i : q ≤ (avail A {x,y,z} y k q).card + 1 := by
    rcases g with p|p
    · have h := transfer ori (ord.2 _ hy) {z} {z} (Z:=Z)
        (by simp only [beforeSet,Z,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
      simpa [Z] using h
    have h := transfer ori (ord.2 _ hy) {x,z} ∅ (Z:=Z)
      (by simp only [Z,mem_insert,mem_singleton];grind)
      (by simp only [mem_insert,mem_singleton];grind) q hq
    simpa [Z,xn] using h
  split_ifs <;> grind
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
variable {x y z : V} {a b c : ℕ}

noncomputable def largeExits (A : V → V → Prop) (k : ℕ) (x : V) :=
  univ.filter fun v => A x v ∧ k ≤ deg A v + 3

theorem boundExits (ori : ∀ x y, A x y → ¬ A y x)
    {q : ℕ} (l : 2 ≤ q) :
    (largeExits A k x).card ≤ (avail A {x,y,z} x k q).card + 2 := by
  let F := avail A {x,y,z} x k q
  have sub : largeExits A k x ⊆ insert y (insert z F) := by
    intro v hv
    obtain ⟨_,e,d⟩ := mem_filter.mp hv
    by_cases eq : v=y
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases vz : v=z
    · exact mem_insert.mpr (.inl vz)
    exact mem_insert_of_mem (payExit ori e eq vz _ (by omega) (.inl (by omega)))
  have h := card_le_card sub
  have g := card_insert_le y (insert z F)
  have i := card_insert_le z F
  change _ ≤ F.card + 2
  omega

theorem hitBound (ori : ∀ x y, A x y → ¬ A y x)
    (hit : DoubleHit A k m x y z) : (largeExits A k x).card < m := by
  obtain ⟨_,_,q,h,l,g,_⟩ := hit
  have := boundExits (x:=x) (y:=y) (z:=z) (k:=k) (q:=q) ori (by omega)
  omega

def ShortcutGap (A : V → V → Prop) (k m : ℕ) :=
  ∃ x y z, A x y ∧ A y z ∧ A x z ∧ k ≤ deg A x + 3 ∧
    k ≤ deg A y + 3 ∧ k ≤ deg A z + 3 ∧
    3 ≤ (largeExits A k x).card ∧ (largeExits A k x).card ≤ m ∧
    ∃ u, A x u ∧ A u z ∧ k ≤ deg A u + m + 2 ∧
      (∀ v, A x v → A v z → k ≤ deg A v + m + 2 → deg A u ≤ deg A v) ∧
      Budget A k m {x,u,z} z 0 ∧ Budget A k m {x,u,z} x 2 ∧
      ∃ q, (largeExits A k x).card ≤ q ∧ q ≤ m ∧
        (avail A {x,u,z} x k q).card + 2 = q

theorem gapOne (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ha : 0 < a) (room : a+0+1+3 ≤ k)
    (no : ¬Relaxed A k a 0 1) : ShortcutGap A k (a+0+1) := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) (by omega : 0 < a+0+1) room
  have inc := forcedOrder ori ord ha (by decide) (noRelaxed no)
  obtain ⟨i,hi,j,hj,l,hl,r,hr,ij,jl,lr,v,hv,iv,vj,vl⟩ := longFork bad inc
  have lt := (inc i hi j hj l hl ij jl).trans (inc j hj l hl r hr jl lr)
  have il : A i l := by
    by_contra n
    exact no (swapRoute ori ord hi hj hl ij jl lt (by decide) (by omega) (fun e => (n e).elim))
  have dj := totalDegree (ord.2 _ hj)
  have dl := totalDegree (ord.2 _ hl)
  have di := totalDegree (ord.2 _ hi)
  have jl' : j ≠ l := by rintro rfl;exact ori _ _ jl jl
  have big : 3 ≤ (largeExits A k i).card := by
    have sub : ({v,j,l} : Finset V) ⊆ largeExits A k i :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,iv,totalDegree (ord.2 _ hv)⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,ij,dj⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,il,dl⟩)))
    simpa [vj,vl,jl'] using card_le_card sub
  let I := univ.filter fun u => A i u ∧ A u l ∧ k ≤ deg A u + (a+0+1) + 2
  obtain ⟨u,hu,lo⟩ := exists_min_image I (deg A)
    ⟨j,mem_filter.mpr ⟨mem_univ _,ij,jl,by omega⟩⟩
  obtain ⟨_,iu,ul,du⟩ := mem_filter.mp hu
  have mn (w) (e : A i w) (g : A w l) (h : k ≤ deg A w + (a+0+1) + 2) :=
    lo w (mem_filter.mpr ⟨mem_univ _,e,g,h⟩)
  have endL := swapLast ori ord hi hl lt ul
  have budget := swapBudget ori (ord.2 _ hi) mn
  rw [if_pos il] at budget
  have fail : ¬Budget A k (a+0+1) {i,u,l} i 1 := by
    intro h
    apply no
    refine ⟨i,u,l,iu,ul,by omega,by omega,by omega,?_⟩
    intro p s w q hq nz _ ps _
    have := endL q hq
    specialize h q hq
    split_ifs <;> grind
  unfold Budget at fail
  push Not at fail
  obtain ⟨q,g,h⟩ := fail
  have b := budget q g
  have upper := boundExits (x:=i) (y:=u) (z:=l) (k:=k) (q:=q) ori (by omega)
  exact ⟨i,j,l,ij,jl,il,di,dj,dl,big,by omega,u,iu,ul,du,mn,endL,budget,q,by omega,g,by omega⟩

variable {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

theorem residualChain (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a b c) (hm : 2 ≤ a+b+c)
    (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    2 ≤ a ∧ c = 1 ∧
      ((b = 0 ∧ ShortcutGap A k (a+0+1)) ∨
       (b = 1 ∧ ∃ i j l, A j l ∧ DoubleHit A k (a+b+c) i j l ∧
          k ≤ deg A i + 3 ∧ k ≤ deg A j + 3 ∧ k ≤ deg A l + 3)) := by
  have old : ¬Covered a b c := fun g => fail (expandThree ori hk chi tree root shape g)
  unfold Covered at old
  have hc := shape.live
  have room := (tripleSize tree root shape).2
  have c1 : c = 1 := by
    by_contra h
    have e : b = 0 := by omega
    subst b
    exact fail (expandTwoLast ori hk chi tree root shape (by omega))
  refine ⟨by omega,c1,?_⟩
  by_cases e : b = 0
  · subst b c
    exact .inl ⟨rfl,gapOne ori chi (by omega) room (fun h => fail (payRelaxed ori hk tree root shape h))⟩
  exact .inr ⟨by omega,chainBlock ori chi (by omega) (by omega) hc room
    (fun h => fail (payTriple ori hk tree root shape h))⟩

theorem residualFork (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ForkShape T r s t₀ C a b c) (hb : 0 < b)
    (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    1 ≤ a ∧ b = 1 ∧ c = 1 ∧ ∃ i j l, j ≠ l ∧ DoubleHit A k (a+b+c) i j l ∧
      k ≤ deg A i + 3 ∧ k ≤ deg A j + 3 ∧ k ≤ deg A l + 3 := by
  have old : ¬(a = 0 ∨ 3 ≤ b+c) := fun g => fail (expandFork ori hk chi tree root shape hb g)
  have hc := shape.live
  exact ⟨by omega,by omega,by omega,forkBlock ori chi hb hc (forkSize tree root shape).2
    (fun h => fail (payForkShape ori hk tree root shape h))⟩
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m t : ℕ}
variable {x y z : V} {a b c : ℕ}

noncomputable def layerExits (A : V → V → Prop) (k q : ℕ) (x : V) :=
  univ.filter fun v => A x v ∧ k ≤ deg A v + 1 + q
theorem layerBound (ori : ∀ x y, A x y → ¬ A y x)
    {q : ℕ} (l : 1 ≤ q) :
    (layerExits A k q x).card ≤ (avail A {x,y,z} x k q).card + 2 := by
  let F := avail A {x,y,z} x k q
  have sub : layerExits A k q x ⊆ insert y (insert z F) := by
    intro v hv
    obtain ⟨_,e,d⟩ := mem_filter.mp hv
    by_cases eq : v=y
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases vz : v=z
    · exact mem_insert.mpr (.inl vz)
    exact mem_insert_of_mem (payExit ori e eq vz _ (by omega) (.inl (by omega)))
  have h := card_le_card sub
  have g := card_insert_le y (insert z F)
  have i := card_insert_le z F
  change _ ≤ F.card + 2
  omega

def Narrow (A : V → V → Prop) (k m : ℕ) : Prop :=
  ∃ x v y, A x v ∧ A v y ∧ A x y ∧ k ≤ deg A x + 3 ∧ k ≤ deg A y + 3 ∧
    ∃ q, 3 ≤ q ∧ q ≤ m ∧
      ((3 ≤ (largeExits A k x).card ∧ (layerExits A k q x).card ≤ q ∧ k ≤ deg A v + 3) ∨
       (2 ≤ (largeExits A k x).card ∧ (layerExits A k q x).card < q ∧ deg A v + 2 + q = k))

theorem narrowHit (ori : ∀ x y, A x y → ¬ A y x) (ne : y ≠ z)
    (hit : DoubleHit A k m x y z) (dx : k ≤ deg A x + 3)
    (dy : k ≤ deg A y + 3) (dz : k ≤ deg A z + 3) : Narrow A k m := by
  obtain ⟨xy,xz,q,l,h,e,v,xv,vy,_,g⟩ := hit
  have w := layerBound (x:=x) (y:=y) (z:=z) (k:=k) (q:=q) ori (by omega)
  have sub : ({y,z} : Finset V) ⊆ largeExits A k x :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,xy,dy⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,xz,dz⟩))
  have p : 2 ≤ (largeExits A k x).card := by simpa [ne] using card_le_card sub
  exact ⟨x,v,y,xv,vy,xy,dx,dy,q,l,h,.inr ⟨p,by omega,by omega⟩⟩

variable {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

theorem narrowThree (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a b c ∨ (ForkShape T r s t₀ C a b c ∧ 0 < b))
    (hm : 2 ≤ a+b+c) (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) : Narrow A k (a+b+c) := by
  rcases shape with path|⟨fork,hb⟩
  · obtain ⟨_,hc,⟨hb,g⟩|⟨_,x,y,z,yz,hit,dx,dy,dz⟩⟩ := residualChain ori hk chi tree root path hm fail
    · subst b c
      obtain ⟨x,y,z,xy,yz,xz,dx,dy,dz,l,_,u,_,_,_,_,_,_,q,h,i,e⟩ := g
      have w := layerBound (x:=x) (y:=u) (z:=z) (k:=k) (q:=q) ori (by omega)
      exact ⟨x,y,z,xy,yz,xz,dx,dz,q,by omega,i,.inl ⟨l,by omega,dy⟩⟩
    exact narrowHit ori (by rintro rfl;exact ori _ _ yz yz) hit dx dy dz
  obtain ⟨_,_,_,x,y,z,ne,hit,dx,dy,dz⟩ := residualFork ori hk chi tree root fork hb fail
  exact narrowHit ori ne hit dx dy dz

theorem expandByLayers (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a b c ∨ (ForkShape T r s t₀ C a b c ∧ 0 < b))
    (hm : 2 ≤ a+b+c)
    (rich : ∀ x v y, A x v → A v y → A x y → k ≤ deg A x + 3 → k ≤ deg A y + 3 →
      ∀ q, 3 ≤ q → q ≤ a+b+c →
        (if k ≤ deg A v + 3 then q+1 else q) ≤ (layerExits A k q x).card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_contra fail
  obtain ⟨x,v,y,e,g,h,dx,dy,q,l,i,p⟩ := narrowThree ori hk chi tree root shape hm fail
  have := rich x v y e g h dx dy q l i
  split at this <;> omega

end OutwardFan

/- Burr P6 DJ • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See expandSixChain, expandRootTwin,
   expandTwinChain and expandTwinFork. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {B : Finset V} {f : V → ℕ} {x y z : V}

omit [Fintype V] in
theorem internalStrict {T : Digraph (Fin k)} (tree : IsOrientedTree T) :
    (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card < k := by
  let G := fromRel T.Adj
  have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees T.Adj tree.1 univ
  change (∑ x, (univ.filter (G.Adj x)).card) = 2*∑ x, (univ.filter (T.Adj x)).card at a
  have w (x : Fin k) : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  simp only [w] at a
  have gt : G.IsTree := tree.2
  have b := gt.card_edgeFinset
  rw [Fintype.card_fin] at b
  have d := G.sum_degrees_eq_twice_card_edges
  let I := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  have l : I.card ≤ ∑ x, (univ.filter (T.Adj x)).card := by
    calc
      _ = ∑ _x ∈ I, 1 := by simp
      _ ≤ ∑ x ∈ I, (univ.filter (T.Adj x)).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨y,e⟩ := (mem_filter.mp hx).2
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      _ ≤ _ := sum_le_sum_of_subset (subset_univ I)
  change I.card < k
  omega

theorem lastFree (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 4 m) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xz : f x < f z) (yz : f y < f z) :
    Budget A k m {x,y,z} z 0 := by
  intro q hq
  simpa using transfer ori (ord.2 z hz) ∅ ∅ (Z:={x,y,z})
    (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
    (by simp) q hq

theorem fourPay (ord : Ordered A B f k 4 (a+0+1)) (ha : 2 ≤ a)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : A x y) (yz : A y z)
    (g : (Budget A k (a+0+1) {x,y,z} x 1 ∧ Budget A k (a+0+1) {x,y,z} z 0) ∨
         (Budget A k (a+0+1) {x,y,z} x 0 ∧ Budget A k (a+0+1) {x,y,z} z 2)) :
    Fitted A k a 0 1 := by
  have d (i) (hi : i ∈ B) : k ≤ deg A i + 1 + (a+0+1) := by
    have := totalDegree (ord.2 i hi)
    omega
  refine ⟨x,y,z,xy,yz,d _ hx,d _ hy,d _ hz,?_⟩
  intro u v w q hq nz _ hv _
  rcases g with ⟨p,r⟩|⟨p,r⟩ <;> specialize p q hq <;> specialize r q hq <;>
    split_ifs <;> grind

set_option maxHeartbeats 1000000 in
theorem downJump (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 4 (a+0+1)) (ha : 2 ≤ a) (fail : ¬ Fitted A k a 0 1)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : A x y) (yz : A y z)
    (lo : f y < f x) : f x < f z ∧ A x z := by
  have step (i j l) (hi : i ∈ B) (hj : j ∈ B) (hl : l ∈ B)
      (e : A i j) (g : A j l) (ji : f j < f i) (il : f i < f l) : A i l := by
    by_contra n
    apply fail
    apply fourPay ord ha hi hj hl e g
    refine .inl ⟨?_,lastFree ori ord hi hj hl il (ji.trans il)⟩
    intro q hq
    simpa using transfer ori (ord.2 i hi) {l} ∅ (Z:={i,j,l})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
      (by simp [n]) q hq
  have lt : f x < f z := by
    by_contra! rev
    have zx : f z < f x := rev.lt_of_ne (fun h => ori _ _ xy (ord.1 hz hx h ▸ yz))
    apply fail
    apply fourPay ord ha hx hy hz xy yz
    right
    constructor
    · intro q hq
      simpa using transfer ori (ord.2 x hx) ∅ ∅ (Z:={x,y,z})
        (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
        (by simp) q hq
    intro q hq
    by_cases zy : f z < f y
    · have n : ¬A z x := fun e => ori _ _ xy (step y z x hy hz hx yz e zy lo)
      have g := transfer ori (ord.2 z hz) {x,y} ∅ (Z:={x,y,z})
        (by simp only [mem_insert,mem_singleton];grind)
        (by have := ori _ _ yz;simp only [mem_insert,mem_singleton];grind) q hq
      have c := card_insert_le x ({y} : Finset V)
      rw [card_singleton] at c
      rw [card_empty] at g
      omega
    have l : f y < f z := lt_of_le_of_ne (not_lt.mp zy) (fun h =>
      (show y ≠ z by rintro rfl;exact ori _ _ yz yz) (ord.1 hy hz h))
    simpa using transfer ori (ord.2 z hz) {x} {x} (Z:={x,y,z})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
      (by simp) q hq
  exact ⟨lt,step _ _ _ hx hy hz xy yz lo lt⟩

omit [Fintype V] in
theorem sourceOfJump (ori : ∀ i j, A i j → ¬ A j i) (inj : Set.InjOn f (B : Set V))
    (jump : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, A x y → A y z → f y < f x → f x < f z)
    (S : Finset V) (sub : S ⊆ B) (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬A y x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨v,hv,top⟩ := exists_max_image S f ne
    have sink : ∃ y ∈ S, ∀ z ∈ S, ¬ A y z := by
      by_cases hit : ∃ y ∈ S, A v y
      · obtain ⟨y,hy,e⟩ := hit
        have lt := (top y hy).lt_of_ne (fun h =>
          (show y ≠ v by rintro rfl;exact ori _ _ e e) (inj (sub hy) (sub hv) h))
        exact ⟨y,hy,fun z hz g => (top _ hz).not_gt
          (jump v (sub hv) y (sub hy) z (sub hz) e g lt)⟩
      push Not at hit
      exact ⟨v,hv,hit⟩
    obtain ⟨y,hy,n⟩ := sink
    by_cases small : (S.erase y).Nonempty
    · obtain ⟨x,hx,h⟩ := ih _ (erase_ssubset hy) ((erase_subset _ _).trans sub) small
      have mem := (mem_erase.mp hx).2
      refine ⟨x,mem,fun z hz => ?_⟩
      by_cases e : z=y
      · subst z;exact n _ mem
      exact h z (mem_erase.mpr ⟨e,hz⟩)
    refine ⟨y,hy,fun z hz g => small ⟨z,mem_erase.mpr ⟨?_,hz⟩⟩⟩
    rintro rfl
    exact ori _ _ g g

omit [Fintype V] in
theorem sourcePaint (A : V → V → Prop) (C : Finset V) (p : ℕ)
    (src : ∀ S ⊆ C, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬A y x)
    (low : ∀ x ∈ C, (C.filter (A x)).card < p) : Paint A C p := by
  suffices ∀ S ⊆ C, Paint A S p from this C Subset.rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx,h⟩ := src S sub ne
      obtain ⟨g,b,d⟩ := ih _ (erase_ssubset hx) ((erase_subset _ _).trans sub)
      have ex : ∃ i ∈ range p, i ∉ (C.filter (A x)).image g := by
        by_contra! bad
        have c := (card_le_card (show range p ⊆ (C.filter (A x)).image g from bad)).trans card_image_le
        rw [card_range] at c
        exact (low x (sub hx)).not_ge c
      obtain ⟨i,hi,u⟩ := ex
      refine ⟨fun y => if y=x then i else g y,?_,?_⟩
      · intro y hy
        dsimp only
        split
        · exact mem_range.mp hi
        next e => exact b _ (mem_erase.mpr ⟨e,hy⟩)
      intro y hy z hz yz
      have zx : z ≠ x := by rintro rfl;exact h y hy yz
      dsimp only
      rw [if_neg zx]
      split
      next eq =>
        subst y
        exact fun e => u (mem_image.mpr ⟨z,mem_filter.mpr ⟨sub hz,yz⟩,e.symm⟩)
      next e => exact d _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨zx,hz⟩) yz
    exact ⟨fun _ => 0,fun _ e => (ne ⟨_,e⟩).elim,fun _ e => (ne ⟨_,e⟩).elim⟩

omit [Fintype V] in
theorem splitPaint {C : Finset V} (l : Paint A C 3) (r : Paint A (B \ C) 2) :
    Paint A B 5 := by
  obtain ⟨g,a,b⟩ := l
  obtain ⟨h,c,d⟩ := r
  refine ⟨fun x => if x ∈ C then g x else h x + 3,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next e => have := a x e;omega
    next e => have := c x (mem_sdiff.mpr ⟨hx,e⟩);omega
  intro x hx y hy xy
  dsimp only
  split_ifs with e j j
  · exact b x e y j xy
  · have := a x e;omega
  · have := a y j;omega
  · have := d x (mem_sdiff.mpr ⟨hx,e⟩) y (mem_sdiff.mpr ⟨hy,j⟩) xy;omega

omit [Fintype V] in
theorem risingFan (ori : ∀ i j, A i j → ¬ A j i) (inj : Set.InjOn f (B : Set V))
    (bad : ¬Paint A B 5)
    (jump : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, A x y → A y z → f y < f x → f x < f z) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, ∃ v ∈ B, ∃ w ∈ B,
      A x y ∧ A y z ∧ f x < f z ∧ f y < f z ∧ A x v ∧ A x w ∧
      f v < f y ∧ f w < f y ∧ v ≠ w := by
  let C := B.filter fun i => ∃ j ∈ B, A i j ∧ f i < f j
  have sub : C ⊆ B := filter_subset _ _
  have other : Paint A (B \ C) 2 := by
    by_contra h
    obtain ⟨i,hi,j,hj,l,hl,e,g⟩ := directedPath (by decide : 2 ≤ 2) h
    have down (p q) (hp : p ∈ B \ C) (hq : q ∈ B \ C) (pq : A p q) : f q < f p := by
      obtain ⟨pB,n⟩ := mem_sdiff.mp hp
      have qB := (mem_sdiff.mp hq).1
      have ne : f p ≠ f q := fun eq =>
        (show p ≠ q by rintro rfl;exact ori _ _ pq pq) (inj pB qB eq)
      exact lt_of_not_ge fun a => n (mem_filter.mpr ⟨pB,q,qB,pq,a.lt_of_ne ne⟩)
    have a := down _ _ hi hj e
    have u := jump _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hl).1 e g a
    exact (a.trans u).not_ge (down _ _ hj hl g).le
  have high : ∃ i ∈ C, 3 ≤ (C.filter (A i)).card := by
    by_contra! h
    exact bad (splitPaint (sourcePaint A C 3
      (fun S hs => sourceOfJump ori inj jump S (hs.trans sub)) h) other)
  obtain ⟨i,hi,h⟩ := high
  let U := C.filter (A i)
  obtain ⟨j,hj,top⟩ := exists_max_image U f (card_pos.mp (by change 0 < (C.filter (A i)).card;omega))
  obtain ⟨cj,e⟩ := mem_filter.mp hj
  obtain ⟨bj,l,bl,g,jl⟩ := mem_filter.mp cj
  have il : f i < f l := by
    rcases le_or_gt (f i) (f j) with ij|ji
    · exact lt_of_le_of_lt ij jl
    exact jump i (sub hi) j bj l bl e g ji
  have big : 1 < (U.erase j).card := by
    have := card_erase_add_one hj
    change 3 ≤ U.card at h
    omega
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp big
  have aux (p) (hp : p ∈ U.erase j) : p ∈ B ∧ A i p ∧ f p < f j := by
    obtain ⟨n,r⟩ := mem_erase.mp hp
    obtain ⟨s,t⟩ := mem_filter.mp r
    exact ⟨sub s,t,(top p r).lt_of_ne (fun u => n (inj (sub s) bj u))⟩
  obtain ⟨bv,iv,vj⟩ := aux _ hv
  obtain ⟨bw,iw,wj⟩ := aux _ hw
  exact ⟨i,sub hi,j,bj,l,bl,v,bv,w,bw,e,g,il,jl,iv,iw,vj,wj,ne⟩

theorem twoSpare (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 4 3) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) (xz : f x < f z) (lt : f y < f z)
    {v w : V} (hv : v ∈ B) (hw : w ∈ B) (xv : A x v) (xw : A x w)
    (vy : v ≠ y) (vz : v ≠ z) (wy : w ≠ y) (wz : w ≠ z) (vw : v ≠ w)
    (safe : ¬ A v y ∨ ¬ A v z) : Fitted A k 2 0 1 := by
  apply fourPay ord (by decide : 2 ≤ 2) hx hy hz xy yz
  refine .inl ⟨?_,lastFree ori ord hx hy hz xz lt⟩
  have dv := totalDegree (ord.2 _ hv)
  have dw := totalDegree (ord.2 _ hw)
  intro q hq
  change q ≤ 3 at hq
  by_cases big : q = 3
  · subst q
    have p := payExit ori xv vy vz 3 (by decide) (.inl (by omega))
    have r := payExit ori xw wy wz 3 (by decide) (.inl (by omega))
    have := one_lt_card.mpr ⟨v,p,w,r,vw⟩
    omega
  by_cases two : q = 2
  · subst q
    have p : v ∈ avail A {x,y,z} x k 2 := by
      rcases safe with h|h
      · rw [show ({x,y,z} : Finset V) = {x,z,y} by ext;simp;tauto]
        exact payExit ori xv vz vy 2 (by decide) (.inr ⟨by omega,h⟩)
      exact payExit ori xv vy vz 2 (by decide) (.inr ⟨by omega,h⟩)
    have := card_pos.mpr ⟨v,p⟩
    omega
  omega

theorem sixChain (ori : ∀ i j, A i j → ¬ A j i)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (room : 7 ≤ k) : Fitted A k 2 0 1 := by
  obtain ⟨S,g,ord,bad⟩ := orderedPool ori chi (t:=4) (m:=3) (by decide) (by decide) room
  by_contra n
  have jump (i) (hi : i ∈ S) (j) (hj : j ∈ S) (l) (hl : l ∈ S)
      (e : A i j) (h : A j l) (d : g j < g i) :=
    (downJump ori ord (by decide : 2 ≤ 2) n hi hj hl e h d).1
  obtain ⟨i,hi,j,hj,l,hl,v,hv,w,hw,ij,jl,il,d,iv,iw,vj,wj,vw⟩ :=
    risingFan ori ord.1 bad jump
  have vj' : v ≠ j := by rintro rfl;omega
  have wj' : w ≠ j := by rintro rfl;omega
  have vl' : v ≠ l := by rintro rfl;omega
  have wl' : w ≠ l := by rintro rfl;omega
  apply n
  by_cases both : A v j ∧ A v l
  · exact twoSpare ori ord hi hv hl iv both.2 il (vj.trans d) hj hw ij iw
      vj'.symm (by rintro rfl;omega) vw.symm wl' wj'.symm (.inl (ori _ _ both.1))
  exact twoSpare ori ord hi hj hl ij jl il d hv hw iv iw vj' vl' wj' wl' vw
    (by tauto)

variable {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

theorem expandSixChain (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C 2 0 1) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have := (tripleSize tree root shape).1
  have := internalStrict tree
  exact payTriple ori hk tree root shape (sixChain ori chi (by omega))

def LiftRank (i : ℕ) := if i < 2 then i else i+1

def TwinTip (T : Digraph (Fin k)) (i : Fin k) := ∃ u v, T.Adj i u ∧ T.Adj i v ∧ u ≠ v

def RichPair (T : Digraph (Fin k)) (C : Finset (Fin k)) :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ l ∈ C, TwinTip T l ∧
    ((∀ p, T.Adj p i ↔ T.Adj p l) ∨ (∀ p, T.Adj p j ↔ T.Adj p l))

theorem earlyTwin (F : ↥C → Finset V) (cost : V → ℕ)
    (few : RichPair T C) (big : 2 ≤ C.card)
    (sib : ∀ i j : ↥C, (∀ p, T.Adj p i.val ↔ T.Adj p j.val) → F i = F j)
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + C.card) :
    ∃ f : ↥C → V, ∃ p : ↥C → ℕ, Function.Injective f ∧ Function.Injective p ∧
      (∃ l : ↥C, p l < 2 ∧ TwinTip T l.val) ∧
      ∀ i, f i ∈ F i ∧ cost (f i) ≤ p i ∧ p i < C.card := by
  obtain ⟨f,p,fi,pi,g⟩ := (jointHall F cost C.card).mp cuts
  let rank (i : ↥C) : Fin C.card := ⟨p i,(g i).2.2⟩
  have mono : Function.Injective rank := fun _ _ e => pi (congrArg Fin.val e)
  have sur := ((Fintype.bijective_iff_injective_and_card rank).mpr ⟨mono,by simp⟩).2
  obtain ⟨i,hi⟩ := sur ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := sur ⟨1,by omega⟩
  have a : p i = 0 := congrArg Fin.val hi
  have b : p j = 1 := congrArg Fin.val hj
  have n : i.val ≠ j.val := fun eq => by have := congrArg p (Subtype.ext eq : i=j);omega
  obtain ⟨v,hv,d,r⟩ := few i i.property j j.property n
  let l : ↥C := ⟨v,hv⟩
  obtain ⟨w,hw,e⟩ : ∃ w, p w < 2 ∧ F w = F l := by
    rcases r with h|h
    · exact ⟨i,by omega,sib i l h⟩
    exact ⟨j,by omega,sib j l h⟩
  let σ := Equiv.swap l w
  refine ⟨f ∘ σ,p ∘ σ,fi.comp σ.injective,pi.comp σ.injective,
    ⟨l,by simpa [σ] using hw,d⟩,?_⟩
  intro u
  have E : F (σ u) = F u := by
    by_cases ul : u = l
    · subst u;simpa [σ] using e
    by_cases uw : u = w
    · subst u;simpa [σ] using e.symm
    rw [show σ u = u from Equiv.swap_apply_of_ne_of_ne ul uw]
  exact ⟨E ▸ (g (σ u)).1,(g (σ u)).2⟩

omit [Fintype V] in
theorem bonusHall {I : Type} [Fintype I] (F : I → Finset V) (hm : 2 ≤ m)
    (floorAll : ∀ j, Fintype.card I ≤ (F j).card + (m+1))
    (w : Fin m → I) (unique : Function.Injective w)
    (top : ∀ i, Fintype.card I ≤ (F (w i)).card + LiftRank i.val)
    (extra : ∃ j, (∀ i, w i ≠ j) ∧ Fintype.card I ≤ (F j).card + 2) :
    ∀ L : Finset I, L.card ≤ (L.biUnion F).card := by
  obtain ⟨j,n,h⟩ := extra
  let v (i : Fin (m+1)) := if p : i.val < 2 then w ⟨i.val,by omega⟩
    else if q : i.val = 2 then j else w ⟨i.val-1,by omega⟩
  refine gradedHall F floorAll v ?_ ?_
  · intro i l e
    apply Fin.ext
    unfold v at e
    split_ifs at e <;> first
      | have := congrArg Fin.val (unique e);simp only at this;omega
      | exact (n _ e).elim
      | exact (n _ e.symm).elim
      | omega
  intro i
  unfold v
  split
  next p =>
    have g := top ⟨i.val,by omega⟩
    simpa [LiftRank,p] using g
  split
  next q => rwa [q]
  have g := top ⟨i.val-1,by omega⟩
  simp only [LiftRank] at g
  split at g <;> omega
set_option maxHeartbeats 1600000 in
theorem bonusCuts (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (few : RichPair T C) (big : 2 ≤ C.card) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (prior : ∀ i ∈ C, ∃ p, T.Adj p i)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + (C.card+1) ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + (C.card+1)))
    (F : ↥C → Finset V)
    (sib : ∀ i j : ↥C, (∀ p, T.Adj p i.val ↔ T.Adj p j.val) → F i = F j)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (pay : ∀ i z, z ∈ F i → k ≤ deg A z + 2 + LiftRank (cost z) ∨
      k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + LiftRank (cost z))
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨f,p,fi,pi,⟨early,small,twin⟩,good⟩ := earlyTwin F cost few big sib cuts
  let index (i : ↥C) : Fin C.card := ⟨p i,(good i).2.2⟩
  have mono : Function.Injective index := fun _ _ e => pi (congrArg Fin.val e)
  let idx : ↥C ≃ Fin C.card := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mono,by simp⟩)
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed _ _ (good i).1).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
  have ok : Core A T G := by
    constructor
    · intro i hi j hj eq
      by_cases a : i ∈ C <;> by_cases b : j ∈ C
      · rw [gf ⟨i,a⟩,gf ⟨j,b⟩] at eq
        exact congrArg Subtype.val (fi eq)
      · exact (sep ⟨i,a⟩ _ (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)).elim
      · exact (sep ⟨j,b⟩ _ (mem_sdiff.mpr ⟨hi,a⟩) (by simpa [G,a,b] using eq.symm)).elim
      exact inj (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)
    intro i j e hj
    have a : i ∉ C := fun hi => terminal i hi j e hj
    by_cases b : j ∈ C
    · simpa [G,a,b] using (allowed _ _ (good ⟨j,b⟩).1).2 i e
    simpa [G,a,b] using arcs _ _ e (mem_sdiff.mpr ⟨hj,b⟩)
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + LiftRank (idx i).val := by
    have le : cost (f i) ≤ (idx i).val := (good i).2.1
    rcases pay i _ (good i).1 with h|h
    · apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,prior _ i.property⟩)
      rw [gf];unfold LiftRank at *;split_ifs at * <;> omega
    apply freeLeaf ori tree root C sub (g := g) (fun a ha => by simp [G,ha]) i.property j e
    rw [gf];unfold LiftRank at *;split_ifs at * <;> omega
  have hall : ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G)).card := by
    refine bonusHall _ big ?_ (fun i => leaf (idx.symm i))
      (ileaf.comp idx.symm.injective) ?_ ?_
    · intro j
      have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
      obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
      by_cases ci : i ∈ C
      · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (by have := (idx ⟨i,ci⟩).isLt;unfold LiftRank;split <;> omega) _)
      rcases base i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) j e with d|⟨p,d⟩
      · apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
        simpa only [G,dif_neg ci] using d
      apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,p⟩)
      simpa only [G,dif_neg ci] using d
    · intro i
      simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))

    have useTip (i : Fin C.card) (hi : i.val < 2)
        (double : ∃ p q, T.Adj (idx.symm i).val p ∧ T.Adj (idx.symm i).val q ∧ p ≠ q) :
        ∃ j : Leaves T, (∀ l, leaf (idx.symm l) ≠ j) ∧
          Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + 2 := by
      obtain ⟨p,q,ep,eq,diff⟩ := double
      obtain ⟨s,es,ns⟩ : ∃ s, T.Adj (idx.symm i).val s ∧ (leaf (idx.symm i)).val ≠ s := by
        by_cases h : (leaf (idx.symm i)).val = p
        · exact ⟨q,eq,h.symm ▸ diff⟩
        exact ⟨p,ep,h⟩
      let j : Leaves T := ⟨s,mem_compl.mpr (terminal _ (idx.symm i).property s es)⟩
      refine ⟨j,?_,?_⟩
      · intro l h
        have a := edge (idx.symm l)
        rw [h] at a
        have b : idx.symm l = idx.symm i := Subtype.ext ((parents tree root).2 _ _ _ a es)
        rw [b] at h
        exact ns (congrArg Subtype.val h)
      have g := tips (idx.symm i) j es
      rw [Equiv.apply_symm_apply,LiftRank,if_pos hi] at g
      omega
    apply useTip (idx early) small
    rw [Equiv.symm_apply_apply]
    exact twin
  exact ⟨G,ok.1,ok.2,hall⟩

def cutAt (q : ℕ) := if q ≤ 2 then q else q+1
def compressFee (i : ℕ) := if i ≤ 2 then i else i-1
def BonusJoint (A : V → V → Prop) (k a b c : ℕ) (x y z : V) : Prop :=
  ∀ (u v w : Prop) (q : ℕ), q ≤ a+b+c →
    (u ∨ v ∨ w) →
    (u → 0 < a) → (v → 0 < b) → (w → 0 < c) →
    (u ∧ q ≤ (avail A {x,y,z} x k (cutAt q)).card + (if v then 0 else b) + (if w then 0 else c)) ∨
    (v ∧ q ≤ (avail A {x,y,z} y k (cutAt q)).card + (if u then 0 else a) + (if w then 0 else c)) ∨
    (w ∧ q ≤ (avail A {x,y,z} z k (cutAt q)).card + (if u then 0 else a) + (if v then 0 else b))

variable {b c : ℕ}
def Flex (A : V → V → Prop) (k a b c : ℕ) :=
  ∃ x y z, A x y ∧ A y z ∧
    k ≤ deg A x + 1 + (a+b+c+1) ∧ k ≤ deg A y + 2 + (a+b+c+1) ∧
    k ≤ deg A z + 1 + (a+b+c+1) ∧ BonusJoint A k a b c x y z



set_option maxHeartbeats 2000000 in
theorem bonusPath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : Triple T r s t₀ C a b c)
    (few : RichPair T C) (big : 2 ≤ a+b+c) (fitted : Flex A k a b c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨x,y,z,xy,yz,hx,hy,hz,good⟩ := fitted
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st : s ≠ t₀ := by have e := shape.st; rintro rfl;exact tree.1 _ _ e e
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := shape.core
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [shape.core] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have pos := shape.live
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have zn : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  have xz : x ≠ z := by rintro rfl;exact ori _ _ xy yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [shape.core];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v
  refine bonusCuts ori hk tree root C few (by omega) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ ?_ (fun w => compressFee (price A {x,y,z} k w)) ?_ ?_
  · intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e shape.rs)
    exact is' (uniq _ _ _ e shape.st)
  · intro i ci
    rcases all i ci with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  · rw [shape.core]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i j e h
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e shape.rs,gr,gs];exact xy
    rw [uniq _ _ _ e shape.st,gs,gt];exact yz
  · intro i h _ _
    rw [shape.core] at h
    rw [total]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · left; rwa [gr]
    · right; exact ⟨⟨_,shape.rs⟩,by rwa [gs]⟩
    left; rwa [gt]
  · intro i j e
    ext u
    simp only [F,mem_filter,e]
  · intro i v h
    rw [core]
    exact (mem_filter.mp h).2
  · intro i v _
    right
    rw [core,count]
    unfold price LiftRank compressFee
    split_ifs <;> omega
  intro S q hq
  rw [total] at hq ⊢
  by_cases nz : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
  let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
  let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
  have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
    split
    · exact card_le_card_of_injOn Subtype.val
        (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    next h =>
      have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
        (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      simp [num,eq]
  have size : S.card ≤ num r + num s + num t₀ := by
    let L (i : Fin k) := S.filter fun j => T.Adj i j.val
    have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
      intro j h
      simp only [L,mem_union,mem_filter]
      have := all j.val j.property
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have seen : P r ∨ P s ∨ P t₀ := by
    obtain ⟨j,hj⟩ := nz
    rcases all j.val j.property with e|e|e
    · exact .inl ⟨j,hj,e⟩
    · exact .inr (.inl ⟨j,hj,e⟩)
    exact .inr (.inr ⟨j,hj,e⟩)
  have positive (i) (h : P i) : 0 < (C.filter (T.Adj i)).card := by
    obtain ⟨j,_,e⟩ := h
    exact card_pos.mpr ⟨j.val,mem_filter.mpr ⟨j.property,e⟩⟩
  have inc (i) (h : P i) : (avail A {x,y,z} (g i) k (cutAt q)).card ≤
      ((S.biUnion F).filter fun z' => compressFee (price A {x,y,z} k z') < q).card := by
    obtain ⟨j,hj,e⟩ := h
    apply card_le_card
    intro v hv
    obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,by unfold cutAt at cost;unfold compressFee;split_ifs at * <;> omega⟩
  have l := bound r
  have d := bound s
  have w := bound t₀
  rw [shape.left] at l
  rw [shape.mid] at d
  rw [shape.last] at w
  rcases good (P r) (P s) (P t₀) q hq seen
    (by rw [← shape.left];exact positive r)
    (by rw [← shape.mid];exact positive s) (fun _ => pos) with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
  · have i := inc _ h
    rw [gr] at i
    split_ifs at * <;> omega
  · have i := inc _ h
    rw [gs] at i
    split_ifs at * <;> omega
  have i := inc _ h
  rw [gt] at i
  split_ifs at * <;> omega
def FlexFork (A : V → V → Prop) (k a b c : ℕ) :=
  ∃ x y z, A x y ∧ A x z ∧ y ≠ z ∧
    k ≤ deg A x + 1 + (a+b+c+1) ∧ k ≤ deg A y + 1 + (a+b+c+1) ∧
    k ≤ deg A z + 1 + (a+b+c+1) ∧ BonusJoint A k a b c x y z

set_option maxHeartbeats 2000000 in
theorem bonusFork (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : ForkShape T r s t₀ C a b c)
    (few : RichPair T C) (big : 2 ≤ a+b+c) (fitted : FlexFork A k a b c) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨x,y,z,xy,yz,zn,hx,hy,hz,good⟩ := fitted
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st := shape.sep
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := shape.core
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [shape.core] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have pos := shape.live
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy

  have xz : x ≠ z := by rintro rfl;exact ori _ _ yz yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [shape.core];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v
  refine bonusCuts ori hk tree root C few (by omega) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ ?_ (fun w => compressFee (price A {x,y,z} k w)) ?_ ?_
  · intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e shape.rs)
    exact ir (uniq _ _ _ e shape.st)
  · intro i ci
    rcases all i ci with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  · rw [shape.core]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i j e h
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e shape.rs,gr,gs];exact xy
    rw [uniq _ _ _ e shape.st,gr,gt];exact yz
  · intro i h _ _
    rw [shape.core] at h
    rw [total]
    simp only [mem_insert,mem_singleton] at h
    left; grind
  · intro i j e
    ext u
    simp only [F,mem_filter,e]
  · intro i v h
    rw [core]
    exact (mem_filter.mp h).2
  · intro i v _
    right
    rw [core,count]
    unfold price LiftRank compressFee
    split_ifs <;> omega
  intro S q hq
  rw [total] at hq ⊢
  by_cases nz : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
  let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
  let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
  have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
    split
    · exact card_le_card_of_injOn Subtype.val
        (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    next h =>
      have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
        (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      simp [num,eq]
  have size : S.card ≤ num r + num s + num t₀ := by
    let L (i : Fin k) := S.filter fun j => T.Adj i j.val
    have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
      intro j h
      simp only [L,mem_union,mem_filter]
      have := all j.val j.property
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have seen : P r ∨ P s ∨ P t₀ := by
    obtain ⟨j,hj⟩ := nz
    rcases all j.val j.property with e|e|e
    · exact .inl ⟨j,hj,e⟩
    · exact .inr (.inl ⟨j,hj,e⟩)
    exact .inr (.inr ⟨j,hj,e⟩)
  have positive (i) (h : P i) : 0 < (C.filter (T.Adj i)).card := by
    obtain ⟨j,_,e⟩ := h
    exact card_pos.mpr ⟨j.val,mem_filter.mpr ⟨j.property,e⟩⟩
  have inc (i) (h : P i) : (avail A {x,y,z} (g i) k (cutAt q)).card ≤
      ((S.biUnion F).filter fun z' => compressFee (price A {x,y,z} k z') < q).card := by
    obtain ⟨j,hj,e⟩ := h
    apply card_le_card
    intro v hv
    obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,by unfold cutAt at cost;unfold compressFee;split_ifs at * <;> omega⟩
  have l := bound r
  have d := bound s
  have w := bound t₀
  rw [shape.left] at l
  rw [shape.mid] at d
  rw [shape.last] at w
  rcases good (P r) (P s) (P t₀) q hq seen
    (by rw [← shape.left];exact positive r)
    (by rw [← shape.mid];exact positive s) (fun _ => pos) with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
  · have i := inc _ h
    rw [gr] at i
    split_ifs at * <;> omega
  · have i := inc _ h
    rw [gs] at i
    split_ifs at * <;> omega
  have i := inc _ h
  rw [gt] at i
  split_ifs at * <;> omega

theorem liftRows (h : Budget A k (a+1+1+1) {x,y,z} x 3)
    (g : (Budget A k (a+1+1+1) {x,y,z} y 1 ∧ Budget A k (a+1+1+1) {x,y,z} z 0) ∨
         (Budget A k (a+1+1+1) {x,y,z} y 0 ∧ Budget A k (a+1+1+1) {x,y,z} z 1)) :
    BonusJoint A k a 1 1 x y z := by
  intro u v w q hq nz _ _ _
  have bound : cutAt q ≤ a+1+1+1 := by unfold cutAt;split <;> omega
  have lower : q ≤ cutAt q := by unfold cutAt;split <;> omega
  have root : q ≤ (avail A {x,y,z} x k (cutAt q)).card + 2 := by
    specialize h _ bound
    by_cases l : q ≤ 2
    · omega
    rw [show cutAt q = q+1 from if_neg l] at h ⊢
    omega
  rcases g with ⟨p,r⟩|⟨p,r⟩ <;> specialize p _ bound <;> specialize r _ bound <;>
    split_ifs <;> grind

theorem expandTwinChain (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 1 1) (few : RichPair T C) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have := (tripleSize tree root shape).1
  have := internalStrict tree
  obtain ⟨S,g,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=a+1+1+1) (by decide) (by omega) (by omega)
  obtain ⟨i,hi,j,hj,l,hl,e,h,p⟩ := middlePath ori ord.1 bad
  obtain ⟨u,w⟩ := tripleRows ori ord hi hj hl e h p
  have di := totalDegree (ord.2 _ hi)
  have dj := totalDegree (ord.2 _ hj)
  have dl := totalDegree (ord.2 _ hl)
  exact bonusPath ori hk tree root shape few (by omega)
    ⟨i,j,l,e,h,by omega,by omega,by omega,liftRows u w.symm⟩

theorem expandTwinFork (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ForkShape T r s t₀ C a 1 1) (few : RichPair T C) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have := (forkSize tree root shape).1
  have := internalStrict tree
  obtain ⟨S,f,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=a+1+1+1) (by decide) (by omega) (by omega)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,lt,g⟩ := goodFork ori ord.1 bad
  have d (v) (hv : v ∈ S) : k ≤ deg A v + 1 + (a+1+1+1) := by
    have := totalDegree (ord.2 v hv)
    omega
  have n := ori _ _ xy
  have o := ori _ _ xz
  have ne : y ≠ z := by rintro rfl;omega
  have xn : x ≠ z := by rintro rfl;exact o xz
  apply bonusFork ori hk tree root shape few (by omega)
  refine ⟨x,y,z,xy,xz,ne,d _ hx,d _ hy,d _ hz,liftRows ?_ (.inl ⟨?_,?_⟩)⟩
  · intro q hq
    have g' := transfer ori (ord.2 _ hx) {y,z} {y,z} (Z:={x,y,z})
      (by simp only [mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
    simpa [ne] using g'
  · intro q hq
    rcases g with p|p
    · simpa using transfer ori (ord.2 _ hy) {z} {z} (Z:={x,y,z})
        (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
    simpa [xn] using transfer ori (ord.2 _ hy) {x,z} ∅ (Z:={x,y,z})
      (by simp only [mem_insert,mem_singleton];grind)
      (by simp only [mem_insert,mem_singleton];grind) q hq
  intro q hq
  simpa using transfer ori (ord.2 _ hz) {x} ∅ (Z:={x,y,z})
    (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
    (by simp only [mem_singleton];grind) q hq

theorem expandTwinLast (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 0 1) (ha : 0 < a) (few : RichPair T C) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have := (tripleSize tree root shape).1
  have := internalStrict tree
  obtain ⟨S,f,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=a+0+1+1) (by decide) (by omega) (by omega)
  by_contra fail
  have small : Ordered A S f k 3 (a+0+1) :=
    ⟨ord.1,fun i hi => ⟨(ord.2 i hi).1,fun j hj => (ord.2 i hi).2 j (by omega)⟩⟩
  have up := forcedOrder ori small ha (by decide : 0 < 1)
    (fun h => fail (payTriple ori hk tree root shape h))
  obtain ⟨i,hi,j,hj,l,hl,w,hw,ij,jl,lw,v,hv,iv,vj,vl⟩ := longFork bad up
  have il := (up i hi j hj l hl ij jl).trans (up j hj l hl w hw jl lw)
  have di := totalDegree (ord.2 _ hi)
  have dj := totalDegree (ord.2 _ hj)
  have dl := totalDegree (ord.2 _ hl)
  have dv := totalDegree (ord.2 _ hv)
  let I := univ.filter fun u => A i u ∧ A u l ∧ k ≤ deg A u + (a+0+1+1) + 2
  obtain ⟨u,hu,lo⟩ := exists_min_image I (deg A)
    ⟨j,mem_filter.mpr ⟨mem_univ _,ij,jl,by omega⟩⟩
  obtain ⟨_,iu,ul,du⟩ := mem_filter.mp hu
  have mn (p) (e : A i p) (g : A p l) (h : k ≤ deg A p + (a+0+1+1) + 2) :=
    lo p (mem_filter.mpr ⟨mem_univ _,e,g,h⟩)
  have last := swapLast ori ord hi hl il ul
  have first := swapBudget ori (ord.2 _ hi) (z:=l) (u:=u) mn
  apply fail
  apply bonusPath ori hk tree root shape few (by omega)
  refine ⟨i,u,l,iu,ul,by omega,by omega,by omega,?_⟩
  intro p s t q hq nz _ ns _
  have range : cutAt q ≤ a+0+1+1 := by unfold cutAt;split <;> omega
  have lower : q ≤ cutAt q := by unfold cutAt;split <;> omega
  specialize last _ range
  have b : q ≤ (avail A {i,u,l} i k (cutAt q)).card + 1 := by
    by_cases two : q = 2
    · subst q
      change 2 ≤ (avail A {i,u,l} i k 2).card + 1
      suffices 0 < (avail A {i,u,l} i k 2).card by omega
      by_cases e : j = u
      · subst u
        exact card_pos.mpr ⟨v,payExit ori iv vj vl 2 (by decide) (.inl (by omega))⟩
      have ne : j ≠ l := by rintro rfl;exact ori _ _ jl jl
      exact card_pos.mpr ⟨j,payExit ori ij e ne 2 (by decide) (.inl (by omega))⟩
    specialize first _ range
    by_cases low : q ≤ 2
    · omega
    rw [show cutAt q = q+1 from if_neg low] at first ⊢
    split at first <;> omega
  split_ifs <;> grind


set_option maxHeartbeats 1200000 in
theorem forkEveryPair (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 3 (a+1+1)) (ha : 0 < a) (fail : ¬ ForkFit A k a 1 1)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : A x y) (xz : A x z)
    (yz : f y < f z) :
    f x < f y ∧ DoubleHit A k (a+1+1) x y z ∧ (B.filter (A x)).card ≤ a+1 := by
  have d (p) (hp : p ∈ B) : k ≤ deg A p + 1 + (a+1+1) := by
    have := totalDegree (ord.2 p hp)
    omega
  have n := ori _ _ xy
  have o := ori _ _ xz
  have ne : y ≠ z := by rintro rfl;omega
  have xn : x ≠ z := by rintro rfl;exact o xz
  have last : Budget A k (a+1+1) {x,y,z} z 0 := by
    intro q hq
    simpa using transfer ori (ord.2 _ hz) {x} ∅ (Z:={x,y,z})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
      (by simp only [mem_singleton];grind) q hq
  have inc : f x < f y := by
    by_contra! le
    have lt := le.lt_of_ne (fun e => (show y ≠ x by rintro rfl;exact n xy) (ord.1 hy hx e))
    apply fail
    refine ⟨x,y,z,xy,xz,ne,d _ hx,d _ hy,d _ hz,?_⟩
    intro u v w q hq nz _ _ _
    have l := last q hq
    have g := transfer ori (ord.2 _ hx) {z} {z} (Z:={x,y,z})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
    have h := transfer ori (ord.2 _ hy) {x,z} {z} (Z:={x,y,z})
      (by simp only [mem_insert,mem_singleton];grind)
      (by simp only [mem_insert,mem_singleton];grind) q hq
    simp [xn] at h g
    split_ifs <;> grind
  have hit : DoubleHit A k (a+1+1) x y z := by
    apply tightTwo ori (ord.2 x hx) ne
    intro budget
    apply fail
    refine ⟨x,y,z,xy,xz,ne,d _ hx,d _ hy,d _ hz,
      jointTwo budget ?_ last (by decide) (by decide)⟩
    intro q hq
    simpa using transfer ori (ord.2 _ hy) {z} {z} (Z:={x,y,z})
      (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind) (fun _ h _ => h) q hq
  refine ⟨inc,hit,?_⟩
  have sub : B.filter (A x) ⊆ largeExits A k x := by
    intro v hv
    obtain ⟨p,h⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,h,totalDegree (ord.2 _ p)⟩
  exact Nat.le_of_lt_succ (lt_of_le_of_lt (card_le_card sub) (hitBound ori hit))

theorem forkSixTest (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 4 3) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (xz : A x z) (l : f x < f y) (p : f y < f z) (n : ¬A y z)
    {v : V} (hv : v ∈ B) (xv : A x v) (vy : v ≠ y) (vz : v ≠ z) :
    ForkFit A k 1 1 1 := by
  have d (i) (hi : i ∈ B) : k ≤ deg A i + 1 + (1+1+1) := by
    have := totalDegree (ord.2 i hi)
    omega
  refine ⟨x,y,z,xy,xz,by rintro rfl;omega,d _ hx,d _ hy,d _ hz,
    jointTwo ?_ ?_ (lastFree ori ord hx hy hz (l.trans p) p) (by decide) (by decide)⟩
  · intro q hq
    by_cases e : q = 3
    · subst q
      have c := totalDegree (ord.2 _ hv)
      have := card_pos.mpr ⟨v,payExit ori xv vy vz 3 (by decide) (.inl (by omega))⟩
      omega
    omega
  intro q hq
  simpa using transfer ori (ord.2 _ hy) {z} ∅ (Z:={x,y,z})
    (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind) (by simp [n]) q hq


theorem twinByParent (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cover : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      ∃ p, (T.Adj p i ∨ T.Adj p j) ∧ ∃ l ∈ C, T.Adj p l ∧ TwinTip T l) :
    RichPair T C := by
  intro i hi j hj ne
  obtain ⟨p,h,l,hl,pl,d⟩ := cover i hi j hj ne
  have same (v) (pv : T.Adj p v) (u) : T.Adj u v ↔ T.Adj u l :=
    ⟨fun e => by rw [(parents tree root).2 _ _ _ e pv];exact pl,
      fun e => by rw [(parents tree root).2 _ _ _ e pl];exact pv⟩
  exact ⟨l,hl,d,h.imp (same i) (same j)⟩

theorem expandRootTwin (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 0 1) (ha : 0 < a)
    (rich : ∃ l ∈ C, T.Adj r l ∧ TwinTip T l) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  apply expandTwinLast ori hk chi tree root shape ha
  apply twinByParent tree root
  intro i hi j hj ne
  refine ⟨r,?_,rich⟩
  by_contra! n
  have last (p) (hp : p ∈ C) (e : ¬T.Adj r p) : p ∈ C.filter (T.Adj t₀) := by
    rcases shape.cover _ hp with a|b|c
    · exact (e a).elim
    · have pos := card_pos.mpr (show (C.filter (T.Adj s)).Nonempty from ⟨p,mem_filter.mpr ⟨hp,b⟩⟩)
      rw [shape.mid] at pos
      omega
    exact mem_filter.mpr ⟨hp,c⟩
  exact ne (card_le_one.mp shape.last.le i (last i hi n.1) j (last j hj n.2))

omit [Fintype V] in
theorem parentHall {I J : Type} [Fintype I] [Fintype J]
    (parent : I → J) (listAt : J → Finset V) :
    (∀ L : Finset I, L.card ≤ (L.biUnion fun i => listAt (parent i)).card) ↔
    ∀ P : Finset J, (univ.filter fun i => parent i ∈ P).card ≤ (P.biUnion listAt).card := by
  constructor
  · intro h P
    apply (h _).trans
    apply card_le_card
    intro v hv
    obtain ⟨i,hi,w⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨parent i,(mem_filter.mp hi).2,w⟩
  intro h L
  apply le_trans _ ((h (L.image parent)).trans _)
  · exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
  apply card_le_card
  intro v hv
  obtain ⟨j,hj,w⟩ := mem_biUnion.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_biUnion.mpr ⟨i,hi,w⟩

theorem expandUp {W : Type} [Fintype W] {D : W → W → Prop}
    (e : W → V) (he : Function.Injective e) (pres : ∀ i j, D i j → A (e i) (e j))
    (small : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands D T) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨g,inj,arc,hall⟩ := small
  refine ⟨e ∘ g,fun _ hi _ hj eq => inj hi hj (he eq),
    fun i j a b => pres _ _ (arc i j a b),?_⟩
  intro L
  apply (hall L).trans
  apply card_le_card_of_injOn e _ he.injOn
  intro v hv
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
  obtain ⟨_,n,p⟩ := mem_filter.mp h
  refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,?_,fun i hi => pres _ _ (p i hi)⟩⟩
  rintro hit
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  exact n (mem_image.mpr ⟨i,hi,he eq⟩)

theorem criticalPool (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ S : Finset V, ¬ Paint A S (2*k-3) ∧ Paint A S (2*k-2) ∧
      (∀ x ∈ S, Paint A (S.erase x) (2*k-3)) ∧
      ∀ x ∈ S, 2*k-3 ≤ (S.filter ((fromRel A).Adj x)).card := by
  let p := 2*k-3
  have bad : ¬ Paint A univ p := by
    rintro ⟨g,b,d⟩
    have col : (fromRel A).Colorable p := by
      refine ⟨Coloring.mk (fun v => (⟨g v,b v (mem_univ _)⟩ : Fin p)) ?_⟩
      intro i j e eq
      have h : g i = g j := congrArg Fin.val eq
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact d i (mem_univ _) j (mem_univ _) a h
      exact d j (mem_univ _) i (mem_univ _) a h.symm
    have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2*k-2 ≤ p := by exact_mod_cast h
    unfold p at this
    omega
  let L := univ.filter fun S : Finset V => ¬ Paint A S p
  obtain ⟨S,h,lo⟩ := exists_min_image L Finset.card ⟨univ,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have n := (mem_filter.mp h).2
  have remove (i) (hi : i ∈ S) : Paint A (S.erase i) p := by
    by_contra no
    exact (card_erase_lt_of_mem hi).not_ge (lo _ (mem_filter.mpr ⟨mem_univ _,no⟩))
  have extend (x) (g : V → ℕ) (u : ℕ)
      (d : ∀ i ∈ S.erase x, ∀ j ∈ S.erase x, A i j → g i ≠ g j)
      (safe : u ∉ (S.filter ((fromRel A).Adj x)).image g)
      (t : ℕ) (ut : u < t) (b : ∀ i ∈ S.erase x, g i < t) : Paint A S t := by
    refine ⟨fun i => if i=x then u else g i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact ut
      next ne => exact b _ (mem_erase.mpr ⟨ne,hi⟩)
    intro i hi j hj ij
    have ne : i ≠ j := by rintro rfl;exact ori _ _ ij ij
    dsimp only
    split_ifs with e a a
    · exact (ne (e.trans a.symm)).elim
    · subst i
      exact fun q => safe (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ne,.inl ij⟩,q.symm⟩)
    · subst j
      exact fun q => safe (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ne.symm,.inr ij⟩,q⟩)
    exact d i (mem_erase.mpr ⟨e,hi⟩) j (mem_erase.mpr ⟨a,hj⟩) ij
  refine ⟨S,n,?_,remove,?_⟩
  · have ne : S.Nonempty := by
      by_contra h'
      exact n ⟨fun _ => 0,fun _ hi => (h' ⟨_,hi⟩).elim,fun _ hi => (h' ⟨_,hi⟩).elim⟩
    obtain ⟨x,hx⟩ := ne
    obtain ⟨g,b,d⟩ := remove x hx
    apply extend x g p d _ _ (by unfold p;omega) (fun i hi => (b i hi).trans (by unfold p;omega))
    intro e
    obtain ⟨i,hi,eq⟩ := mem_image.mp e
    obtain ⟨hS,hA⟩ := mem_filter.mp hi
    have lt := b i (mem_erase.mpr ⟨hA.ne.symm,hS⟩)
    exact lt.ne eq
  intro x hx
  obtain ⟨g,b,d⟩ := remove x hx
  suffices range p ⊆ (S.filter ((fromRel A).Adj x)).image g by
    simpa only [card_range] using (card_le_card this).trans card_image_le
  exact fun u hu => Classical.byContradiction fun e => n (extend x g u d e p (mem_range.mp hu) b)

end OutwardFan
/- Burr P6 DG. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Saturation outside a small set of high vertices, for the reduction by @zxcipo753. -/
/- Reuse the rank and path lemmas of H1, PR #304874, bef817c. -/
namespace OutwardChain
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}

/- A positive rank r has a predecessor at rank r-1 unless r=1.
   Its certificate at q < r ignores targets at ranks 1 through q. -/
noncomputable def supply (A : V → V → Prop) (f : V → ℕ) (q : ℕ) (x : V) :=
  univ.filter fun y => A x y ∧ (f y = 0 ∨ q < f y)

def Feasible (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  ∀ x, 0 < f x →
    (1 < f x → ∃ y, A y x ∧ f y + 1 = f x) ∧
    ∃ q < f x, k ≤ (supply A f q x).card + q + 1

def Peak (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  Feasible A k f ∧ ∀ g : V → ℕ, (∀ x, g x ≤ k) → Feasible A k g →
    (∑ x, g x) ≤ ∑ x, f x

lemma choosePeak (A : V → V → Prop) (k : ℕ) :
    ∃ f, Peak A k f := by
  let S := univ.filter fun g : V → Fin (k+1) => Feasible A k (fun x => (g x).val)
  have start : (fun _ => (0 : Fin (k+1))) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [Feasible]
  obtain ⟨g,hg,top⟩ := S.exists_max_image (fun u => ∑ x, (u x).val) ⟨_,start⟩
  refine ⟨fun x => (g x).val,(mem_filter.mp hg).2,?_⟩
  intro f bound ok
  exact top (fun x => ⟨f x,Nat.lt_succ_of_le (bound x)⟩)
    (mem_filter.mpr ⟨mem_univ _,ok⟩)

variable {f : V → ℕ}

/- Raise a vertex and all its tight successors. No positive certificate
   is lost, since no new vertex leaves rank zero. -/
lemma separateRanks (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Peak A k f) (low : ∀ x, f x < k) {a b : V}
    (e : A a b) (pos : 0 < f a) : f a ≠ f b := by
  intro same
  let R := fun x y => A x y ∧ f x + 1 = f y
  let P y := Relation.ReflTransGen R b y
  have reach (y) (hy : P y) : b=y ∨ f b < f y := by
    induction hy with
    | refl => exact .inl rfl
    | @tail y z _ edge ih =>
      have eq : f y + 1 = f z := edge.2
      right
      rcases ih with rfl|lt <;> omega
  have pa : ¬P a := by
    intro h
    rcases reach a h with rfl|lt
    · exact ori _ _ e e
    omega
  let g y := if P y then f y + 1 else f y
  have rise (y) : f y ≤ g y := by unfold g; split <;> omega
  have zero (y) (hy : 0 < g y) : 0 < f y := by
    by_cases py : P y
    · rcases reach y py with rfl|lt <;> omega
    rwa [show g y=f y from if_neg py] at hy
  have up : Feasible A k g := by
    intro y hy
    obtain ⟨prior,q,qt,paid⟩ := peak.1 y (zero y hy)
    constructor
    · intro big
      by_cases py : P y
      · rcases Relation.ReflTransGen.cases_tail py with eq|⟨x,px,arc⟩
        · subst y
          exact ⟨a,e,by simp only [g,if_neg pa,if_pos py,same]⟩
        exact ⟨x,arc.1,by simp only [g,if_pos (show P x from px),if_pos py,arc.2]⟩
      have gy : g y=f y := if_neg py
      obtain ⟨x,xy,eq⟩ := prior (by omega)
      have px : ¬P x := fun h => py (Relation.ReflTransGen.tail h ⟨xy,eq⟩)
      exact ⟨x,xy,by rw [gy,show g x=f x from if_neg px,eq]⟩
    refine ⟨q,qt.trans_le (rise y),?_⟩
    have sub : supply A f q y ⊆ supply A g q y := by
      intro z hz
      obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨zv,edge,?_⟩
      rcases rest with hz|hz
      · exact .inl (Nat.eq_zero_of_not_pos fun h => (zero z h).ne' hz)
      exact .inr (hz.trans_le (rise z))
    have := card_le_card sub
    omega
  have greater : (∑ y, f y) < ∑ y, g y := by
    apply sum_lt_sum (fun y _ => rise y)
    exact ⟨b,mem_univ _,by simp [g,show P b from Relation.ReflTransGen.refl]⟩
  exact greater.not_ge (peak.2 g (by intro y;have := low y;unfold g;split <;> omega) up)

lemma zeroCut (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Peak A k f) (low : ∀ x, f x < k) (x : V) (zero : f x=0) :
    ∃ q, (∀ y, A y x → f y ≤ q) ∧ (supply A f q x).card + q + 1 < k := by
  let S := insert x (univ.filter fun y => A y x)
  obtain ⟨a,ha,top⟩ := S.exists_max_image f ⟨x,mem_insert_self _ _⟩
  have upper (y) (h : A y x) : f y ≤ f a :=
    top y (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨f a,upper,?_⟩
  by_contra! enough
  let g y := if y=x then f a+1 else f y
  have gx : g x=f a+1 := if_pos rfl
  have stay (y) (h : y≠x) : g y=f y := if_neg h
  have rise (y) : f y ≤ g y := by
    by_cases h : y=x
    · subst y;omega
    rw [stay y h]
  have up : Feasible A k g := by
    intro y hy
    by_cases eq : y=x
    · subst y
      constructor
      · intro big
        have ne : a≠x := by intro h;rw [h] at gx;omega
        exact ⟨a,(mem_filter.mp ((mem_insert.mp ha).resolve_left ne)).2,by rw [stay a ne,gx]⟩
      refine ⟨f a,by omega,?_⟩
      have sub : supply A f (f a) x ⊆ supply A g (f a) x := by
        intro z hz
        obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
        have ne : z≠x := by rintro rfl;exact ori _ _ edge edge
        exact mem_filter.mpr ⟨zv,edge,by rw [stay z ne];exact rest⟩
      have := card_le_card sub
      omega
    rw [stay y eq] at hy ⊢
    obtain ⟨pre,q,qt,paid⟩ := peak.1 y hy
    constructor
    · intro high
      obtain ⟨z,e,pz⟩ := pre high
      have ne : z≠x := by rintro rfl;omega
      exact ⟨z,e,by rw [stay z ne,pz]⟩
    refine ⟨q,qt,?_⟩
    have sub : supply A f q y ⊆ supply A g q y := by
      intro z hz
      obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨zv,edge,?_⟩
      by_cases ne : z=x
      · subst z;have := upper y edge;omega
      rw [stay z ne];exact rest
    have := card_le_card sub
    omega
  have greater : (∑ y, f y) < ∑ y, g y :=
    sum_lt_sum (fun y _ => rise y) ⟨x,mem_univ _,by omega⟩
  exact greater.not_ge (peak.2 g (by
    intro y;have := low y;have := low a;unfold g;split <;> omega) up)

/- Zero vertices use lists avoiding the colors of their ranked neighbors.
   The first q colors cost q in total. Any additional forbidden color
   comes from an outgoing edge already included in the supply. -/
set_option maxHeartbeats 1000000 in
lemma reachesTop (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (peak : Peak A k f) : ∃ x, k ≤ f x := by
  by_contra! low
  let p := 2*k-3
  let G := fromRel A
  let B := univ.filter fun x => f x=0
  let label (x : V) : Fin p := ⟨f x-1,by have := low x;unfold p;omega⟩
  let forbid (x : V) := (univ.filter fun y => 0 < f y ∧ G.Adj x y).image label
  let L (x : V) := univ \ forbid x
  have count (U : Finset V) (sub : U ⊆ B) (x) (hx : x∈U) :
      2*(U.filter (A x)).card < (L x).card := by
    obtain ⟨q,top,small⟩ := zeroCut ori peak low x (mem_filter.mp (sub hx)).2
    let H := univ.filter fun y => A x y ∧ q < f y
    let D := univ.filter fun i : Fin p => i.val < q
    have d : D.card ≤ q := by
      have h := card_le_card_of_injOn (s:=D) (t:=range q) Fin.val
        (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
      rwa [card_range] at h
    have near : forbid x ⊆ D ∪ H.image label := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨_,pos,adj⟩ := mem_filter.mp hy
      by_cases le : f y ≤ q
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by change f y-1 < q;omega⟩)
      have edge := ((fromRel_adj _ _ _).mp adj).2.resolve_right fun e => le (top y e)
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,edge,by omega⟩))
    have price := (card_le_card near).trans
      ((card_union_le _ _).trans (Nat.add_le_add d card_image_le))
    have zero (z) (hz : z∈U.filter (A x)) : f z=0 :=
      (mem_filter.mp (sub (mem_filter.mp hz).1)).2
    have dis : Disjoint (U.filter (A x)) H := by
      refine disjoint_left.mpr ?_
      intro z hz zh
      have := zero z hz
      have := (mem_filter.mp zh).2.2
      omega
    have inside : U.filter (A x) ∪ H ⊆ supply A f q x := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,.inl (zero z h)⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,.inr (mem_filter.mp h).2.2⟩
    have size := card_le_card inside
    rw [card_union_of_disjoint dis] at size
    have total : (L x).card+(forbid x).card=p := by
      simpa only [L,card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (forbid x))
    unfold p at total
    omega
  have sparse (U : Finset V) (sub : U ⊆ B) (ne : U.Nonempty) :
      ∃ x∈U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori U).symm
  obtain ⟨paint,mem,diff⟩ :=
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor G
      (show 0 < p by unfold p;omega) L B sparse
  let color x := if x∈B then paint x else label x
  have positive (x) (hx : x∉B) : 0 < f x :=
    Nat.pos_of_ne_zero fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have cross (x y) (hx : x∈B) (hy : y∉B) (adj : G.Adj x y) : paint x ≠ label y := by
    intro eq
    exact (mem_sdiff.mp (mem x hx)).2 (mem_image.mpr
      ⟨y,mem_filter.mpr ⟨mem_univ _,positive y hy,adj⟩,eq.symm⟩)
  have proper {x y} (adj : G.Adj x y) : color x ≠ color y := by
    unfold color
    split_ifs with hx hy hy
    · exact diff _ hx _ hy adj
    · exact cross _ _ hx hy adj
    · exact (cross _ _ hy hx adj.symm).symm
    intro eq
    have same : f x-1=f y-1 := congrArg Fin.val eq
    have xp := positive x hx
    have yp := positive y hy
    rcases ((fromRel_adj _ _ _).mp adj).2 with e|e
    · exact separateRanks ori peak low e xp (by omega)
    exact separateRanks ori peak low e yp (by omega)
  have col : G.Colorable p := ⟨Coloring.mk color proper⟩
  have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ p := by exact_mod_cast le
  unfold p at this
  omega

lemma traceRanks (ok : Feasible A k f) (n : ℕ) (x) (eq : f x=n+1) :
    ∃ p : ℕ → V, p n=x ∧ (∀ i, i ≤ n → f (p i)=i+1) ∧
      ∀ i, i < n → A (p i) (p (i+1)) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => x,rfl,fun i hi => by simp [show i=0 by omega,eq],fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨y,e,prev⟩ := (ok x (by omega)).1 (by omega)
    obtain ⟨p,last,rank,step⟩ := ih y (by omega)
    refine ⟨fun i => if i=n+1 then x else p i,if_pos rfl,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · subst i;exact eq
      exact rank _ (by omega)
    intro i hi
    by_cases z : i=n
    · subst i;simp [last,e]
    simp only [if_neg (show i ≠ n+1 by omega),if_neg (show i+1 ≠ n+1 by omega)]
    exact step _ (by omega)

lemma freePath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (ck : c ≤ k) :
    ∃ p : ℕ → V, Set.InjOn p (range c : Set ℕ) ∧
      (∀ i, i+1 < c → A (p i) (p (i+1))) ∧
      ∀ i, i < c → k ≤ (univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z).card + c := by
  obtain ⟨f,peak⟩ := choosePeak A k
  obtain ⟨x,large⟩ := reachesTop ori hk chi peak
  obtain ⟨p,_,rank,step⟩ := traceRanks peak.1 (f x-1) x (by omega)
  have lab (i) (hi : i < c) : f (p i) = i+1 := rank _ (by omega)
  refine ⟨p,?_,fun i hi => step _ (by omega),?_⟩
  · intro i hi j hj eq
    have same := congrArg f eq
    rw [lab i (mem_range.mp hi), lab j (mem_range.mp hj)] at same
    omega
  intro i hi
  have ri := lab i hi
  obtain ⟨q,qt,fee⟩ := (peak.1 (p i) (by omega)).2
  let W := univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z
  let I := (range c \ range q).erase i
  have size : I.card + q + 1 = c := by
    have ci : i ∈ range c \ range q := mem_sdiff.mpr ⟨mem_range.mpr hi,by simp;omega⟩
    have := card_sdiff_add_card_eq_card (range_mono (show q ≤ c by omega))
    rw [card_range,card_range] at this
    have := card_erase_add_one ci
    unfold I
    omega
  have sub : supply A f q (p i) ⊆ W ∪ I.image p := by
    intro z hz
    obtain ⟨zv,edge,ok⟩ := mem_filter.mp hz
    by_cases used : z ∈ (range c).image p
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp used
      have := lab j (mem_range.mp hj)
      have ne : j ≠ i := by rintro rfl;exact ori _ _ edge edge
      exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr
        ⟨ne,mem_sdiff.mpr ⟨hj,fun h => by have := mem_range.mp h;omega⟩⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨zv,used,edge⟩)
  have upper := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change k ≤ W.card + c
  omega

/- A walk from the root cannot repeat a vertex. -/
lemma simpleTrace {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (b : ℕ → Fin k) (br : b 0=r) {m : ℕ}
    (step : ∀ i, i+1 < m → T.Adj (b i) (b (i+1))) :
    Set.InjOn b (range m : Set ℕ) := by
  obtain ⟨nr,unique⟩ := parents tree root
  intro i hi j hj eq
  have small := mem_range.mp hi
  have small' := mem_range.mp hj
  clear hi hj
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have e := step j small'
      rw [← eq,br] at e
      exact (nr _ e).elim
  | succ i ih =>
    cases j with
    | zero =>
      have e := step i small
      rw [eq,br] at e
      exact (nr _ e).elim
    | succ j =>
      have e := step i small
      rw [eq] at e
      exact congrArg Nat.succ (ih (unique _ _ _ e (step j small')) (by omega) (by omega))

end OutwardChain

namespace OutwardFan
open OutwardChain OutwardCuts
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k s : ℕ}

set_option maxHeartbeats 1000000 in
/-- Tightness of the degree sum forces a common out-neighbourhood. -/
theorem saturated (ori : ∀ x y, A x y → ¬ A y x) (hs : 1 ≤ s) (hk : s+2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (B : Finset V) (few : B.card ≤ 2*s-1)
    (high : ∀ v, k ≤ deg A v + s → v ∈ B) :
    ∃ U : Finset V, U.Nonempty ∧ Disjoint B U ∧
      (∀ x ∈ U, (U.filter (A x)).card = k-s-1) ∧
      ∀ b ∈ B, ∀ x ∈ U, A b x := by
  let G := fromRel A
  let p := 2*k-3
  have hp : 0 < p := by unfold p; omega
  have core : ∃ W : Finset V, W.Nonempty ∧ ∀ x ∈ W, p ≤ (W.filter (G.Adj x)).card := by
    by_contra! fail
    have sparse (W : Finset V) (_ : W ⊆ univ) (ne : W.Nonempty) :
        ∃ x ∈ W, (W.filter (G.Adj x)).card < (univ : Finset (Fin p)).card := by
      simpa using fail W ne
    obtain ⟨c,_,proper⟩ := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor G hp (fun _ => univ) univ sparse
    have col : G.Colorable p := ⟨Coloring.mk c fun {x y} => proper x (mem_univ x) y (mem_univ y)⟩
    have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2*k-2 ≤ p := by exact_mod_cast h
    unfold p at this
    omega
  obtain ⟨W,ne,lb⟩ := core
  let U := W \ B
  have sep (x) (hx : x ∈ U) := (mem_sdiff.mp hx).2
  have nz : U.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    have hw := (lb x hx).trans (card_filter_le _ _)
    unfold p at hw
    obtain ⟨z,zw,zb⟩ := exists_mem_notMem_of_card_lt_card (show B.card < W.card by omega)
    exact ⟨z,mem_sdiff.mpr ⟨zw,zb⟩⟩
  have out (x) (hx : x ∈ U) : (U.filter (A x)).card ≤ deg A x ∧ deg A x ≤ k-s-1 := by
    have h := mt (high x) (sep x hx)
    exact ⟨card_le_card (filter_subset_filter _ (subset_univ U)),by omega⟩
  have cover (x) : W.filter (G.Adj x) ⊆ U.filter (G.Adj x) ∪ B := by
    intro y hy
    obtain ⟨w,e⟩ := mem_filter.mp hy
    by_cases b : y ∈ B
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨w,b⟩,e⟩)
  have lo (x) (hx : x ∈ U) := (lb x (mem_sdiff.mp hx).1).trans
    ((card_le_card (cover x)).trans (card_union_le _ _))
  have le (x) (hx : x ∈ U) : 2 * (U.filter (A x)).card ≤ (U.filter (G.Adj x)).card := by
    have l := lo x hx
    unfold p at l
    have := out x hx
    omega
  have eq := (sum_eq_sum_iff_of_le le).mp (by
    rw [← Finset.mul_sum]
    exact (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori U).symm)
  have size (x) (hx : x ∈ U) : (U.filter (A x)).card = k-s-1 := by
    have l := lo x hx
    unfold p at l
    have := out x hx
    have := eq x hx
    omega
  refine ⟨U,nz,disjoint_left.mpr (fun x b hx => sep x hx b),size,?_⟩
  intro b hb x hx
  have e := eq x hx
  rw [size x hx] at e
  have l := lb x (mem_sdiff.mp hx).1
  unfold p at l
  have up := card_union_le (U.filter (G.Adj x)) B
  have full := eq_of_subset_of_card_le (cover x) (by omega)
  have adj := (mem_filter.mp (show b ∈ W.filter (G.Adj x) by
    rw [full]; exact mem_union_right _ hb)).2
  rcases (fromRel_adj _ _ _).mp adj |>.2 with h | h
  · have same : U.filter (A x) = univ.filter (A x) :=
      eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ U))
        (by change deg A x ≤ _; rw [size x hx]; exact (out x hx).2)
    have inside : b ∈ U.filter (A x) := by rw [same]; exact mem_filter.mpr ⟨mem_univ _,h⟩
    exact (sep b (mem_filter.mp inside).1 hb).elim
  exact h

variable {T : Digraph (Fin k)} {r : Fin k}

set_option maxHeartbeats 1200000 in
/-- Embed a parent-closed initial subtree, then fill a disjoint common pool. -/
theorem seedPool (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (S : Finset (Fin k)) (rs : r ∈ S) (g : Fin k → V)
    (seed : Set.InjOn g (S : Set (Fin k)))
    (prior : ∀ i j, T.Adj i j → j ∈ S → i ∈ S ∧ A (g i) (g j))
    (U : Finset V) (sep : ∀ i ∈ S, g i ∉ U)
    (access : ∀ i ∈ S, ∀ u ∈ U, A (g i) u)
    (size : k ≤ U.card + S.card)
    (rich : ∀ u ∈ U, k ≤ (U.filter (A u)).card + S.card + 1) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let Good (C : Finset (Fin k)) := S ⊆ C ∧ ∃ f : Fin k → V,
    Set.InjOn f (C : Set (Fin k)) ∧ (∀ i ∈ S, f i = g i) ∧
    (∀ i ∈ C, i ∉ S → f i ∈ U) ∧
    ∀ i j, T.Adj i j → j ∈ C → i ∈ C ∧ A (f i) (f j)
  let P := univ.filter Good
  have start : S ∈ P := mem_filter.mpr ⟨mem_univ _,Subset.rfl,g,seed,
    fun _ _ => rfl,fun i h n => (n h).elim,prior⟩
  obtain ⟨C,hC,best⟩ := exists_max_image P Finset.card ⟨S,start⟩
  obtain ⟨sub,f,inj,fixed,inside,arcs⟩ := (mem_filter.mp hC).2
  have step (i j) (ij : T.Adj i j) (ci : i ∈ C) : j ∈ C := by
    by_contra nj
    have less : C.card < k := by
      have h := card_lt_card (show C ⊂ univ from
        ⟨subset_univ _,fun h => nj (h (mem_univ j))⟩)
      simpa using h
    have rem := card_sdiff_add_card_eq_card sub
    let used := (C \ S).image f
    have enough : (used.erase (f i)).card < (U.filter (A (f i))).card := by
      have ub : ((C \ S).image f).card ≤ (C \ S).card := card_image_le
      have small := card_le_card (erase_subset (f i) used)
      unfold used at *
      by_cases si : i ∈ S
      · have eq : U.filter (A (f i)) = U := filter_eq_self.mpr (by rw [fixed i si];exact access i si)
        rw [eq]; omega
      have fi := inside i ci si
      have self : f i ∈ (C \ S).image f := mem_image_of_mem _ (mem_sdiff.mpr ⟨ci,si⟩)
      -- The used image of the parent cannot be an out-neighbour.
      have h := rich (f i) fi
      have := card_erase_add_one self
      omega
    obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card enough
    obtain ⟨zu,az⟩ := mem_filter.mp hz
    have fresh (w) (hw : w ∈ C) : f w ≠ z := by
      intro eq
      by_cases sw : w ∈ S
      · exact sep w sw (by rw [← fixed w sw,eq];exact zu)
      exact free (mem_erase.mpr ⟨by rintro rfl;exact ori _ _ az az,mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,sw⟩,eq⟩⟩)
    let F (v) := if v = j then z else f v
    have old (v) (hv : v ∈ C) : F v = f v := if_neg (by rintro rfl;exact nj hv)
    have new : F j = z := if_pos rfl
    have next : insert j C ∈ P := by
      refine mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),F,?_,?_,?_,?_⟩
      · intro u hu v hv eq
        rcases mem_insert.mp hu with rfl|cu <;> rcases mem_insert.mp hv with rfl|cv
        · rfl
        · rw [new,old _ cv] at eq; exact (fresh _ cv eq.symm).elim
        · rw [new,old _ cu] at eq; exact (fresh _ cu eq).elim
        rw [old _ cu,old _ cv] at eq;exact inj cu cv eq
      · exact fun v h => (old v (sub h)).trans (fixed v h)
      · intro v h n
        rcases mem_insert.mp h with rfl|cv
        · rw [new];exact zu
        rw [old _ cv];exact inside v cv n
      intro u v e h
      rcases mem_insert.mp h with rfl|cv
      · have eq := (parents tree root).2 u i _ e ij
        rw [eq,old i ci,new];exact ⟨mem_insert_of_mem ci,az⟩
      obtain ⟨cu,a⟩ := arcs u v e cv
      rw [old _ cu,old _ cv];exact ⟨mem_insert_of_mem cu,a⟩
    have := best _ next
    rw [card_insert_of_notMem nj] at this
    omega
  have allC (v) : v ∈ C := by
    induction root v with
    | refl => exact sub rs
    | tail _ e ih => exact step _ _ e ih
  have fi : Function.Injective f := fun i j => inj (allC i) (allC j)
  refine ⟨f,fi.injOn,fun i j e _ => (arcs i j e (allC j)).2,?_⟩
  intro L
  apply card_le_card_of_injOn (fun v : Leaves T => f v.val) _ (fi.comp Subtype.val_injective).injOn
  intro v hv
  refine mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,?_,fun i e => (arcs i _ e (allC _)).2⟩⟩
  rintro h
  obtain ⟨i,hi,eq⟩ := mem_image.mp h
  exact mem_compl.mp v.property (fi eq ▸ hi)

set_option maxHeartbeats 1600000 in
/-- If the tree starts with a path on s vertices, few vertices of outdegree
at least k-s suffice, even with arbitrary later branching. -/
theorem pathSaturation (ori : ∀ x y, A x y → ¬ A y x) (hs : 1 ≤ s) (hk : s+2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (b : ℕ → Fin k) (br : b 0 = r)
    (step : ∀ i, i+1 < s → T.Adj (b i) (b (i+1)))
    (few : (univ.filter fun x => k ≤ deg A x + s).card ≤ 2*s-1) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let B := univ.filter fun x => k ≤ deg A x + s
  obtain ⟨U,ne,sep,rich,access⟩ := saturated ori hs hk chi B few
    (fun _ h => mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨p,pi,pe,ext⟩ := freePath ori (k := k) (c := s) (by omega) chi (by omega)
  have pb (i) (hi : i ∈ range s) : p i ∈ B := by
    have sub : (univ.filter fun z => z ∉ (range s).image p ∧ A (p i) z) ⊆
        univ.filter (A (p i)) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
    exact mem_filter.mpr ⟨mem_univ _,(ext i (mem_range.mp hi)).trans
      (Nat.add_le_add_right (card_le_card sub) _)⟩
  let S := (range s).image b
  have bi := simpleTrace tree root b br step
  have card : S.card = s := (card_image_of_injOn bi).trans (card_range _)
  have index (v : Fin k) : ∃ i : ℕ, v ∈ S → i ∈ range s ∧ b i = v := by
    by_cases h : v ∈ S
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    exact ⟨0,fun q => (h q).elim⟩
  choose a ha using index
  let g v := p (a v)
  have atB (v) (hv : v ∈ S) := pb (a v) (ha v hv).1
  have val (i) (hi : i ∈ range s) : g (b i) = p i := by
    obtain ⟨hz,e⟩ := ha (b i) (mem_image_of_mem b hi)
    exact congrArg p (bi hz hi e)
  have sr : r ∈ S := mem_image.mpr ⟨0,mem_range.mpr hs,br⟩
  refine seedPool ori tree root S sr g ?_ ?_ U
    (fun i hi => disjoint_left.mp sep (atB i hi))
    (fun i hi => access _ (atB i hi)) ?_ ?_
  · intro i hi j hj eq
    rw [← (ha i hi).2,← (ha j hj).2]
    exact congrArg b (pi (ha i hi).1 (ha j hj).1 eq)
  · intro i j e hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    cases m with
    | zero => rw [br] at e;exact ((parents tree root).1 _ e).elim
    | succ n =>
      have lt := mem_range.mp hm
      have hn : n ∈ range s := mem_range.mpr (by omega)
      have eq := (parents tree root).2 _ _ _ e (step n lt)
      rw [eq,val n hn,val _ hm]
      exact ⟨mem_image_of_mem b hn,pe n lt⟩
  · obtain ⟨u,hu⟩ := ne
    have lt : (U.filter (A u)).card < U.card := card_lt_card
      ⟨filter_subset _ _, fun incl => by
        have e := (mem_filter.mp (incl hu)).2
        exact ori u u e e⟩
    rw [rich u hu] at lt
    omega
  intro v hv
  rw [rich v hv,card]
  omega

/-- Residual H2 after excluding every tight degree threshold along a root path. -/
def ThickResidual : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ r, (∀ v, Relation.ReflTransGen T.Adj r v) →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine T →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T →
      OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T → 3 ≤ (centres T).card →
      (∀ s : ℕ, 1 ≤ s → s+2 ≤ k → ∀ b : ℕ → Fin k, b 0 = r →
        (∀ i, i+1 < s → T.Adj (b i) (b (i+1))) →
        2*s ≤ (univ.filter fun x => k ≤ deg A x + s).card) → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T


theorem thick_iff :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ ThickResidual := by
  rw [manyCentres_iff]
  constructor
  · intro h k hk V inst A ori chi T tree r root n p br c _
    exact h k hk V A ori chi T tree r root n p br c
  intro h k hk V inst A ori chi T tree r root n p br c
  by_contra bad
  apply bad
  apply h k hk V A ori chi T tree r root n p br c
  intro s hs sk b start step
  by_contra! few
  exact bad (pathSaturation ori hs sk chi tree root b start step (by omega))
end OutwardFan

/- Burr P6 DK by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See expandAllChain and expandAllFork. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z v : V} {B : Finset V} {f : V → ℕ}
variable {T : Digraph (Fin k)} {r s t : Fin k} {C : Finset (Fin k)}
noncomputable def fee (A : V → V → Prop) (k : ℕ) (x y z v : V) :=
  price A {x,y,z} k v - if A x v ∧ A v y ∧ A v z then 1 else 0

noncomputable def pool (A : V → V → Prop) (Z : Finset V) (c : V → ℕ) (x : V) (q : ℕ) :=
  univ.filter fun v => v ∉ Z ∧ A x v ∧ c v < q

theorem spentBound {Z W D : Finset V}
    (h : ∀ w ∈ W, w ∉ Z → A v w → w ∈ D) :
    freeDeg A Z v ≤ freeDeg A W v + D.card := by
  unfold freeDeg
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro w hw
  obtain ⟨a,b,e⟩ := mem_filter.mp hw
  by_cases t : w ∈ W
  · exact mem_union_right _ (h w t b e)
  exact mem_union_left _ (mem_filter.mpr ⟨a,t,e⟩)

theorem feeRoot (ori : ∀ i j, A i j → ¬ A j i)
    (h : Stock A B x k 3 m) (q : ℕ) (hq : q ≤ m) :
    q ≤ (pool A {x,y,z} (fee A k x y z) x q).card + 2 := by
  by_cases l : q = 0
  · omega
  have sub : offers A B x k 3 (q-1) ⊆
      pool A {x,y,z} (fee A k x y z) x q ∪ {y,z} := by
    intro v hv
    obtain ⟨a,_,e,d⟩ := mem_filter.mp hv
    by_cases b : v ∈ ({y,z} : Finset V)
    · exact mem_union_right _ b
    have n := ori _ _ e
    have ne : v ≠ x := by rintro rfl;exact n e
    refine mem_union_left _ (mem_filter.mpr ⟨a,by simp [ne,b],e,?_⟩)
    unfold fee price
    split
    · have u := spentBound (A:=A) (Z:=B) (W:={x,y,z}) (v:=v) (D:={y,z})
        (by simp only [mem_insert,mem_singleton]; grind)
      have r := card_insert_le y ({z} : Finset V)
      rw [card_singleton] at r
      omega
    next bad =>
      have u := spentBound (A:=A) (Z:=B) (W:={x,y,z}) (v:=v)
        (D:=if A v y then {y} else {z})
        (by split <;> simp only [mem_insert,mem_singleton] <;> grind)
      split at u <;> rw [card_singleton] at u <;> omega
  have := (card_le_card sub).trans (card_union_le _ _)
  have r := card_insert_le y ({z} : Finset V)
  rw [card_singleton] at r
  have := h.2 (q-1) (by omega)
  omega

theorem feeLater (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 3 m) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (u : f x < f y) (w : f y < f z) (q : ℕ) (hq : q ≤ m) :
    q ≤ (pool A {x,y,z} (fee A k x y z) y q).card + 1 ∧
    q ≤ (pool A {x,y,z} (fee A k x y z) z q).card := by
  have inc (p : V) : (avail A {x,y,z} p k q).card ≤
      (pool A {x,y,z} (fee A k x y z) p q).card := by
    apply card_le_card
    intro i hi
    obtain ⟨a,b,c,d⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,b,c,(Nat.sub_le _ _).trans_lt d⟩
  have i := transfer ori (ord.2 y hy) {z} {z} (Z:={x,y,z})
    (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
    (by simp) q hq
  have j := transfer ori (ord.2 z hz) ∅ ∅ (Z:={x,y,z})
    (by simp only [beforeSet,mem_filter,mem_insert,mem_singleton];grind)
    (by simp) q hq
  simp at i j
  have := inc y
  have := inc z
  omega

theorem feeShort (ori : ∀ i j, A i j → ¬ A j i)
    {U : Finset V} (hv : v ∈ U) {j : ℕ} (ok : fee A k x y z v ≤ j)
    (bad : k > freeDeg A ({x,y,z} ∪ U) v + U.card + 3 + j) :
    A x v ∧ A v y ∧ A v z ∧
    k ≤ freeDeg A ({x,y,z} ∪ U) v + U.card + 3 + j + 1 ∧
    ∀ w ∈ U, w ≠ v → A v w := by
  have d := spentBound (A:=A) (Z:={x,y,z}) (W:={x,y,z} ∪ U) (v:=v) (D:=U.erase v)
    (by
      intro w hw n e
      exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,(mem_union.mp hw).resolve_left n⟩)
  rw [card_erase_of_mem hv] at d
  have m := card_pos.mpr (show U.Nonempty from ⟨v,hv⟩)
  unfold fee price at ok
  split at ok
  next h =>
    refine ⟨h.1,h.2.1,h.2.2,by omega,?_⟩
    intro w hw ne
    by_contra no
    have g := spentBound (A:=A) (Z:={x,y,z}) (W:={x,y,z} ∪ U) (v:=v)
      (D:=(U.erase v).erase w) (by
        intro p hp n e
        exact mem_erase.mpr ⟨by rintro rfl;exact no e,mem_erase.mpr
          ⟨by rintro rfl;exact ori _ _ e e,(mem_union.mp hp).resolve_left n⟩⟩)
    have t := mem_erase.mpr ⟨ne,hw⟩
    have := card_pos.mpr (show (U.erase v).Nonempty from ⟨w,t⟩)
    rw [card_erase_of_mem t,card_erase_of_mem hv] at g
    rw [card_erase_of_mem hv] at this
    omega
  omega

theorem finalFloor (hk : 2 ≤ k) (tree : IsOrientedTree T)
    (root : ∀ i, Relation.ReflTransGen T.Adj r i)
    (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    {G : Fin k → V} (ok : Core A T G)
    {I : Finset V} (inside : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, G i ∈ I)
    (idx : ↥C ≃ Fin C.card)
    (floor : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, i ∉ C →
      k ≤ freeDeg A I (G i) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + C.card)
    (tip : ∀ i : ↥C, k ≤ freeDeg A I (G i.val) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + (idx i).val) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have bd (i) (j : Leaves T) (e : T.Adj i j.val) (d : ℕ)
      (h : k ≤ freeDeg A I (G i) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + d) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + d := by
    have le : freeDeg A I (G i) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card := by
      apply card_le_card
      intro v hv
      obtain ⟨u,n,a⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨u,?_,fun b f => ?_⟩
      · intro hv
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
        exact n (inside b hb)
      rw [(parents tree root).2 _ _ _ f e]
      exact a
    unfold Leaves
    rw [Fintype.card_coe,card_compl,Fintype.card_fin]
    omega
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))
  refine ⟨G,ok.1,ok.2,gradedHall (d := C.card) _ ?_ (fun i => leaf (idx.symm i))
      (ileaf.comp idx.symm.injective) ?_⟩
  · intro j
    have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
    apply bd _ _ e
    by_cases ci : i ∈ C
    · exact (tip ⟨i,ci⟩).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    exact floor _ (mem_filter.mpr ⟨mem_univ _,_,e⟩) ci
  intro j
  simpa only [Equiv.apply_symm_apply] using bd _ _ (edge (idx.symm j)) _ (tip (idx.symm j))

theorem centreRoom (ori : ∀ i j, A i j → ¬ A j i)
    {I : Finset V} (hv : v ∈ I) (d : k ≤ deg A v + 3) :
    k ≤ freeDeg A I v + I.card + 2 := by
  have b := spentBound (A:=A) (Z:=∅) (W:=I) (v:=v) (D:=I.erase v)
    (fun w h _ e => mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,h⟩)
  rw [card_erase_of_mem hv] at b
  have h : freeDeg A ∅ v = deg A v := by simp [freeDeg,deg]
  have := card_pos.mpr (show I.Nonempty from ⟨v,hv⟩)
  omega

theorem demotedRoom (ori : ∀ i j, A i j → ¬ A j i)
    {I : Finset V} (hx : x ∈ I) (hy : y ∈ I) (hv : v ∈ I)
    (xy : A x y) (vy : A v y) (ne : x ≠ v) (d : k ≤ deg A y + 3) :
    k ≤ freeDeg A I y + I.card := by
  have yn : y ≠ x := by rintro rfl;exact ori _ _ xy xy
  have vn : v ≠ y := by rintro rfl;exact ori _ _ vy vy
  have nx := ori _ _ xy
  have nv := ori _ _ vy
  have ny : ¬ A y y := fun e => ori _ _ e e
  have b := spentBound (A:=A) (Z:=∅) (W:=I) (v:=y) (D:=((I.erase x).erase y).erase v)
    (by simp only [mem_erase];grind)
  have a := mem_erase.mpr ⟨yn,hy⟩
  have c := mem_erase.mpr ⟨vn,mem_erase.mpr ⟨ne.symm,hv⟩⟩
  have p := card_pos.mpr (show ((I.erase x).erase y).Nonempty from ⟨v,c⟩)
  rw [card_erase_of_mem c,card_erase_of_mem a,card_erase_of_mem hx] at b
  rw [card_erase_of_mem a,card_erase_of_mem hx] at p
  have h : freeDeg A ∅ y = deg A y := by simp [freeDeg,deg]
  omega

omit [Fintype V] in
theorem exchangeCore {G : Fin k → V} (ok : Core A T G)
    (xy : A x y) (xv : A x v) (xn : x ≠ y) (xv' : x ≠ v)
    (par : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T → G j = y ∨ G j = v → G i = x)
    (child : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T →
       G i ≠ v ∧ (G i = y → A v (G j))) :
    Core A T (fun i => Equiv.swap v y (G i)) := by
  refine ⟨fun _ a _ b e => ok.1 a b ((Equiv.swap v y).injective e),?_⟩
  intro i j e hj
  dsimp only
  by_cases a : G j = y ∨ G j = v
  · rw [par _ _ e hj a,Equiv.swap_apply_of_ne_of_ne xv' xn]
    rcases a with h|h
    · rw [h,Equiv.swap_apply_right];exact xv
    rw [h,Equiv.swap_apply_left];exact xy
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => a (.inr h)) (fun h => a (.inl h))]
  obtain ⟨n,p⟩ := child _ _ e hj
  by_cases b : G i = y
  · rw [b,Equiv.swap_apply_right];exact p b
  rw [Equiv.swap_apply_of_ne_of_ne n b]
  exact ok.2 _ _ e hj

set_option maxHeartbeats 1800000 in
theorem rescue (ori : ∀ i j, A i j → ¬ A j i) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ i, Relation.ReflTransGen T.Adj r i)
    (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    {G : Fin k → V} (ok : Core A T G) (idx : ↥C ≃ Fin C.card)
    (xy : A x y) (rs : T.Adj r s) (hs : s ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (gr : G r = x) (gs : G s = y)
    (core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image G = {x,y,z})
    (cnt : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = C.card + 3) (big : 2 ≤ C.card)
    (high : ∀ p ∈ ({x,y,z} : Finset V), k ≤ deg A p + 3)
    (pay : ∀ i : ↥C, fee A k x y z (G i.val) ≤ (idx i).val) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let U := C.image G
  let Z : Finset V := {x,y,z}
  let I := Z ∪ U
  have cu : U.card = C.card := card_image_of_injOn (fun _ h _ b e => ok.1 (sub h) (sub b) e)
  have old (i) (hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (n : i ∉ C) : G i ∈ Z := by
    unfold Z; rw [← core];exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,n⟩)
  have inside (i) (hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : G i ∈ I := by
    by_cases h : i ∈ C
    · exact mem_union_right _ (mem_image_of_mem _ h)
    exact mem_union_left _ (old _ hi h)
  have eq : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image G = I := by
    ext w
    constructor
    · intro h;obtain ⟨i,hi,rfl⟩ := mem_image.mp h;exact inside i hi
    intro h
    rcases mem_union.mp h with l|l
    · unfold Z at l;rw [← core] at l
      exact Finset.image_mono G sdiff_subset l
    exact Finset.image_mono G sub l
  have ci : I.card = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card := by rw [← eq,card_image_of_injOn ok.1]
  have floor (p) (h : p ∈ Z) : k ≤ freeDeg A I p + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + C.card := by
    have := centreRoom ori (mem_union_left U h) (high p h)
    change k ≤ freeDeg A I p + I.card + 2 at this
    omega
  by_cases good : ∀ i : ↥C, k ≤ freeDeg A I (G i.val) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + (idx i).val
  · exact finalFloor hk tree root sub terminal ok inside idx (fun i h n => floor _ (old i h n)) good
  push Not at good
  obtain ⟨i,bad⟩ := good
  let v := G i.val
  have hv : v ∈ U := mem_image_of_mem _ i.property
  have vi : v ∈ I := mem_union_right _ hv
  have yi : y ∈ I := mem_union_left _ (by simp [Z])
  have xi : x ∈ I := mem_union_left _ (by simp [Z])
  have short (b : ↥C) (h : k > freeDeg A I (G b.val) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + (idx b).val) :=
    feeShort ori (show G b.val ∈ U from mem_image_of_mem _ b.property) (pay b)
      (by rw [cu,Nat.add_assoc _ C.card 3,← cnt];exact h)
  obtain ⟨xv,vy,vz,one,dom⟩ := short i bad
  change A x v at xv
  change A v y at vy
  change A v z at vz
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have xv' : x ≠ v := by intro e;rw [e] at xv;exact ori _ _ xv xv
  have nx := ori _ _ xy
  have ny := ori _ _ vy
  have nz := ori _ _ vz
  have par (p j) (e : T.Adj p j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (h : G j = y ∨ G j = v) : G p = x := by
    rcases h with h|h
    · have js := ok.1 hj hs (h.trans gs.symm)
      rw [js] at e
      rw [(parents tree root).2 _ _ _ e rs,gr]
    have a := ok.2 p j e hj
    rw [h] at a
    have b := old p (mem_filter.mpr ⟨mem_univ _,_,e⟩) (fun c => terminal p c j e hj)
    simp only [Z,mem_insert,mem_singleton] at b
    grind
  have child (p j) (e : T.Adj p j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) :
      G p ≠ v ∧ (G p = y → A v (G j)) := by
    have n : G p ≠ v := fun h => terminal _ ((ok.1 (mem_filter.mpr ⟨mem_univ _,_,e⟩)
      (sub i.property) h).symm ▸ i.property) _ e hj
    refine ⟨n,?_⟩
    intro h
    have a := ok.2 _ _ e hj
    rw [h] at a
    rcases mem_union.mp (inside j hj) with b|b
    · have loop : ¬ A y y := fun e => ori _ _ e e
      simp only [Z,mem_insert,mem_singleton] at b
      grind
    exact dom _ b (fun eq' => ny (by rw [eq'] at a;exact a))
  have newCore := exchangeCore ok xy xv xn xv' par child
  have keep (p) (h : p ∈ I) : Equiv.swap v y p ∈ I := by
    by_cases pv : p = v
    · rw [pv,Equiv.swap_apply_left];exact yi
    by_cases py : p = y
    · rw [py,Equiv.swap_apply_right];exact vi
    rw [Equiv.swap_apply_of_ne_of_ne pv py];exact h
  refine finalFloor hk tree root sub terminal newCore (fun p h => keep _ (inside p h)) idx ?_ ?_
  · intro p hp np
    have n : G p ≠ v := fun h => np ((ok.1 hp (sub i.property) h).symm ▸ i.property)
    by_cases py : G p = y
    · rw [py,Equiv.swap_apply_right]
      rw [cu,Nat.add_assoc _ C.card 3,← cnt] at one
      exact one.trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (idx i).isLt _)
    rw [Equiv.swap_apply_of_ne_of_ne n py]
    exact floor _ (old _ hp np)
  intro j
  by_cases jv : G j.val = v
  · rw [jv,Equiv.swap_apply_left]
    have d := demotedRoom ori xi yi vi xy vy xv' (high y (by simp))
    rw [ci] at d
    exact d.trans (Nat.le_add_right _ _)
  have jy : G j.val ≠ y := by
    intro h
    have hs : y ∈ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image G := by rw [core];simp
    obtain ⟨p,hp,ep⟩ := mem_image.mp hs
    have t := ok.1 (mem_sdiff.mp hp).1 (sub j.property) (ep.trans h.symm)
    exact (mem_sdiff.mp hp).2 (t.symm ▸ j.property)
  rw [Equiv.swap_apply_of_ne_of_ne jv jy]
  by_contra! h
  exact ori _ _ (dom _ (mem_image_of_mem _ j.property) jv)
    ((short j h).2.2.2.2 _ hv (Ne.symm jv))


set_option maxHeartbeats 2400000 in
theorem commonFee (ori : ∀ i j, A i j → ¬ A j i) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {t₀ p : Fin k} (rsE : T.Adj r s) (pt : T.Adj p t₀) (pr : p = r ∨ p = s)
    (st : s ≠ t₀) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (base : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t₀})
    (cover : ∀ i ∈ C, T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i)
    (left : (C.filter (T.Adj r)).card = a)
    (mid : (C.filter (T.Adj s)).card = 1)
    (last : (C.filter (T.Adj t₀)).card = 1)
    (ord : Ordered A B f k 3 (a+1+1))
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (u : f x < f y) (ww : f y < f z)
    (xy : A x y) (pz : A (if p=r then x else y) z) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by rintro rfl;exact no _ rsE
  have rt : r ≠ t₀ := by rintro rfl;exact no _ pt
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := base
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [base] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := cover _ h
  have total : C.card = a+1+1 := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+1+1 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),left,mid,last]

  have xn : x ≠ y := by rintro rfl;omega
  have zn : y ≠ z := by rintro rfl;omega
  have xz : x ≠ z := by rintro rfl;omega
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [base];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [base];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v

  have terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [base] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e rsE)

    have e' := uniq _ _ _ e pt
    grind
  have inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)) := by
    rw [base]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind

  have arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j) := by
    intro i j e h
    rw [base] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e rsE,gr,gs];exact xy

    rw [uniq _ _ _ e pt,gt]
    rcases pr with h|h
    · simp [h] at pz;rw [h,gr];exact pz
    simp [h,rs.symm] at pz;rw [h,gs];exact pz
  have allowed (i : ↥C) (v) (h : v ∈ F i) :
      v ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧ ∀ j, T.Adj j i.val → A (g j) v := by
    rw [core]
    exact (mem_filter.mp h).2
  let cost := fee A k x y z
  have cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun v => cost v < q).card + C.card := by
    intro S q hq
    rw [total] at hq ⊢
    by_cases nz : S.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
    let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
    let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
    have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
      split
      · exact card_le_card_of_injOn Subtype.val
          (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
      next h =>
        have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
          (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
        simp [num,eq]
    have size : S.card ≤ num r + num s + num t₀ := by
      let L (i : Fin k) := S.filter fun j => T.Adj i j.val
      have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
        intro j h
        simp only [L,mem_union,mem_filter]
        have := all j.val j.property
        tauto
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have seen : P r ∨ P s ∨ P t₀ := by
      obtain ⟨j,hj⟩ := nz
      rcases all j.val j.property with e|e|e
      · exact .inl ⟨j,hj,e⟩
      · exact .inr (.inl ⟨j,hj,e⟩)
      exact .inr (.inr ⟨j,hj,e⟩)
    have inc (i) (h : P i) : (pool A {x,y,z} cost (g i) q).card ≤
        ((S.biUnion F).filter fun z' => cost z' < q).card := by
      obtain ⟨j,hj,e⟩ := h
      apply card_le_card
      intro v hv
      obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
        ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,cost⟩
    have l := bound r
    have d := bound s
    have w := bound t₀
    rw [left] at l
    rw [mid] at d
    rw [last] at w

    obtain ⟨dy,dz⟩ := feeLater ori ord hx hy hz u ww q hq
    by_cases pz' : P t₀
    · have i := inc _ pz'
      rw [gt] at i
      unfold cost at i ⊢
      split_ifs at l d w <;> omega
    by_cases py : P s
    · have i := inc _ py
      rw [gs] at i
      unfold cost at i ⊢
      split_ifs at l d w <;> omega
    have i := inc _ (seen.resolve_right (fun h => h.elim py pz'))
    rw [gr] at i
    have := feeRoot (y:=y) (z:=z) ori (ord.2 _ hx) q hq
    unfold cost at i ⊢
    split_ifs at l d w <;> omega
  obtain ⟨f,p,fi,pi,good⟩ := (jointHall F cost C.card).mp cuts
  let index (i : ↥C) : Fin C.card := ⟨p i,(good i).2.2⟩
  have mono : Function.Injective index := fun _ _ e => pi (congrArg Fin.val e)
  let idx : ↥C ≃ Fin C.card := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mono,by simp⟩)
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed _ _ (good i).1).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
  have ok : Core A T G := by
    constructor
    · intro i hi j hj eq
      by_cases a : i ∈ C <;> by_cases b : j ∈ C
      · rw [gf ⟨i,a⟩,gf ⟨j,b⟩] at eq
        exact congrArg Subtype.val (fi eq)
      · exact (sep ⟨i,a⟩ _ (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)).elim
      · exact (sep ⟨j,b⟩ _ (mem_sdiff.mpr ⟨hi,a⟩) (by simpa [G,a,b] using eq.symm)).elim
      exact inj (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)
    intro i j e hj
    have a : i ∉ C := fun hi => terminal i hi j e hj
    by_cases b : j ∈ C
    · simpa [G,a,b] using (allowed _ _ (good ⟨j,b⟩).1).2 i e
    simpa [G,a,b] using arcs _ _ e (mem_sdiff.mpr ⟨hj,b⟩)

  have ns (j) (hj : j ∈ ({r,s,t₀} : Finset _)) : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T ∧ j ∉ C := by
    rw [← base] at hj
    exact mem_sdiff.mp hj
  have nr := ns r (by simp)
  have ns' := ns s (by simp)
  have nt := ns t₀ (by simp)
  have er : G r = x := by simp [G,nr.2,gr]
  have es : G s = y := by simp [G,ns'.2,gs]
  have et : G t₀ = z := by simp [G,nt.2,gt]
  refine rescue (z:=z) ori hk tree root sub terminal ok idx xy rsE ns'.1 er es ?_ ?_ (by omega) ?_ ?_
  · rw [base];simp [er,es,et]
  · have := card_sdiff_add_card_eq_card sub
    omega
  · intro v hv
    have d (b) (h : b ∈ B) := totalDegree (ord.2 b h)
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> apply d <;> assumption
  intro j
  rw [gf]
  exact (good j).2.1

theorem expandAllChain (ori : ∀ i j, A i j → ¬ A j i) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (h : Triple T r s t C a 1 1) (ha : 0 < a) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide)
    (by omega : 0 < a+1+1) (tripleSize tree root h).2
  by_contra fail

  have up := forcedOrder ori ord ha (by decide : 0 < 1)
    (fun q => fail (payTriple ori hk tree root h q))
  obtain ⟨x,hx,y,hy,z,hz,d,hd,xy,yz,zd⟩ := pathFour bad
  have st : s ≠ t := by have := h.st;rintro rfl;exact tree.1 _ _ this this
  have sr : s ≠ r := by have := h.rs;rintro rfl;exact (parents tree root).1 _ this
  exact fail (commonFee ori hk tree root h.rs h.st (.inr rfl) st h.sub h.core
    h.cover h.left h.mid h.last ord hx hy hz (up _ hx _ hy _ hz xy yz)
    (up _ hy _ hz _ hd yz zd) xy (by simpa [sr] using yz))

theorem expandAllFork (ori : ∀ i j, A i j → ¬ A j i) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (h : ForkShape T r s t C a 1 1) (ha : 0 < a) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide)
    (by omega : 0 < a+1+1) (forkSize tree root h).2
  by_contra fail

  obtain ⟨x,hx,y,hy,z,hz,xy,xz,w,_⟩ := goodFork ori ord.1 bad
  have u := (forkEveryPair ori ord ha (fun q => fail (payForkShape ori hk tree root h q))
    hx hy hz xy xz w).1
  exact fail (commonFee ori hk tree root h.rs h.st (.inl rfl) h.sep h.sub h.core
    h.cover h.left h.mid h.last ord hx hy hz u w xy (by simpa using xz))

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k a b c : ℕ}
variable {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
set_option maxHeartbeats 1600000 in
theorem directCuts (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (big : 2 ≤ C.card) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (prior : ∀ i ∈ C, ∃ p, T.Adj p i)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + (C.card+1) ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + (C.card+1)))
    (F : ↥C → Finset V)
    (extra : ∃ i, ∃ j : Leaves T, i ∉ C ∧ T.Adj i j.val ∧ k ≤ deg A (g i) + 3)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (pay : ∀ i z, z ∈ F i → k ≤ deg A z + 2 + LiftRank (cost z) ∨
      k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + LiftRank (cost z))
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨f,p,fi,pi,good⟩ := (jointHall F cost C.card).mp cuts
  let index (i : ↥C) : Fin C.card := ⟨p i,(good i).2.2⟩
  have mono : Function.Injective index := fun _ _ e => pi (congrArg Fin.val e)
  let idx : ↥C ≃ Fin C.card := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mono,by simp⟩)
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed _ _ (good i).1).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
  have ok : Core A T G := by
    constructor
    · intro i hi j hj eq
      by_cases a : i ∈ C <;> by_cases b : j ∈ C
      · rw [gf ⟨i,a⟩,gf ⟨j,b⟩] at eq
        exact congrArg Subtype.val (fi eq)
      · exact (sep ⟨i,a⟩ _ (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)).elim
      · exact (sep ⟨j,b⟩ _ (mem_sdiff.mpr ⟨hi,a⟩) (by simpa [G,a,b] using eq.symm)).elim
      exact inj (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,b⟩) (by simpa [G,a,b] using eq)
    intro i j e hj
    have a : i ∉ C := fun hi => terminal i hi j e hj
    by_cases b : j ∈ C
    · simpa [G,a,b] using (allowed _ _ (good ⟨j,b⟩).1).2 i e
    simpa [G,a,b] using arcs _ _ e (mem_sdiff.mpr ⟨hj,b⟩)
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + LiftRank (idx i).val := by
    have le : cost (f i) ≤ (idx i).val := (good i).2.1
    rcases pay i _ (good i).1 with h|h
    · apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,prior _ i.property⟩)
      rw [gf];unfold LiftRank at *;split_ifs at * <;> omega
    apply freeLeaf ori tree root C sub (g := g) (fun a ha => by simp [G,ha]) i.property j e
    rw [gf];unfold LiftRank at *;split_ifs at * <;> omega
  have hall : ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G)).card := by
    refine bonusHall _ big ?_ (fun i => leaf (idx.symm i))
      (ileaf.comp idx.symm.injective) ?_ ?_
    · intro j
      have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
      obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
      by_cases ci : i ∈ C
      · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (by have := (idx ⟨i,ci⟩).isLt;unfold LiftRank;split <;> omega) _)
      rcases base i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) j e with d|⟨p,d⟩
      · apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
        simpa only [G,dif_neg ci] using d
      apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,p⟩)
      simpa only [G,dif_neg ci] using d
    · intro i
      simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))

    obtain ⟨i,j,n,e,h⟩ := extra
    refine ⟨j,?_,?_⟩
    · intro p eq
      have a := edge (idx.symm p)
      rw [eq] at a
      exact n (((parents tree root).2 _ _ _ a e) ▸ (idx.symm p).property)
    apply leafBound ori tree root ok j e (n:=1) (.inl rfl)
    simpa [G,n] using h
  exact ⟨G,ok.1,ok.2,hall⟩


def EndLeaf (T : Digraph (Fin k)) (r t : Fin k) :=
  ∃ j : Leaves T, T.Adj r j.val ∨ T.Adj t j.val

set_option maxHeartbeats 2000000 in
theorem directPath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : Triple T r s t₀ C a b c)
    (extra : EndLeaf T r t₀) (big : 2 ≤ a+b+c) (fitted : ∃ x y z, A x y ∧ A y z ∧
      k ≤ deg A x + 3 ∧ k ≤ deg A y + 2 + (a+b+c+1) ∧
      k ≤ deg A z + 3 ∧ BonusJoint A k a b c x y z) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨x,y,z,xy,yz,hx,hy,hz,good⟩ := fitted
  obtain ⟨no,uniq⟩ := parents tree root
  have rs : r ≠ s := by have e := shape.rs; rintro rfl;exact no _ e
  have rt : r ≠ t₀ := by have e := shape.st; rintro rfl;exact no _ e
  have st : s ≠ t₀ := by have e := shape.st; rintro rfl;exact tree.1 _ _ e e
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ := by
    have e := shape.core
    have d : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun e => (mem_sdiff.mp e).2 h
    rw [shape.core] at d
    simpa using d
  have all (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t₀ i := shape.cover _ h
  have total : C.card = a+b+c := by
    let X := C.filter (T.Adj r)
    let Y := C.filter (T.Adj s)
    let Z := C.filter (T.Adj t₀)
    have d {i j} (ne : i ≠ j) : Disjoint (C.filter (T.Adj i)) (C.filter (T.Adj j)) :=
      disjoint_left.mpr fun _ h g => ne (uniq _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2)
    have eq : C = X ∪ Y ∪ Z := by
      ext i
      simp only [X,Y,Z,mem_union,mem_filter]
      specialize all i
      tauto
    calc
      C.card = (X ∪ Y ∪ Z).card := congrArg Finset.card eq
      _ = a+b+c := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have pos := shape.live
  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have zn : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  have xz : x ≠ z := by rintro rfl;exact ori _ _ xy yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 3 := by rw [shape.core];simp [rs,rt,st]
  let F (i : ↥C) := univ.filter fun v => v ∉ ({x,y,z} : Finset V) ∧
    ∀ j, T.Adj j i.val → A (g j) v
  refine directCuts ori hk tree root C (by omega) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ ?_ (fun w => compressFee (price A {x,y,z} k w)) ?_ ?_
  · intro i ci j e ij
    obtain ⟨ir,is',it⟩ := off i ci
    by_cases cj : j ∈ C
    · rcases all j cj with h|h|h
      · exact ir (uniq _ _ _ e h)
      · exact is' (uniq _ _ _ e h)
      exact it (uniq _ _ _ e h)
    have h := mem_sdiff.mpr ⟨ij,cj⟩
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _ e
    · exact ir (uniq _ _ _ e shape.rs)
    exact is' (uniq _ _ _ e shape.st)
  · intro i ci
    rcases all i ci with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    exact ⟨_,e⟩
  · rw [shape.core]
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i j e h
    rw [shape.core] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ e).elim
    · rw [uniq _ _ _ e shape.rs,gr,gs];exact xy
    rw [uniq _ _ _ e shape.st,gs,gt];exact yz
  · intro i h _ _
    rw [shape.core] at h
    rw [total]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · left; rw [gr];omega
    · right; exact ⟨⟨_,shape.rs⟩,by rwa [gs]⟩
    left; rw [gt];omega
  · obtain ⟨j,e|e⟩ := extra
    · exact ⟨r,j,fun h => (off _ h).1 rfl,e,by rwa [gr]⟩
    exact ⟨t₀,j,fun h => (off _ h).2.2 rfl,e,by rwa [gt]⟩
  · intro i v h
    rw [core]
    exact (mem_filter.mp h).2
  · intro i v _
    right
    rw [core,count]
    unfold price LiftRank compressFee
    split_ifs <;> omega
  intro S q hq
  rw [total] at hq ⊢
  by_cases nz : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nz,card_empty];omega
  let P (i : Fin k) := ∃ j ∈ S, T.Adj i j.val
  let num (i : Fin k) := (S.filter fun j => T.Adj i j.val).card
  have bound (i) : num i ≤ if P i then (C.filter (T.Adj i)).card else 0 := by
    split
    · exact card_le_card_of_injOn Subtype.val
        (fun j h => mem_filter.mpr ⟨j.property,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    next h =>
      have eq : (S.filter fun j => T.Adj i j.val) = ∅ := eq_empty_of_forall_notMem
        (fun j hj => h ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
      simp [num,eq]
  have size : S.card ≤ num r + num s + num t₀ := by
    let L (i : Fin k) := S.filter fun j => T.Adj i j.val
    have sub : S ⊆ L r ∪ L s ∪ L t₀ := by
      intro j h
      simp only [L,mem_union,mem_filter]
      have := all j.val j.property
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have seen : P r ∨ P s ∨ P t₀ := by
    obtain ⟨j,hj⟩ := nz
    rcases all j.val j.property with e|e|e
    · exact .inl ⟨j,hj,e⟩
    · exact .inr (.inl ⟨j,hj,e⟩)
    exact .inr (.inr ⟨j,hj,e⟩)
  have positive (i) (h : P i) : 0 < (C.filter (T.Adj i)).card := by
    obtain ⟨j,_,e⟩ := h
    exact card_pos.mpr ⟨j.val,mem_filter.mpr ⟨j.property,e⟩⟩
  have inc (i) (h : P i) : (avail A {x,y,z} (g i) k (cutAt q)).card ≤
      ((S.biUnion F).filter fun z' => compressFee (price A {x,y,z} k z') < q).card := by
    obtain ⟨j,hj,e⟩ := h
    apply card_le_card
    intro v hv
    obtain ⟨u,n,edge,cost⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨u,n,fun p ep => by rw [uniq _ _ _ ep e];exact edge⟩⟩,by unfold cutAt at cost;unfold compressFee;split_ifs at * <;> omega⟩
  have l := bound r
  have d := bound s
  have w := bound t₀
  rw [shape.left] at l
  rw [shape.mid] at d
  rw [shape.last] at w
  rcases good (P r) (P s) (P t₀) q hq seen
    (by rw [← shape.left];exact positive r)
    (by rw [← shape.mid];exact positive s) (fun _ => pos) with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
  · have i := inc _ h
    rw [gr] at i
    split_ifs at * <;> omega
  · have i := inc _ h
    rw [gs] at i
    split_ifs at * <;> omega
  have i := inc _ h
  rw [gt] at i
  split_ifs at * <;> omega
theorem expandEndLeaf (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 0 1) (ha : 0 < a) (few : EndLeaf T r t₀) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have := (tripleSize tree root shape).1
  have := internalStrict tree
  obtain ⟨S,f,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=a+0+1+1) (by decide) (by omega) (by omega)
  by_contra fail
  have small : Ordered A S f k 3 (a+0+1) :=
    ⟨ord.1,fun i hi => ⟨(ord.2 i hi).1,fun j hj => (ord.2 i hi).2 j (by omega)⟩⟩
  have up := forcedOrder ori small ha (by decide : 0 < 1)
    (fun h => fail (payTriple ori hk tree root shape h))
  obtain ⟨i,hi,j,hj,l,hl,w,hw,ij,jl,lw,v,hv,iv,vj,vl⟩ := longFork bad up
  have il := (up i hi j hj l hl ij jl).trans (up j hj l hl w hw jl lw)
  have di := totalDegree (ord.2 _ hi)
  have dj := totalDegree (ord.2 _ hj)
  have dl := totalDegree (ord.2 _ hl)
  have dv := totalDegree (ord.2 _ hv)
  let I := univ.filter fun u => A i u ∧ A u l ∧ k ≤ deg A u + (a+0+1+1) + 2
  obtain ⟨u,hu,lo⟩ := exists_min_image I (deg A)
    ⟨j,mem_filter.mpr ⟨mem_univ _,ij,jl,by omega⟩⟩
  obtain ⟨_,iu,ul,du⟩ := mem_filter.mp hu
  have mn (p) (e : A i p) (g : A p l) (h : k ≤ deg A p + (a+0+1+1) + 2) :=
    lo p (mem_filter.mpr ⟨mem_univ _,e,g,h⟩)
  have last := swapLast ori ord hi hl il ul
  have first := swapBudget ori (ord.2 _ hi) (z:=l) (u:=u) mn
  apply fail
  apply directPath ori hk tree root shape few (by omega)
  refine ⟨i,u,l,iu,ul,by omega,by omega,by omega,?_⟩
  intro p s t q hq nz _ ns _
  have range : cutAt q ≤ a+0+1+1 := by unfold cutAt;split <;> omega
  have lower : q ≤ cutAt q := by unfold cutAt;split <;> omega
  specialize last _ range
  have b : q ≤ (avail A {i,u,l} i k (cutAt q)).card + 1 := by
    by_cases two : q = 2
    · subst q
      change 2 ≤ (avail A {i,u,l} i k 2).card + 1
      suffices 0 < (avail A {i,u,l} i k 2).card by omega
      by_cases e : j = u
      · subst u
        exact card_pos.mpr ⟨v,payExit ori iv vj vl 2 (by decide) (.inl (by omega))⟩
      have ne : j ≠ l := by rintro rfl;exact ori _ _ jl jl
      exact card_pos.mpr ⟨j,payExit ori ij e ne 2 (by decide) (.inl (by omega))⟩
    specialize first _ range
    by_cases low : q ≤ 2
    · omega
    rw [show cutAt q = q+1 from if_neg low] at first ⊢
    split at first <;> omega
  split_ifs <;> grind

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k a b c : ℕ}
variable {T : Digraph (Fin k)} {r s t : Fin k} {C : Finset (Fin k)}
theorem everyFork (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ForkShape T r s t C a b c) (hb : 0 < b) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_contra fail
  obtain ⟨ha,hb',hc,_⟩ := residualFork ori hk chi tree root shape hb fail
  subst b c
  exact fail (expandAllFork ori hk chi tree root shape ha)

def ThinArm (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k) :=
  ∃ s t C a, Triple T r s t C a 0 1 ∧ 3 ≤ a ∧ ¬EndLeaf T r t ∧
    (∀ i ∈ C, T.Adj r i → ¬ TwinTip T i) ∧ ShortcutGap A k (a+0+1) ∧ Narrow A k (a+0+1)

theorem thinChain (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t C a b c) (hm : 2 ≤ a+b+c)
    (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) : ThinArm A T r := by
  have narrow := narrowThree ori hk chi tree root (.inl shape) hm fail
  obtain ⟨ha,hc,⟨hb,g⟩|⟨hb,_⟩⟩ := residualChain ori hk chi tree root shape hm fail
  · subst c b
    have ne : a ≠ 2 := by rintro rfl; exact fail (expandSixChain ori hk chi tree root shape)
    refine ⟨s,t,C,a,shape,by omega,?_,?_,g,narrow⟩
    · exact fun h => fail (expandEndLeaf ori hk chi tree root shape (by omega) h)
    exact fun i hi e h => fail (expandRootTwin ori hk chi tree root shape (by omega) ⟨i,hi,e,h⟩)
  subst c b
  exact (fail (expandAllChain ori hk chi tree root shape (by omega))).elim

omit [Fintype V] in
theorem rootCentre (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (live : (centres T).Nonempty) : r ∈ centres T := by
  obtain ⟨v,hv⟩ := live
  have path := root v
  induction path with
  | refl => exact hv
  | @tail i j _ e ih =>
    obtain ⟨_,l,_,g⟩ := mem_filter.mp hv
    exact ih (mem_filter.mpr ⟨mem_univ _,j,mem_filter.mpr ⟨mem_univ _,l,g⟩,e⟩)

set_option maxHeartbeats 1800000 in
theorem threeLeft (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (br : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T) (three : (centres T).card = 3)
    (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) : ThinArm A T r := by
  obtain ⟨no,uniq⟩ := parents tree root
  have ra := rootCentre root (card_pos.mp (by omega))
  have two : ((centres T).erase r).card = 2 := by rw [card_erase_of_mem ra,three]
  obtain ⟨u,v,ne,pair⟩ := card_eq_two.mp two
  have eq : centres T = {r,u,v} := by rw [← pair,insert_erase ra]
  have ru : r ≠ u := fun h => notMem_erase _ _ (by rw [pair];simp [h])
  have rv : r ≠ v := fun h => notMem_erase _ _ (by rw [pair];simp [h])
  have incl : centres T ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i h
    obtain ⟨_,j,_,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,_,e⟩
  have pred (i) (h : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (nr : r ≠ i) : ∃ j ∈ centres T, T.Adj j i := by
    obtain ⟨j,_,e⟩ := (root i).cases_tail.resolve_left nr.symm
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,i,h,e⟩,e⟩
  have es : ∃ s t, centres T = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ T.Adj r s ∧
      (T.Adj r t ∨ T.Adj s t) := by
    obtain ⟨i,hi,e⟩ := pred u (incl (by rw [eq];simp)) ru
    obtain ⟨j,hj,g⟩ := pred v (incl (by rw [eq];simp)) rv
    simp only [eq,mem_insert,mem_singleton] at hi hj
    have iv : i = r ∨ i = v := by
      have ineq : i ≠ u := by rintro rfl;exact tree.1 _ _ e e
      tauto
    have ju : j = r ∨ j = u := by
      have jn : j ≠ v := by rintro rfl;exact tree.1 _ _ g g
      tauto
    rcases iv with rfl|rfl
    · refine ⟨u,v,eq,ru,rv,ne,e,?_⟩
      rcases ju with rfl|rfl <;> tauto
    rcases ju with rfl|rfl
    · exact ⟨i,u,eq.trans (by ext;simp;tauto),rv,ru,ne.symm,g,.inr e⟩
    exact (tree.1 _ _ e g).elim
  obtain ⟨s,t,base,rs,rt,st,es,et⟩ := es
  let C := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ centres T
  have sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := sdiff_subset
  have core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t} := by
    rw [← base]
    ext i
    simp only [C,mem_sdiff]
    exact ⟨fun h => by by_contra n;exact h.2 ⟨h.1,n⟩,fun h => ⟨incl h,fun a => a.2 h⟩⟩
  have cover (i) (h : i ∈ C) : T.Adj r i ∨ T.Adj s i ∨ T.Adj t i := by
    obtain ⟨j,hj,e⟩ := pred i (sub h) (by rintro rfl;exact (mem_sdiff.mp h).2 ra)
    simp only [base,mem_insert,mem_singleton] at hj
    grind
  let num (i : Fin k) := (C.filter (T.Adj i)).card
  have live (p) (hp : p ∈ centres T) (n : ∀ j ∈ centres T, ¬ T.Adj p j) : 0 < num p := by
    obtain ⟨_,j,hj,e⟩ := mem_filter.mp hp
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,fun h => n j h e⟩,e⟩⟩
  have lp (i) : ¬ T.Adj i i := fun e => tree.1 _ _ e e
  have lt : 0 < num t := by
    apply live t (by rw [base];simp)
    intro j h
    simp only [base,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no _
    · exact fun e => rt (uniq _ _ _ es e)
    exact lp _
  rcases et with e|e
  · have ls : 0 < num s := by
      apply live s (by rw [base];simp)
      intro j h
      simp only [base,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact no _
      · exact lp _
      exact fun g => rs (uniq _ _ _ e g)
    exact (fail (everyFork ori hk chi tree root (a:=num r) (c:=num t)
      ⟨es,e,st,sub,core,cover,rfl,rfl,rfl,lt⟩ ls)).elim
  have sh : Triple T r s t C (num r) (num s) (num t) :=
    ⟨es,e,sub,core,cover,rfl,rfl,rfl,lt⟩
  apply thinChain ori hk chi tree root sh _ fail
  obtain ⟨p,i,j,n,pi,pj,ii,ij⟩ := br
  have pc : p ∈ centres T := mem_filter.mpr ⟨mem_univ _,i,ii,pi⟩
  have pos (q w) (h : w ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (a : T.Adj q w) (n : w ∉ centres T) :
      0 < num q := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,n⟩,a⟩⟩
  have par (w) (a : T.Adj p w) (h : w ∈ centres T) :
      (w = s ∧ p = r) ∨ (w = t ∧ p = s) := by
    simp only [base,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (no _ a).elim
    · exact .inl ⟨rfl,uniq _ _ _ a es⟩
    exact .inr ⟨rfl,uniq _ _ _ a e⟩
  have both : i ∉ centres T ∨ j ∉ centres T := by
    by_contra! h
    have := par i pi h.1
    have := par j pj h.2
    grind
  simp only [base,mem_insert,mem_singleton] at pc
  rcases pc with rfl|rfl|rfl
  · rcases both with u|u
    · have := pos _ _ ii pi u;omega
    have := pos _ _ ij pj u;omega
  · rcases both with u|u
    · have := pos _ _ ii pi u;omega
    have := pos _ _ ij pj u;omega
  have ni : i ∉ centres T := by intro h; have := par _ pi h;grind
  have nj : j ∉ centres T := by intro h; have := par _ pj h;grind
  have b : ({i,j} : Finset _) ⊆ C.filter (T.Adj p) :=
    insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ii,ni⟩,pi⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ij,nj⟩,pj⟩))
  have h : 2 ≤ num p := by simpa [n] using card_le_card b
  omega
end OutwardFan

namespace OutwardFan
open scoped Classical
def ArmResidual : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ r, (∀ v, Relation.ReflTransGen T.Adj r v) →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine T →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T →
      OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T → 3 ≤ (centres T).card →
      (∀ s : ℕ, 1 ≤ s → s+2 ≤ k → ∀ b : ℕ → Fin k, b 0 = r →
        (∀ i, i+1 < s → T.Adj (b i) (b (i+1))) →
        2*s ≤ (univ.filter fun x => k ≤ deg A x + s).card) →
      (4 ≤ (centres T).card ∨ ThinArm A T r) → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

theorem arm_iff :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ ArmResidual := by
  rw [thick_iff]
  constructor
  · intro h k hk V inst A ori chi T tree r root n p br c tall _
    exact h k hk V A ori chi T tree r root n p br c tall
  intro h k hk V inst A ori chi T tree r root n p br c tall
  by_contra fail
  apply fail
  apply h k hk V A ori chi T tree r root n p br c tall
  by_cases big : 4 ≤ (centres T).card
  · exact .inl big
  exact .inr (threeLeft ori hk chi tree root br (by omega) fail)
end OutwardFan
