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

/- Burr P6 DL by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See expandTwinTerminal and four_of_repair. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

def liftAfter (h i : ℕ) := if i < h+1 then i else i+1

omit [Fintype V] in
theorem splitSelect (X W Y : ℕ → Finset V) (hm : 0 < m)
    (large : ∀ i < m, i+1 ≤ (W (i+1)).card)
    (cover : ∀ i < m, i ≤ (Y (i+2)).card)
    (rel : ∀ i j v, v ∈ W i → v ∈ Y j → v ∈ X i) :
    ∃ h : Fin m, ∃ g : Fin m → V, Function.Injective g ∧
      g h ∈ W (h.val+1) ∧ ∀ i, i ≠ h → g i ∈ (if i ≤ h then X (i.val+1) else Y (i.val+2)) := by
  let L := (range m).filter fun i => ¬ W (i+1) ⊆ X (i+1)
  obtain ⟨h,pre,post⟩ : ∃ h : Fin m, (∀ i < h.val, W (i+1) ⊆ X (i+1)) ∧
      (h.val+1 < m → ∃ v ∈ W (h.val+1), v ∉ X (h.val+1)) := by
    by_cases nz : L.Nonempty
    · obtain ⟨j,hj,lo⟩ := L.exists_min_image id nz
      obtain ⟨hj,n⟩ := mem_filter.mp hj
      refine ⟨⟨j,mem_range.mp hj⟩,?_,fun _ => not_subset.mp n⟩
      intro i hi
      by_contra bad
      exact hi.not_ge (lo i (mem_filter.mpr ⟨mem_range.mpr (hi.trans (mem_range.mp hj)),bad⟩))
    refine ⟨⟨m-1,by omega⟩,?_,by simp;omega⟩
    intro i hi
    by_contra b
    exact nz ⟨i,mem_filter.mpr ⟨mem_range.mpr (hi.trans (by simp;omega)),b⟩⟩
  let F (i : Fin m) := if i ≤ h then W (i.val+1) else Y (i.val+2)
  have hall : ∀ S : Finset (Fin m), S.card ≤ (S.biUnion F).card := by
    intro S
    by_cases live : S.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp live]
    obtain ⟨j,hj,top⟩ := S.exists_max_image Fin.val live
    have size := card_le_card_of_injOn (s:=S) (t:=range (j.val+1)) Fin.val
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (top _ hi))) Fin.val_injective.injOn
    rw [card_range] at size
    have inc : F j ⊆ S.biUnion F := fun v hv => mem_biUnion.mpr ⟨j,hj,hv⟩
    by_cases e : j ≤ h
    · rw [show F j = W (j.val+1) from if_pos e] at inc
      exact size.trans ((large _ j.isLt).trans (card_le_card inc))
    rw [show F j = Y (j.val+2) from if_neg e] at inc
    have n := cover _ j.isLt
    by_cases hs : h ∈ S
    · obtain ⟨v,hv,out⟩ := post (by omega)
      have vU : v ∈ S.biUnion F := mem_biUnion.mpr ⟨h,hs,by simpa [F] using hv⟩
      have lt := card_lt_card (show Y (j.val+2) ⊂ S.biUnion F from
        ⟨inc,fun s => out (rel _ _ _ hv (s vU))⟩)
      omega
    have sz := card_le_card_of_injOn (s := insert h S) (t := range (j.val+1)) Fin.val
      (by intro b hb; rcases mem_insert.mp hb with rfl|hb
          · exact mem_range.mpr (by omega)
          exact mem_range.mpr (Nat.lt_succ_of_le (top _ hb))) Fin.val_injective.injOn
    rw [card_insert_of_notMem hs,card_range] at sz
    exact (by omega : S.card ≤ j.val).trans (n.trans (card_le_card inc))
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨h,g,inj,by simpa [F] using mem h,?_⟩
  intro i n
  by_cases d : i ≤ h
  · rw [if_pos d]
    exact pre _ (by omega) (by simpa [F,d] using mem i)
  simpa [F,d] using mem i

omit [Fintype V] in
theorem insertHall {I : Type} [Fintype I] (F : I → Finset V) (slot : Fin m)
    (floorAll : ∀ j, Fintype.card I ≤ (F j).card + (m+1))
    (w : Fin m → I) (unique : Function.Injective w)
    (top : ∀ i, Fintype.card I ≤ (F (w i)).card + liftAfter slot.val i.val)
    (extra : ∃ j, (∀ i, w i ≠ j) ∧ Fintype.card I ≤ (F j).card + (slot.val+1)) :
    ∀ L : Finset I, L.card ≤ (L.biUnion F).card := by
  obtain ⟨j,n,h⟩ := extra
  let v (i : Fin (m+1)) := if p : i.val < (slot.val+1) then w ⟨i.val,by omega⟩
    else if q : i.val = (slot.val+1) then j else w ⟨i.val-1,by omega⟩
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
    simpa [liftAfter,p] using g
  split
  next q => rwa [q]
  have g := top ⟨i.val-1,by omega⟩
  simp only [liftAfter] at g
  split at g <;> omega
set_option maxHeartbeats 1600000 in
theorem rankPay (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + (C.card+1) ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + (C.card+1)))

    (idx : ↥C ≃ Fin C.card) (slot : Fin C.card)
    (twin : TwinTip T (idx.symm slot).val)
    (f : ↥C → V) (fi : Function.Injective f)
    (allowed : ∀ i, f i ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) (f i))
    (pay : ∀ i, k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) (f i) +
      (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card + 1 + liftAfter slot.val (idx i).val) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed i).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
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
    · simpa [G,a,b] using (allowed ⟨j,b⟩).2 i e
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
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + liftAfter slot.val (idx i).val := by
    apply freeLeaf ori tree root C sub (g := g) (fun a ha => by simp [G,ha]) i.property j e
    rw [gf]
    exact pay i
  have hall : ∀ L : Finset (Leaves T), L.card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G)).card := by
    refine insertHall _ slot ?_ (fun i => leaf (idx.symm i))
      (ileaf.comp idx.symm.injective) ?_ ?_
    · intro j
      have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
      obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
      by_cases ci : i ∈ C
      · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (by have := (idx ⟨i,ci⟩).isLt;unfold liftAfter;split <;> omega) _)
      rcases base i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) j e with d|⟨p,d⟩
      · apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
        simpa only [G,dif_neg ci] using d
      apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,p⟩)
      simpa only [G,dif_neg ci] using d
    · intro i
      simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))

    have useTip (i : Fin C.card) (hi : i.val < slot.val+1)
        (double : ∃ p q, T.Adj (idx.symm i).val p ∧ T.Adj (idx.symm i).val q ∧ p ≠ q) :
        ∃ j : Leaves T, (∀ l, leaf (idx.symm l) ≠ j) ∧
          Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card + (slot.val+1) := by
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
      rw [Equiv.apply_symm_apply,liftAfter,if_pos hi] at g
      omega
    exact useTip slot (by omega) twin
  exact ⟨G,ok.1,ok.2,hall⟩

set_option maxHeartbeats 2000000 in
theorem splitPath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : Triple T r s t₀ C a 0 1)

    (tau : ↥C) (et : T.Adj t₀ tau.val) (twin : TwinTip T tau.val)
    (xy : A x y) (yz : A y z)
    (hx : k ≤ deg A x + 3) (hy : k ≤ deg A y + (a+0+1+1) + 2) (hz : k ≤ deg A z + 3)
    (first : Budget A k (a+0+1+1) {x,y,z} x 2)
    (last : Budget A k (a+0+1+1) {x,y,z} z 0) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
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
  have total : C.card = a+0+1 := by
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
      _ = a+0+1 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]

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

  obtain ⟨h,G,ig,wh,rest⟩ := splitSelect (avail A {x,y,z} x k)
    (avail A {x,y,z} z k) (avail A {x,y,z} x k) (by omega : 0 < C.card)
    (fun i hi => by have := last (i+1) (by omega); omega)
    (fun i hi => by have := first (i+2) (by omega); omega)
    (by
      intro i j v a b
      obtain ⟨d,n,_,p⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨d,n,(mem_filter.mp b).2.2.1,p⟩)
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥C = C.card by simp)
  let idx := e.trans (Equiv.swap (e tau) h)
  have eh : idx tau = h := by simp [idx]
  have use (i : ↥C) :
      G (idx i) ∈ avail A {x,y,z} (if i=tau then z else x) k (liftAfter h.val (idx i).val+1) := by
    split
    next d => subst i;simpa [eh,liftAfter] using wh
    next d =>
      have l := rest (idx i) (fun eq => d (idx.injective (eq.trans eh.symm)))
      unfold liftAfter
      split_ifs at * <;> first | assumption | omega
  have par (i : ↥C) (p) (ep : T.Adj p i.val) :
      g p = if i=tau then z else x := by
    split
    next d => subst i;rw [uniq _ _ _ ep et,gt]
    next d =>
      rcases all _ i.property with a|b|c
      · rw [uniq _ _ _ ep a,gr]
      · have v := card_pos.mpr (show (C.filter (T.Adj s)).Nonempty from
          ⟨i.val,mem_filter.mpr ⟨i.property,b⟩⟩)
        rw [shape.mid] at v
        omega
      have pair := card_eq_one.mp shape.last
      obtain ⟨w,hw⟩ := pair
      have f (j : ↥C) (e : T.Adj t₀ j.val) : j.val = w := by
        have h : j.val ∈ C.filter (T.Adj t₀) := mem_filter.mpr ⟨j.property,e⟩
        rwa [hw,mem_singleton] at h
      exact (d (Subtype.ext ((f i c).trans (f tau et).symm))).elim
  refine rankPay ori hk tree root C shape.sub ?_ g ?_ ?_ ?_ idx h ?_
    (fun i => G (idx i)) (ig.comp idx.injective) ?_ ?_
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
    · right; exact ⟨⟨_,shape.rs⟩,by rw [gs];omega⟩
    left; rw [gt];omega

  · rwa [← eh,Equiv.symm_apply_apply]
  · intro i
    rw [core]
    obtain ⟨_,n,a,_⟩ := mem_filter.mp (use i)
    exact ⟨n,fun p b => by rw [par i p b];exact a⟩
  intro i
  rw [core,count]
  have pr := (mem_filter.mp (use i)).2.2.2
  unfold price at pr
  omega

theorem expandTwinTerminal (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 0 1) (ha : 0 < a) (tau : ↥C) (et : T.Adj t₀ tau.val) (two : TwinTip T tau.val) :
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

  let I := univ.filter fun u => A i u ∧ A u l ∧ k ≤ deg A u + (a+0+1+1) + 2
  obtain ⟨u,hu,lo⟩ := exists_min_image I (deg A)
    ⟨j,mem_filter.mpr ⟨mem_univ _,ij,jl,by omega⟩⟩
  obtain ⟨_,iu,ul,du⟩ := mem_filter.mp hu
  have mn (p) (e : A i p) (g : A p l) (h : k ≤ deg A p + (a+0+1+1) + 2) :=
    lo p (mem_filter.mpr ⟨mem_univ _,e,g,h⟩)
  have last := swapLast ori ord hi hl il ul
  have first := swapBudget ori (ord.2 _ hi) (z:=l) (u:=u) mn
  apply fail

  apply splitPath ori hk tree root shape tau et two iu ul di du dl _ last
  intro q hq
  have := first q hq
  split at this <;> omega

def SingleArm (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k) :=
  ∃ s t C a, Triple T r s t C a 0 1 ∧ 3 ≤ a ∧ ¬EndLeaf T r t ∧
    (∀ i ∈ C, ¬ TwinTip T i) ∧ ShortcutGap A k (a+0+1) ∧ Narrow A k (a+0+1)

theorem narrowArm (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (thin : ThinArm A T r)
    (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    SingleArm A T r := by
  obtain ⟨s,t,C,a,shape,ha,ends,small,g,n⟩ := thin
  refine ⟨s,t,C,a,shape,ha,ends,?_,g,n⟩
  intro i hi two
  rcases shape.cover i hi with e|e|e
  · exact small i hi e two
  · have h := card_pos.mpr (show (C.filter (T.Adj s)).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,e⟩⟩)
    rw [shape.mid] at h
    omega
  exact fail (expandTwinTerminal ori hk chi tree root shape (by omega) ⟨i,hi⟩ e two)

def SingleResidual : Prop :=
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
      (4 ≤ (centres T).card ∨ SingleArm A T r) → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

theorem single_iff :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ SingleResidual := by
  rw [arm_iff]
  constructor
  · intro h k hk V inst A ori chi T tree r root n p br c tall tail
    apply h k hk V A ori chi T tree r root n p br c tall
    rcases tail with big|⟨s,t,C,a,b,d,e,f,g,j⟩
    · exact .inl big
    exact .inr ⟨s,t,C,a,b,d,e,fun i h _ => f i h,g,j⟩
  intro h k hk V inst A ori chi T tree r root n p br c tall tail
  by_contra fail
  exact fail (h k hk V A ori chi T tree r root n p br c tall
    (tail.imp_right fun t => narrowArm ori hk chi tree root t fail))

omit [Fintype V] in
theorem suffixTests {J : Type} [Fintype J] (F : J → Finset V)
    (leaf : Fin m → J) (inj : Function.Injective leaf)
    (same : ∀ j l, j ∉ Set.range leaf → l ∉ Set.range leaf → F j = F l)
    (weak : ∀ j, Fintype.card J ≤ (F (leaf j)).card + j.val + 1) :
    (∀ S : Finset J, S.card ≤ (S.biUnion F).card) ↔
    ∀ i ≤ m, let S := univ \ ((univ.filter fun j : Fin m => j.val < i).image leaf)
             S.card ≤ (S.biUnion F).card := by
  constructor
  · exact fun h i _ => h _
  intro test S
  by_contra bad
  let T := univ.filter fun j => leaf j ∈ S
  by_cases live : T.Nonempty
  case neg =>
    apply bad
    have sub : S ⊆ univ \ ((univ.filter fun j : Fin m => j.val < m).image leaf) := by
      intro v hv
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rintro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact live ⟨j,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    by_cases eq : S = univ \ ((univ.filter fun j : Fin m => j.val < m).image leaf)
    · rw [eq];exact test m le_rfl
    by_cases pos : S.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp pos]
    obtain ⟨i,hi⟩ := pos
    apply (card_le_card sub).trans
    apply (test m le_rfl).trans
    apply card_le_card
    intro v hv
    obtain ⟨j,hj,g⟩ := mem_biUnion.mp hv
    have out (b : J) (h : b ∈ univ \ ((univ.filter fun j : Fin m => j.val < m).image leaf)) :
        b ∉ Set.range leaf := by
      rintro ⟨a,rfl⟩
      exact (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a.isLt⟩))
    rw [same _ _ (out _ hj) (out _ (sub hi))] at g
    exact mem_biUnion.mpr ⟨i,hi,g⟩
  obtain ⟨i,hi,lo⟩ := T.exists_min_image Fin.val live
  let P := (univ.filter fun j : Fin m => j.val < i.val).image leaf
  have sub : S ⊆ univ \ P := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hj).2.not_ge (lo j (mem_filter.mpr ⟨mem_univ _,hv⟩))
  have ps : P.card = i.val := by
    let U := univ.filter fun j : Fin m => j.val < i.val
    have im : U.image Fin.val = range i.val := by
      ext n
      constructor
      · intro e
        obtain ⟨j,hj,rfl⟩ := mem_image.mp e
        exact mem_range.mpr (mem_filter.mp hj).2
      intro e
      have h := mem_range.mp e
      exact mem_image.mpr ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    change (U.image leaf).card = _
    rw [card_image_of_injective _ inj,← card_image_of_injective U Fin.val_injective,im,card_range]
  have bound := card_le_card (show F (leaf i) ⊆ S.biUnion F from
    fun _ h => mem_biUnion.mpr ⟨_,(mem_filter.mp hi).2,h⟩)
  have eq : S = univ \ P := by
    apply eq_of_subset_of_card_le sub
    have := card_sdiff_add_card_eq_card (subset_univ P)
    rw [card_univ] at this
    have := weak i
    omega
  rw [eq] at bad
  exact bad (test i.val (by omega))

omit [Fintype V] in
theorem rigidSuffix {L i : ℕ} (N : Fin m → Finset V) (v : Fin m → V)
    (ori : ∀ j l, v l ∈ N j → v j ∉ N l)
    (F : Finset V) (size : F.card+i+1 = L)
    (weak : ∀ j, L+m ≤ (N j).card+j.val+2)
    (inside : ∀ j : Fin m, i ≤ j.val → N j ⊆ F ∪ univ.image v) :
    ∀ j : Fin m, i ≤ j.val → N j = F ∪ ((univ.filter fun l : Fin m =>
      l.val < i ∨ j.val < l.val).image v) ∧ (N j).card+j.val+2 = L+m := by
  intro j
  induction j using WellFounded.induction (measure (fun l : Fin m => l.val)).wf with
  | h j ih =>
    intro ge
    let T := univ.filter fun l : Fin m => l.val < i ∨ j.val < l.val
    have sub : N j ⊆ F ∪ T.image v := by
      intro w hw
      rcases mem_union.mp (inside _ ge hw) with g|g
      · exact mem_union_left _ g
      obtain ⟨l,_,rfl⟩ := mem_image.mp g
      refine mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
      by_contra! fail
      rcases fail.2.eq_or_lt with eq|lt
      · have := Fin.ext eq
        subst l
        exact ori j j hw hw
      apply ori _ _ hw
      rw [(ih l lt fail.1).1]
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,.inr lt⟩))
    have count : T.card ≤ i+(m-1-j.val) := by
      have est := card_le_card_of_injOn (s:=T) (t:=range i ∪ (range (m-1-j.val)).image (·+i))
        (fun b => if b.val < i then b.val else b.val-(j.val+1)+i)
        (by
          intro b hb
          have := (mem_filter.mp hb).2
          dsimp
          split
          next h => exact mem_union_left _ (mem_range.mpr h)
          exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega))))
        (by
          intro a ha b hb eq
          have := (mem_filter.mp ha).2
          have := (mem_filter.mp hb).2
          dsimp at eq
          split_ifs at eq <;> omega)
      apply (est.trans (card_union_le _ _)).trans
      exact (Nat.add_le_add le_rfl card_image_le).trans (by simp)
    have ub := card_union_le F (T.image v)
    have ub' : (T.image v).card ≤ T.card := card_image_le
    have := weak j
    have := card_le_card sub
    have eq : N j = F ∪ T.image v := eq_of_subset_of_card_le sub (by omega)
    exact ⟨eq,by omega⟩


omit [Fintype V] in
theorem terminalTest {D : Type} (F : D → Finset V) (w : V) (E : Finset V) (b : ℕ) :
    (∀ S : Finset D, ∀ P : Finset (Fin b),
      S.card + P.card ≤ ((S.biUnion F).erase w ∪ (P.biUnion fun _ => E)).card) ↔
    ∀ S : Finset D, S.card ≤ ((S.biUnion F).erase w).card ∧
      S.card + b ≤ ((S.biUnion F).erase w ∪ E).card := by
  constructor
  · intro h S
    have a := h S ∅
    simp at a
    refine ⟨a,?_⟩
    have d := h S univ
    rw [card_univ,Fintype.card_fin] at d
    apply d.trans
    apply card_le_card
    apply union_subset_union (Subset.refl _)
    intro v g
    obtain ⟨_,_,hv⟩ := mem_biUnion.mp g
    exact hv
  intro h S P
  by_cases l : P.Nonempty
  · have sub : E ⊆ P.biUnion fun _ => E :=
      fun _ e => mem_biUnion.mpr ⟨l.choose,l.choose_spec,e⟩
    have le := card_le_univ P
    rw [Fintype.card_fin] at le
    exact (Nat.add_le_add_left le _).trans
      ((h S).2.trans (card_le_card (union_subset_union (Subset.refl _) sub)))
  simpa [not_nonempty_iff_eq_empty.mp l] using (h S).1

omit [Fintype V] in
theorem tightJoin {D : Type} (F : D → Finset V)
    (hall : ∀ S : Finset D, S.card ≤ (S.biUnion F).card)
    {P Q : Finset D} (p : (P.biUnion F).card = P.card)
    (q : (Q.biUnion F).card = Q.card) :
    ((P ∪ Q).biUnion F).card = (P ∪ Q).card := by
  apply le_antisymm _ (hall _)
  rw [union_biUnion]
  have sub : (P ∩ Q).biUnion F ⊆ P.biUnion F ∩ Q.biUnion F := by
    intro v hv
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
    obtain ⟨hp,hq⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,hp,h⟩,mem_biUnion.mpr ⟨_,hq,h⟩⟩
  have := (hall _).trans (card_le_card sub)
  have := card_union_add_card_inter P Q
  have := card_union_add_card_inter (P.biUnion F) (Q.biUnion F)
  omega


variable {P : Finset V} {u : V}

theorem touchBudget (ori : ∀ x y, A x y → ¬ A y x)
    (h : Stock A P x k 3 m) (low : ∀ w, A x w → A w z →
      k ≤ deg A w + m + 2 → deg A u ≤ deg A w) :
    ∀ q ≤ m, q ≤ ((avail A {x,u,z} x k q).filter fun v =>
      price A {x,u,z} k v + 1 < q ∨ (A v u ∧ (A v z ∨ k ≤ deg A u + m + 1))).card + (if A x z then 2 else 1) := by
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
  let F := (avail A {x,u,z} x k q).filter fun v =>
    price A {x,u,z} k v + 1 < q ∨ (A v u ∧ (A v z ∨ k ≤ deg A u + m + 1))
  have goes (w) (e : A x w) (cost : k ≤ deg A w + 2 + q)
      (more : k ≤ deg A w + 1 + q ∨ k ≤ deg A u + 1 + q)
      (p : w ∈ avail A {x,u,z} x k q) : w ∈ F := by
    apply mem_filter.mpr
    refine ⟨p,?_⟩
    have g (c : ¬ A w u ∨ ¬ A w z) : deg A w ≤ freeDeg A {x,u,z} w + 1 := by
      have no := ori _ _ e
      rcases c with l|l
      · have t := spentBound (A:=A) (Z:=∅) (W:={x,u,z}) (v:=w) (D:={z})
          (by simp only [mem_insert,mem_singleton];grind)
        simpa [freeDeg,deg] using t
      have t := spentBound (A:=A) (Z:=∅) (W:={x,u,z}) (v:=w) (D:={u})
        (by simp only [mem_insert,mem_singleton];grind)
      simpa [freeDeg,deg] using t
    by_cases c : A w u
    · by_cases l : A w z
      · exact .inr ⟨c,.inl l⟩
      have := g (.inr l)
      by_cases du : k ≤ deg A u + m + 1
      · exact .inr ⟨c,.inr du⟩
      left
      unfold price
      omega
    left
    by_cases l : A w z
    · have := low w e l (by omega)
      have := g (.inl c)
      unfold price
      omega
    have r : deg A w ≤ freeDeg A {x,u,z} w := by
      apply card_le_card
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      have := ori _ _ e
      exact mem_filter.mpr ⟨a,by simp only [mem_insert,mem_singleton];grind,b⟩
    unfold price
    omega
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
      apply mem_union_left
      apply goes w e (by omega) (by omega)
      exact (payExit ori e wu wz q (by omega) (.inl (by omega)))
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
    apply goes w e (by omega) (by omega)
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


def ArmBase (A : V → V → Prop) (k m : ℕ) (x y u z : V) (h : Fin m) (v : Fin m → V) :=
  A x y ∧ A y z ∧ A x z ∧ A x u ∧ A u z ∧
  k ≤ deg A x + 3 ∧ k ≤ deg A y + 3 ∧ k ≤ deg A z + 3 ∧ k ≤ deg A u + m + 3 ∧
  Budget A k (k-m-3) {x,u,z} z 0 ∧ Function.Injective v ∧
  (∀ j, v j ∉ ({x,u,z} : Finset V)) ∧ A z (v h) ∧ (∀ j, j ≠ h → A x (v j)) ∧
  ∀ j : Fin m, price A {x,u,z} k (v j) ≤ j.val ∨
    (h < j ∧ price A {x,u,z} k (v j) ≤ j.val+1 ∧
      A (v j) u ∧ (A (v j) z ∨ k ≤ deg A u + m + 2))

theorem armBaseOfFailure (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : Triple T r s t₀ C a 0 1) (ha : 0 < a)
    (fail : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    ∃ x y u z h v, ArmBase A k (a+0+1) x y u z h v := by
  have := (tripleSize tree root shape).1
  have := internalStrict tree
  let m := a+0+1
  obtain ⟨S,f,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=k-3) (by decide) (by omega) (by omega)
  have small : Ordered A S f k 3 (a+0+1) :=
    ⟨ord.1,fun i hi => ⟨(ord.2 i hi).1,fun j hj => (ord.2 i hi).2 j (by omega)⟩⟩
  have up := forcedOrder ori small ha (by decide : 0 < 1)
    (fun h => fail (payTriple ori hk tree root shape h))
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,zw⟩ := pathFour bad
  have xlt := (up x hx y hy z hz xy yz).trans (up y hy z hz w hw yz zw)
  have xz : A x z := by
    by_contra n
    exact fail (payRelaxed ori hk tree root shape (swapRoute ori small hx hy hz xy yz
      xlt (by decide) (by omega) (fun e => (n e).elim)))
  have dx := totalDegree (ord.2 _ hx)
  have dy := totalDegree (ord.2 _ hy)
  have dz := totalDegree (ord.2 _ hz)
  let I := univ.filter fun u => A x u ∧ A u z ∧ k ≤ deg A u + (m+1) + 2
  obtain ⟨u,hu,lo⟩ := exists_min_image I (deg A)
    ⟨y,mem_filter.mpr ⟨mem_univ _,xy,yz,by omega⟩⟩
  obtain ⟨_,xu,uz,du⟩ := mem_filter.mp hu
  have mn (p) (e : A x p) (g : A p z) (h : k ≤ deg A p + (m+1) + 2) :=
    lo p (mem_filter.mpr ⟨mem_univ _,e,g,h⟩)
  have last := swapLast ori ord hx hz xlt uz
  have stock : Stock A (beforeSet S f x) x k 3 (m+1) :=
    ⟨(ord.2 x hx).1,fun i hi => (ord.2 x hx).2 i (by omega)⟩
  have first := touchBudget ori stock mn
  let X := avail A {x,u,z} x k
  let W := avail A {x,u,z} z k
  let Y (q : ℕ) := (X q).filter fun b => price A {x,u,z} k b + 1 < q ∨
    (A b u ∧ (A b z ∨ k ≤ deg A u + (m+1) + 1))
  obtain ⟨h,v,inj,term,other⟩ := splitSelect X W Y (by omega : 0 < m)
    (fun i hi => by have := last (i+1) (by omega);unfold W;omega)
    (fun i hi => by
      have d := first (i+2) (by omega)
      rw [if_pos xz] at d
      change i+2 ≤ (Y (i+2)).card + 2 at d
      omega)
    (by
      intro i j b g l
      obtain ⟨d,n,_,p⟩ := mem_filter.mp g
      exact mem_filter.mpr ⟨d,n,(mem_filter.mp (mem_filter.mp l).1).2.2.1,p⟩)
  have pk (j : Fin m) : v j ∉ ({x,u,z} : Finset V) ∧ (j ≠ h → A x (v j)) ∧
      (price A {x,u,z} k (v j) ≤ j.val ∨
        (h < j ∧ price A {x,u,z} k (v j) ≤ j.val+1 ∧
          A (v j) u ∧ (A (v j) z ∨ k ≤ deg A u + m + 2))) := by
    by_cases d : j = h
    · subst j
      obtain ⟨_,n,_,p⟩ := mem_filter.mp term
      exact ⟨n,by simp,.inl (by omega)⟩
    specialize other j d
    split at other
    · obtain ⟨_,n,e,p⟩ := mem_filter.mp other
      exact ⟨n,fun _ => e,.inl (by omega)⟩
    obtain ⟨g,l⟩ := mem_filter.mp other
    obtain ⟨_,n,e,p⟩ := mem_filter.mp g
    refine ⟨n,fun _ => e,?_⟩
    rcases l with a|a
    · exact .inl (by omega)
    exact .inr ⟨by omega,by omega,a⟩
  exact ⟨x,y,u,z,h,v,xy,yz,xz,xu,uz,dx,dy,dz,du,fun q hq => last q (by omega),
    inj,fun j => (pk j).1,(mem_filter.mp term).2.2.1,fun j => (pk j).2.1,fun j => (pk j).2.2⟩


def FourResidual : Prop :=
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
      4 ≤ (centres T).card → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

def ArmRepair : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ r, (∀ v, Relation.ReflTransGen T.Adj r v) →
    ∀ s t C a, Triple T r s t C a 0 1 → 3 ≤ a → ¬EndLeaf T r t →
      (∀ i ∈ C, ¬ TwinTip T i) →
      ∀ x y u z h v, ArmBase A k (a+0+1) x y u z h v →
        OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

theorem four_of_repair (repair : ArmRepair) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ FourResidual := by
  rw [single_iff]
  constructor
  · intro h k hk V inst A ori chi T tree r root n p br c tall big
    exact h k hk V A ori chi T tree r root n p br c tall (.inl big)
  intro h k hk V inst A ori chi T tree r root n p br c tall tail
  rcases tail with big|⟨s,t,C,a,b,d,e,f,_,_⟩
  · exact h k hk V A ori chi T tree r root n p br c tall big
  by_contra fail
  obtain ⟨x,y,u,z,j,v,g⟩ := armBaseOfFailure ori hk chi tree root b (by omega) fail
  exact fail (repair k hk V A ori T tree r root s t C a b d e f x y u z j v g)

end OutwardFan

/- Burr P6 DM by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See repairArm and four_iff. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

noncomputable def exits (A : V → V → Prop) (I : Finset V) (x : V) :=
  univ.filter fun p => p ∉ I ∧ A x p

def Covers (A : V → V → Prop) (I : Finset V) (u : V) (v : Fin m → V) (L : ℕ) :=
  ∀ (F : Finset V) (S : Finset (Fin m)) (q : ℕ), q+m ≤ L →
    (0 < q → exits A I u ⊆ F) → (∀ j ∈ S, exits A I (v j) ⊆ F) → S.card + q ≤ F.card

def Placement (A : V → V → Prop) (x u z : V) (h : Fin m) (v : Fin m → V)
    (I : Finset V) :=
  A x u ∧ A u z ∧ A z (v h) ∧ (∀ j, j ≠ h → A x (v j)) ∧
  Function.Injective v ∧ (∀ j, v j ∉ ({x,u,z} : Finset V)) ∧
  x ∈ I ∧ u ∈ I ∧ z ∈ I ∧ ∀ j, v j ∈ I

set_option maxHeartbeats 2000000 in
theorem coverCore (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (idx : ↥C ≃ Fin m) (unit : ∀ i ∈ C, ¬ TwinTip T i)
    (mid : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val → g i = u)
    (inside : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, g i ∈ I)
    (iv : ∀ j, v j ∈ I) (injv : Function.Injective v)
    (okv : ∀ i, v (idx i) ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) (v (idx i)))
    (size : Fintype.card (Leaves T) = L)
    (pay : Covers A I u v L) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let f (i : ↥C) := v (idx i)
  have fi : Function.Injective f := injv.comp idx.injective
  have allowed : ∀ i, f i ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) (f i) := okv
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed i).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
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
    · simpa [G,a,b] using (allowed ⟨j,b⟩).2 i e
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
  let b (j : Fin m) := leaf (idx.symm j)
  have ib : Function.Injective b := ileaf.comp idx.symm.injective
  have safe : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image G ⊆ I := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    by_cases c : i ∈ C
    · rw [gf ⟨i,c⟩];exact iv _
    simpa [G,c] using inside i (mem_sdiff.mpr ⟨hi,c⟩)
  refine ⟨G,ok.1,ok.2,?_⟩
  intro D
  let F := D.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G)
  let S := univ.filter fun j => b j ∈ D
  let R := D \ univ.image b
  have part : D = S.image b ∪ R := by
    ext j
    simp only [S,R,mem_union,mem_image,mem_sdiff,mem_filter,mem_univ]
    grind
  have p : D.card ≤ S.card + R.card := by
    apply le_trans (b:= (S.image b ∪ R).card) (le_of_eq (congrArg _ part))
    exact (card_union_le _ _).trans (by rw [card_image_of_injective _ ib])
  have incl {i} (j : Leaves T) (dj : j ∈ D) (e : T.Adj i j.val) : exits A I (G i) ⊆ F := by
    intro w hw
    obtain ⟨a,n,l⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨j,dj,mem_filter.mpr ⟨a,fun h => n (safe h),
      fun p hp => by rw [((parents tree root).2 _ _ _ hp e)];exact l⟩⟩
  apply p.trans
  apply pay F S R.card
  · have le := card_le_card (show R ⊆ (univ.image b)ᶜ from
      fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
    rw [card_compl,card_image_of_injective _ ib,card_univ,Fintype.card_fin,size] at le
    have t := card_le_univ (univ.image b)
    rw [card_image_of_injective _ ib,card_univ,Fintype.card_fin,size] at t
    omega
  · intro pos
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨dj,nj⟩ := mem_sdiff.mp hj
    have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
    have c : i ∉ C := by
      intro c
      let t : ↥C := ⟨i,c⟩
      have eq : leaf t = j := Subtype.ext (by
        by_contra ne
        exact unit i c ⟨_,_,edge t,e,ne⟩)
      apply nj
      exact mem_image.mpr ⟨idx t,mem_univ _,by simp [b,eq]⟩
    rw [← mid i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,c⟩) j e]
    simpa [G,c] using incl j dj e
  intro j hj
  have t := incl _ (mem_filter.mp hj).2 (edge (idx.symm j))
  rw [gf] at t
  simpa [f] using t

set_option maxHeartbeats 2000000 in
theorem payPlacement (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {C : Finset (Fin k)} (shape : Triple T r s t₀ C a 0 1)
    (endpoints : ¬EndLeaf T r t₀) (unit : ∀ i ∈ C, ¬ TwinTip T i)
    (n : m = a+0+1) (pl : Placement A x y z h v I)
    (pay : Covers A I y v (k-m-3)) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨xy,yz,zh,xj,injv,out,hx,hy,hz,iv⟩ := pl
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (C.filter (T.Adj t₀)).card by rw [shape.last];decide)
  let tau : ↥C := ⟨j,(mem_filter.mp hj).1⟩
  have et : T.Adj t₀ tau.val := (mem_filter.mp hj).2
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
  have total : C.card = a+0+1 := by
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
      _ = a+0+1 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]

  have xn : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have zn : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  have xz : x ≠ z := by rintro rfl;exact ori _ _ xy yz
  let g (i : Fin k) := if i=r then x else if i=s then y else z
  have gr : g r = x := by simp [g]
  have gs : g s = y := by simp [g,rs.symm]
  have gt : g t₀ = z := by simp [g,rt.symm,st.symm]
  have core : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = {x,y,z} := by
    rw [shape.core];simp [gr,gs,gt]
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥C = m by simp [total,n])
  let idx := e.trans (Equiv.swap (e tau) h)
  have eh : idx tau = h := by simp [idx]
  have par (i : ↥C) (p) (ep : T.Adj p i.val) :
      g p = if i=tau then z else x := by
    split
    next d => subst i;rw [uniq _ _ _ ep et,gt]
    next d =>
      rcases all _ i.property with a|b|c
      · rw [uniq _ _ _ ep a,gr]
      · have v := card_pos.mpr (show (C.filter (T.Adj s)).Nonempty from
          ⟨i.val,mem_filter.mpr ⟨i.property,b⟩⟩)
        rw [shape.mid] at v
        omega
      have pair := card_eq_one.mp shape.last
      obtain ⟨w,hw⟩ := pair
      have f (j : ↥C) (e : T.Adj t₀ j.val) : j.val = w := by
        have h : j.val ∈ C.filter (T.Adj t₀) := mem_filter.mpr ⟨j.property,e⟩
        rwa [hw,mem_singleton] at h
      exact (d (Subtype.ext ((f i c).trans (f tau et).symm))).elim
  refine coverCore hk tree root C shape.sub ?_ g ?_ ?_ idx unit ?_ ?_ iv injv ?_ ?_ pay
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
  · intro i hi l el
    rw [shape.core] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (endpoints ⟨l,.inl el⟩).elim
    · exact gs
    exact (endpoints ⟨l,.inr el⟩).elim
  · rw [shape.core]
    simp only [mem_insert,mem_singleton]
    grind
  · intro i
    rw [core]
    refine ⟨out _,?_⟩
    intro p hp
    rw [par i p hp]
    split
    next e => rw [e,eh];exact zh
    next e => exact xj _ (fun l => e (idx.injective (l.trans eh.symm)))
  unfold Leaves
  rw [Fintype.card_coe,card_compl,Fintype.card_fin,(tripleSize tree root shape).1]
  omega
end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

omit [Fintype V] in
theorem prefixSize (i : Fin m) :
    (univ.filter fun j : Fin m => j.val < i.val).card = i.val := by
  let U := univ.filter fun j : Fin m => j.val < i.val
  have im : U.image Fin.val = range i.val := by
    ext n
    constructor
    · intro e
      obtain ⟨j,hj,rfl⟩ := mem_image.mp e
      exact mem_range.mpr (mem_filter.mp hj).2
    intro e
    have h := mem_range.mp e
    exact mem_image.mpr ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  exact (card_image_of_injective U Fin.val_injective).symm.trans ((congrArg Finset.card im).trans (card_range _))

theorem cutPoint {F : ℕ} {S : Finset (Fin m)}
    (live : S.Nonempty) (bad : F+m < S.card + L)
    (low : ∀ j ∈ S, L ≤ F+j.val+1) :
    ∃ i : Fin m, L = F+i.val+1 ∧ S.card+i.val=m ∧ ∀ j, j ∈ S ↔ i.val ≤ j.val := by
  obtain ⟨i,hi,mn⟩ := S.exists_min_image Fin.val live
  let P := univ.filter fun j : Fin m => j.val < i.val
  have sub : S ⊆ Pᶜ := fun j hj => mem_compl.mpr fun d =>
    (mem_filter.mp d).2.not_ge (mn j hj)
  have c : Pᶜ.card = m-i.val := by rw [card_compl,prefixSize,Fintype.card_fin]
  have := card_le_card sub
  have := low _ hi
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨i,by omega,by omega,fun j => by simp [eq,P]⟩

theorem coverRank (base : L ≤ freeDeg A I u + m ∨ L ≤ m)
    (tip : ∀ j : Fin m, L ≤ freeDeg A I (v j) + j.val) : Covers A I u v L := by
  intro F S q room mid row
  by_contra! bad
  by_cases live : S.Nonempty
  · obtain ⟨i,l,_,all⟩ := cutPoint live (by omega : F.card+m < S.card+L) (by
      intro j hj
      have a : freeDeg A I (v j) ≤ F.card := card_le_card (row j hj)
      have := tip j
      omega)
    have a : freeDeg A I (v i) ≤ F.card := card_le_card (row i ((all i).mpr le_rfl))
    have := tip i
    omega
  rw [not_nonempty_iff_eq_empty.mp live,card_empty] at bad
  have a : freeDeg A I u ≤ F.card := card_le_card (mid (by omega))
  omega

noncomputable def armSet (x u z : V) (v : Fin m → V) : Finset V :=
  insert x (insert u (insert z (univ.image v)))

omit [Fintype V] in
theorem armSetSize : (armSet x u z v).card ≤ m+3 := by
  have c : (univ.image v).card ≤ m := by simpa using
    (card_image_le (s:=univ) (f:=v))
  unfold armSet
  have := card_insert_le z (univ.image v)
  have := card_insert_le u (insert z (univ.image v))
  have := card_insert_le x (insert u (insert z (univ.image v)))
  omega

theorem lossSet {w : V} (D : Finset (Fin m))
    (miss : ∀ j ∈ D, ¬ A w (v j)) :
    freeDeg A {x,u,z} w + D.card ≤ freeDeg A (armSet x u z v) w + m := by
  have r := spentBound (A:=A) (Z:={x,u,z}) (W:=armSet x u z v) (v:=w) (D:=Dᶜ.image v) (by
    intro t ht no e
    simp only [armSet,mem_insert,mem_image,mem_univ,true_and] at ht
    simp only [mem_insert,mem_singleton] at no
    obtain ⟨j,rfl⟩ : ∃ j, v j = t := by tauto
    exact mem_image_of_mem _ (mem_compl.mpr (fun d => miss _ d e)))
  have c : (Dᶜ.image v).card ≤ Dᶜ.card := card_image_le
  rw [card_compl,Fintype.card_fin] at c
  have := card_le_univ D
  rw [Fintype.card_fin] at this
  omega

theorem midLoss (ori : ∀ x y, A x y → ¬ A y x) (xu : A x u)
    (D : Finset (Fin m)) (miss : ∀ j ∈ D, ¬ A u (v j)) :
    deg A u + D.card ≤ freeDeg A (armSet x u z v) u + m + 1 := by
  have b := spentBound (A:=A) (Z:=∅) (W:={x,u,z}) (v:=u) (D:={z}) (by
    have := ori _ _ xu
    have a : ¬ A u u := fun e => ori u u e e
    simp only [mem_insert,mem_singleton];grind)
  have g : deg A u ≤ freeDeg A {x,u,z} u + 1 := by simpa [freeDeg,deg] using b
  have := lossSet (x:=x) (u:=u) (z:=z) D miss
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def Restored (A : V → V → Prop) (x : V) (m L : ℕ) :=
  ∃ (u z : V) (h : Fin m) (v : Fin m → V) (I : Finset V),
    Placement A x u z h v I ∧ Covers A I u v L

structure ArmRows (A : V → V → Prop) (x u z : V) (h : Fin m) (v : Fin m → V)
    (L : ℕ) : Prop where
  ori : ∀ a b, A a b → ¬ A b a
  xu : A x u
  xz : A x z
  uz : A u z
  zw : A z (v h)
  root : ∀ j, j ≠ h → A x (v j)
  sep : ∀ i j, v i = v j → i = j
  out : ∀ j, v j ≠ x ∧ v j ≠ u ∧ v j ≠ z
  size : m ≤ L
  dz : L+m ≤ deg A z
  du : L ≤ deg A u
  last : Budget A (L+m+3) L {x,u,z} z 0
  cost : ∀ j, L+m ≤ freeDeg A {x,u,z} (v j) + j.val + 1 ∨
    (h < j ∧ L+m ≤ freeDeg A {x,u,z} (v j) + j.val + 2 ∧
       A (v j) u ∧ (A (v j) z ∨ L+1 ≤ deg A u))

variable (rws : ArmRows A x u z h v L)
include rws
theorem ArmRows.distinct : x ≠ u ∧ x ≠ z ∧ u ≠ z := by
  have n (a b : V) (e : A a b) : a ≠ b := by rintro rfl;exact rws.ori _ _ e e
  exact ⟨n _ _ rws.xu,n _ _ rws.xz,n _ _ rws.uz⟩

theorem ArmRows.high {b : Fin m → V} :
    L ≤ freeDeg A (armSet x u z b) z := by
  have d := rws.distinct
  have t := demotedRoom (I:=armSet x u z b) rws.ori
    (by simp [armSet]) (by simp [armSet]) (by simp [armSet])
    rws.xz rws.uz d.1 (k:=L+m+3) (by have := rws.dz;omega)
  have := armSetSize (x:=x) (u:=u) (z:=z) (v:=b)
  omega

theorem ArmRows.fresh (G : Finset V) (a : ℕ) (ha : a ≤ L)
    (bound : ((univ.image v ∪ G) ∩ avail A {x,u,z} z (L+m+3) a).card < a) :
    ∃ p, p ∉ univ.image v ∧ p ∉ G ∧ p ∉ ({x,u,z} : Finset V) ∧
      A z p ∧ L+m ≤ freeDeg A {x,u,z} p+a := by
  have g := rws.last a ha
  obtain ⟨p,hp,ext⟩ := not_subset.mp (show ¬ avail A {x,u,z} z (L+m+3) a ⊆ univ.image v ∪ G
    from fun s => by rw [inter_eq_right.mpr s] at bound;omega)
  obtain ⟨_,n,e,c⟩ := mem_filter.mp hp
  unfold price at c
  simp only [mem_union,not_or] at ext
  exact ⟨p,ext.1,ext.2,n,e,by omega⟩

theorem ArmRows.row {b : Fin m → V} (j : Fin m) (eq : b j = v j)
    (hi : L+m ≤ freeDeg A {x,u,z} (v j)+j.val+1 ∨
      ∃ l, l ≠ j ∧ ¬ A (v j) (b l)) :
    L ≤ freeDeg A (armSet x u z b) (v j) + j.val := by
  have n : ¬ A (v j) (b j) := by rw [eq];exact fun e => rws.ori _ _ e e
  rcases hi with p|⟨l,d,g⟩
  · have t := lossSet (x:=x) (u:=u) (z:=z) (v:=b) (A:=A) (w:=v j) {j}
      (by simpa using n)
    rw [card_singleton] at t
    omega
  have t := lossSet (x:=x) (u:=u) (z:=z) (v:=b) (A:=A) (w:=v j) {l,j}
    (by simp only [mem_insert,mem_singleton];grind)
  rw [card_pair d] at t
  rcases rws.cost j with p|⟨_,p,_⟩ <;> omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable (rws : ArmRows A x u z h v L)
include rws
set_option maxHeartbeats 3000000 in
theorem spareCover {midpoint : V} {i : Fin m} (last : i.val+1=m) (early : h < i) (sm : L=m)
    (dom : ∀ j, j ≠ i → A (v i) (v j))
    {b : Fin m → V} (same : ∀ j, j ≠ h → b j = v j)
    (one : 1 ≤ freeDeg A (armSet x u z b) (v i))
    {D : V} (alt : D=u ∨ D=b h) (bonus : ∀ T : Finset (Fin m), (∀ j ∈ T, h < j ∧ j < i ∧ A (v j) D) →
      T.card + 2 ≤ freeDeg A (armSet x u z b) D) :
    Covers A (armSet x u z b) midpoint (Function.update v h D) L := by
  intro F S q room _ rows
  have row (j : Fin m) (hj : j ∈ S) (n : j ≠ h) :
      freeDeg A (armSet x u z b) (v j) ≤ F.card := by
    have t := rows j hj
    rw [Function.update_of_ne n] at t
    exact card_le_card t
  have base (j) (hj : j ∈ S) (n : j ≠ h) : m ≤ F.card + j.val := by
    have := row j hj n
    by_cases l : j=i
    · subst j;omega
    have := rws.row j (same j n) (.inr ⟨i,Ne.symm l,by
      rw [same i (by omega)];exact rws.ori _ _ (dom j l)⟩)
    omega
  by_contra! bad
  have hs : h ∈ S := by
    by_contra no
    have live := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨j,e,_,p⟩ := cutPoint live (by omega : F.card+m < S.card+m)
      (fun j hj => by have := base j hj (by grind);omega)
    have := base j ((p j).mpr le_rfl) (by grind)
    omega
  have le : freeDeg A (armSet x u z b) D ≤ F.card := by
    have t := rows h hs
    rw [Function.update_self] at t
    exact card_le_card t
  have bl := bonus ∅ (by simp)
  rw [card_empty] at bl
  have cs := card_erase_of_mem hs
  obtain ⟨j,sz,_,all⟩ := cutPoint (card_pos.mp (show 0 < (S.erase h).card by omega))
    (by omega : F.card+m < (S.erase h).card+(m+1))
    (by
      intro j hj
      obtain ⟨n,g⟩ := mem_erase.mp hj
      have := base j g n
      omega)
  have hj : h.val < j.val := by have := all h;simp at this;omega
  let P (l : Fin m) := univ.filter fun a : Fin m => a.val < l.val
  have force (l : Fin m) : j.val ≤ l.val → l < i →
      A (v l) u ∧ A (v l) (b h) ∧ ∀ t, l.val < t.val → t < i → A (v l) (v t) := by
    induction l using WellFounded.induction (measure (fun a : Fin m => a.val)).wf with
    | h l ih =>
      intro jl li
      have cap := row l (mem_erase.mp ((all l).mpr jl)).2 (by omega)
      let E := insert i (insert l (P l \ P j))
      have cnt : E.card + j.val = l.val + 2 := by
        have g := card_sdiff_add_card_eq_card (show P j ⊆ P l from fun t ht =>
          mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ht).2 jl⟩)
        unfold P at g
        rw [prefixSize,prefixSize] at g
        unfold E
        rw [card_insert_of_notMem (by simp [P];omega),
          card_insert_of_notMem (by simp [P])]
        unfold P
        omega
      have miss : ∀ t ∈ E, ¬ A (v l) (b t) := by
        intro t ht
        simp only [E,P,mem_insert,mem_sdiff,mem_filter,mem_univ,true_and,not_lt] at ht
        rw [same t (by rcases ht with e|e|e <;> omega)]
        rcases ht with rfl|rfl|⟨lt,lo⟩
        · exact rws.ori _ _ (dom _ (by omega))
        · exact fun a => rws.ori _ _ a a
        exact rws.ori _ _ ((ih t lt lo (by omega)).2.2 l lt li)
      have g := lossSet (x:=x) (u:=u) (z:=z) E miss
      have c := rws.cost l
      have tight : L+m ≤ freeDeg A {x,u,z} (v l) + l.val + 2 := by rcases c with p|p <;> omega
      have hit (t) (n : t ∉ E) : A (v l) (b t) := by
        by_contra no
        have p := lossSet (x:=x) (u:=u) (z:=z) (A:=A) (v:=b) (w:=v l)
          (insert t E) (by intro a ha;rcases mem_insert.mp ha with rfl|ha;exact no;exact miss a ha)
        rw [card_insert_of_notMem n] at p
        omega
      refine ⟨c.resolve_left (by omega) |>.2.2.1,hit h (by simp [E,P];omega),?_⟩
      intro t lt ti
      rw [← same t (by omega)]
      exact hit t (by simp [E,P];omega)
  have count := card_sdiff_add_card_eq_card (show P j ⊆ P i from fun t ht =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ht).2 (by omega)⟩)
  have paid (t) (ht : t ∈ P i \ P j) : h < t ∧ t < i ∧ A (v t) u ∧ A (v t) (b h) := by
    simp [P] at ht
    have := force t (by omega) (by omega)
    exact ⟨by omega,by omega,this.1,this.2.1⟩
  have est := bonus (P i \ P j) (by intro t ht;obtain ⟨a,b,c,d⟩ := paid t ht;grind)
  unfold P at est
  unfold P at count
  rw [prefixSize,prefixSize] at count
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable (rws : ArmRows A x u z h v L)
include rws
set_option maxHeartbeats 3000000 in
theorem spareMove (sm : L=m) {i : Fin m} (last : i.val+1=m) (early : h < i)
    (dom : ∀ j, j ≠ i → A (v i) (v j)) (vu : A (v i) u)
    (du : m+1 ≤ deg A u) (no : ¬ A z (v i)) :
    Restored A x m L := by
  have dx := rws.distinct
  have out := rws.out
  have sep := rws.sep
  have xv := rws.root
  have ne : i ≠ h := by omega
  have size : ((univ.image v ∪ ∅) ∩ avail A {x,u,z} z (L+m+3) m).card < m := by
    rw [union_empty]
    have b := card_lt_card (show univ.image v ∩ avail A {x,u,z} z (L+m+3) m ⊂ univ.image v from
      ⟨inter_subset_left,fun sub => no (mem_filter.mp (mem_inter.mp
        (sub (mem_image_of_mem v (mem_univ i)))).2).2.2.1⟩)
    rw [card_image_of_injective _ (show Function.Injective v from fun _ _ => sep _ _),
      card_univ,Fintype.card_fin] at b
    exact b
  obtain ⟨p,np,_,po,zp,high⟩ := rws.fresh ∅ m (by omega) size
  have pv (j) : p ≠ v j := fun e => np (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  let b := Function.update v h p
  have eq : b h = p := by simp [b]
  have same (j) (n : j ≠ h) : b j = v j := Function.update_of_ne n _ _
  have one : 1 ≤ freeDeg A (armSet x u z b) (v i) := by
    apply card_pos.mpr
    refine ⟨v h,mem_filter.mpr ⟨mem_univ _,?_,dom _ early.ne⟩⟩
    simp only [armSet,mem_insert,mem_image,mem_univ,true_and]
    grind
  have good : ∀ j, b j ∉ ({x,u,z} : Finset V) := by
    simp only [mem_insert,mem_singleton] at *
    grind
  have inj : Function.Injective b := by intro l t;grind
  have pi : p ∈ armSet x u z b := by rw [← eq];simp [armSet]
  have ins (j) : v j ∈ armSet x u z b ∨ j=h := by
    by_cases n : j=h
    · exact .inr n
    left;rw [← same j n];simp [armSet]
  have cost (j) (n : j ≠ h) : L ≤ freeDeg A (armSet x u z b) (v j) + j.val := by
    by_cases a : j=i
    · subst j;omega
    exact rws.row j (same j n) (.inr ⟨i,Ne.symm a,by rw [same i ne];exact rws.ori _ _ (dom _ a)⟩)
  by_cases hit : A p (v i)
  case neg =>
    refine ⟨u,z,h,b,armSet x u z b,⟨rws.xu,rws.uz,by rwa [eq],
      fun j n => by rw [same j n];exact xv j n,inj,good,by simp [armSet],
      by simp [armSet],by simp [armSet],by simp [armSet]⟩,?_⟩
    apply spareCover rws last early sm dom (b:=b) same one (.inr eq.symm)
    intro T t
    have ni : i ∉ T := fun d => (lt_irrefl i) (t i d).2.1
    have nh : h ∉ T := fun d => (lt_irrefl h) (t h d).1
    have loss := lossSet (x:=x) (u:=u) (z:=z) (v:=b) (A:=A) (w:=p)
      (insert h (insert i T)) (by
        intro j hj
        rcases mem_insert.mp hj with rfl|e
        · rw [eq];exact fun a => rws.ori _ _ a a
        rcases mem_insert.mp e with rfl|e
        · rwa [same _ ne]
        rw [same _ (by grind)]
        exact rws.ori _ _ (t j e).2.2)
    rw [card_insert_of_notMem (by simp [early.ne,nh]),card_insert_of_notMem ni] at loss
    omega
  simp only [mem_insert,mem_singleton] at po
  have mu : u ∈ armSet x u z b := by simp [armSet]
  have mz : z ∈ armSet x u z b := by simp [armSet]
  by_cases up : A u p
  · refine ⟨u,p,i,Function.update v h z,armSet x u z b,?_,?_⟩
    · refine ⟨rws.xu,up,by rwa [Function.update_of_ne ne],?_,?_,?_,
        by simp [armSet],by simp [armSet],pi,?_⟩
      all_goals simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
      all_goals have := rws.xz;grind
    apply coverRank (.inr (by omega))
    intro j
    by_cases n : j=h
    · subst j;rw [Function.update_self];exact (rws.high (b:=b)).trans (by omega)
    rw [Function.update_of_ne n];exact cost _ n
  refine ⟨z,p,i,Function.update v h u,armSet x u z b,?_,?_⟩
  · refine ⟨rws.xz,zp,by rwa [Function.update_of_ne ne],?_,?_,?_,
      by simp [armSet],by simp [armSet],pi,?_⟩
    all_goals simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
    all_goals have := rws.xu;grind
  apply spareCover rws last early sm dom (b:=b) same one (.inl rfl)
  intro T t
  have ni : i ∉ T := fun d => (lt_irrefl i) (t i d).2.1
  have nh : h ∉ T := fun d => (lt_irrefl h) (t h d).1
  have loss := midLoss (z:=z) (v:=b) rws.ori rws.xu (insert h (insert i T)) (by
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · rwa [eq]
    rcases mem_insert.mp e with rfl|e
    · rw [same _ ne];exact rws.ori _ _ vu
    rw [same _ (by grind)]
    exact rws.ori _ _ (t j e).2.2)
  rw [card_insert_of_notMem (by simp [early.ne,nh]),card_insert_of_notMem ni] at loss
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable (rws : ArmRows A x u z h v L)
include rws
set_option maxHeartbeats 3000000 in
theorem middleMove (bad : freeDeg A (armSet x u z v) u + m < L)
    (backup : y=u ∨ ∃ j, v j=y) (yz : A y z) (dy : L+m ≤ deg A y) :
    Restored A x m L := by
  have dx := rws.distinct
  have out := rws.out
  have sep := rws.sep
  have xv := rws.root
  have du := rws.du
  have reach (j) : A u (v j) := by
    by_contra n
    have g := midLoss (z:=z) (v:=v) rws.ori rws.xu {j} (by simpa using n)
    rw [card_singleton] at g
    omega
  obtain ⟨l,rfl⟩ : ∃ l, v l = y := by
    rcases backup with e|d
    · subst y
      have g := midLoss (z:=z) (v:=v) rws.ori rws.xu ∅ (by simp)
      rw [card_empty] at g
      have := h.isLt
      omega
    exact d
  have lh : l ≠ h := by rintro rfl;exact rws.ori _ _ yz rws.zw
  let G := exits A (armSet x u z v) u
  have f : G.card + m < L := bad
  obtain ⟨p,np,ng,po,zp,high⟩ := rws.fresh G L le_rfl (by
    apply lt_of_le_of_lt (card_le_card inter_subset_left)
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [card_image_of_injective _ (show Function.Injective v from fun _ _ => sep _ _),
      card_univ,Fintype.card_fin]
    omega)
  have pv (j) : p ≠ v j := fun e => np (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  have no : ¬ A u p := fun e => ng (mem_filter.mpr ⟨mem_univ _,by
    simp only [armSet,mem_insert,mem_singleton] at *
    tauto,e⟩)
  let b := Function.update v h p
  have eq : b h = p := by simp [b]
  have same (j) (n : j ≠ h) : b j = v j := Function.update_of_ne n _ _
  let J := armSet x u z b
  have mu : u ∈ J := by simp [J,armSet]
  have mx : x ∈ J := by simp [J,armSet]
  have mz : z ∈ J := by simp [J,armSet]
  have mp : p ∈ J := by rw [← eq];simp [J,armSet]
  have ins (j) : v j ∈ J ∨ j=h := by
    by_cases n : j=h
    · exact .inr n
    left;rw [← same j n];simp [J,armSet]
  have hu : L ≤ freeDeg A J u + m := by
    have loss := midLoss (z:=z) (v:=b) rws.ori rws.xu {h} (by simpa [eq] using no)
    rw [card_singleton] at loss
    unfold J;omega
  have hy : L ≤ freeDeg A J (v l) := by
    have g := demotedRoom (k:=L+m+3) rws.ori mx ((ins l).resolve_right lh) mu
      (xv _ lh) (reach _) dx.1 (by omega)
    have t : J.card ≤ m+3 := armSetSize
    omega
  have hp : 1 ≤ freeDeg A J p := by
    have g := lossSet (x:=x) (u:=u) (z:=z) (v:=b) (w:=p) (A:=A) {h}
      (by simp [eq];exact fun e => rws.ori _ _ e e)
    rw [card_singleton] at g
    unfold J;omega
  have cost (j) (n : j ≠ h) : L ≤ freeDeg A J (v j) + j.val :=
    rws.row j (same j n) (.inl ((rws.cost j).resolve_right
      (fun g => rws.ori _ _ (reach _) g.2.2.1)))
  have xu := rws.xu
  have xz := rws.xz
  simp only [mem_insert,mem_singleton] at po
  by_cases rotate : L=m+1 ∧ ∃ j, j ≠ h ∧ A p (v j)
  · obtain ⟨small,j,ne,arc⟩ := rotate
    refine ⟨z,p,j,Function.update v h u,J,?_,?_⟩
    · refine ⟨xz,zp,by rwa [Function.update_of_ne ne],?_,?_,?_,mx,mz,mp,?_⟩
      all_goals simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
      all_goals grind
    intro F S q room mid rows
    by_contra! fail
    have c := card_le_univ S
    rw [Fintype.card_fin] at c
    have q0 : q=0 := by
      by_contra n
      have le : freeDeg A J z ≤ F.card := card_le_card (mid (by omega))
      have t : L ≤ freeDeg A J z := rws.high
      omega
    by_cases live : (S.erase h).Nonempty
    · obtain ⟨i,sz,_,all⟩ := cutPoint live (L:=L) (F:=F.card)
        (by by_cases n : h ∈ S
            · rw [card_erase_of_mem n];omega
            rw [erase_eq_of_notMem n];omega)
        (by
          intro t ht
          obtain ⟨a,d⟩ := mem_erase.mp ht
          have g := rows t d
          rw [Function.update_of_ne a] at g
          have le : freeDeg A J (v t) ≤ F.card := card_le_card g
          have := cost t a
          omega)
      obtain ⟨a,d⟩ := mem_erase.mp ((all i).mpr le_rfl)
      have g := rows i d
      rw [Function.update_of_ne a] at g
      have le : freeDeg A J (v i) ≤ F.card := card_le_card g
      have := cost i a
      omega
    have e := not_nonempty_iff_eq_empty.mp live
    have eh : h ∈ S := by by_contra n;rw [erase_eq_of_notMem n] at e;rw [e,card_empty] at fail;omega
    have g := rows h eh
    rw [Function.update_self] at g
    have le : freeDeg A J u ≤ F.card := card_le_card g
    have t := card_erase_of_mem eh
    rw [e,card_empty] at t
    omega
  let a := Function.update b l u
  have al : a l = u := by simp [a]
  have ah : a h = p := by simp [a,lh.symm,eq]
  have ar (j) (n : j ≠ h) (n' : j ≠ l) : a j = v j := by
    simp [a,n',same _ n]
  refine ⟨v l,z,h,a,J,?_,?_⟩
  · refine ⟨xv _ lh,yz,by rwa [ah],?_,?_,?_,mx,(ins l).resolve_right lh,mz,?_⟩
    all_goals try simp only [Function.Injective,mem_insert,mem_singleton]
    all_goals grind
  intro F S q room mid rows
  by_contra! fail
  have c := card_le_univ S
  rw [Fintype.card_fin] at c
  have q0 : q=0 := by
    by_contra n
    have le : freeDeg A J (v l) ≤ F.card := card_le_card (mid (by omega))
    omega
  have pL (d : h ∈ S) : m+2 ≤ L ∧ 1 ≤ F.card := by
    have g := rows h d
    rw [ah] at g
    have le : freeDeg A J p ≤ F.card := card_le_card g
    refine ⟨?_,by omega⟩
    by_contra n
    have loss := lossSet (x:=x) (u:=u) (z:=z) (v:=b) (A:=A) (w:=p) univ (by
      intro t _
      by_cases e : t=h
      · subst t;rw [eq];exact fun e => rws.ori _ _ e e
      rw [same t e]
      exact fun g => rotate ⟨by omega,t,e,g⟩)
    rw [card_univ,Fintype.card_fin] at loss
    unfold J at le
    omega
  have uL (d : l ∈ S) : L ≤ F.card+m := by
    have g := rows l d
    rw [al] at g
    exact hu.trans (Nat.add_le_add_right (show freeDeg A J u ≤ F.card from card_le_card g) _)
  let B := (S.erase h).erase l
  have bound : S.card + m ≤ B.card + L := by
    unfold B
    by_cases e : h ∈ S
    · have := pL e
      by_cases t : l ∈ S.erase h
      · rw [card_erase_of_mem t,card_erase_of_mem e];omega
      rw [erase_eq_of_notMem t,card_erase_of_mem e]
      omega
    rw [erase_eq_of_notMem e]
    by_cases g : l ∈ S
    · rw [card_erase_of_mem g];omega
    rw [erase_eq_of_notMem g];omega
  have live : B.Nonempty := by
    by_contra! emp
    have d : ∀ t ∈ S, t=h ∨ t=l := by
      intro t ht
      by_contra! no
      have : t ∈ B := mem_erase.mpr ⟨no.2,mem_erase.mpr ⟨no.1,ht⟩⟩
      grind
    by_cases e : l ∈ S
    · have := uL e
      have g : B.card = 0 := by simp [emp]
      omega
    have sub : S ⊆ {h} := by intro t ht;rw [mem_singleton];grind
    have := card_le_card sub
    rw [card_singleton] at this
    have a : h ∈ S := by obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < S.card);grind
    have := pL a
    omega
  have small (j) (d : j ∈ B) : L ≤ F.card+j.val := by
    obtain ⟨b,e⟩ := mem_erase.mp d
    obtain ⟨n,t⟩ := mem_erase.mp e
    have g := rows j t
    rw [ar j n b] at g
    have le : freeDeg A J (v j) ≤ F.card := card_le_card g
    have := cost j n
    omega
  obtain ⟨j,a,_,e⟩ := cutPoint live (by omega : F.card+m < B.card+L)
    (fun j g => by have := small j g;omega)
  have := small j ((e j).mpr le_rfl)
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable (rws : ArmRows A x u z h v L)
include rws
set_option maxHeartbeats 5000000 in
theorem recoverTail {i : Fin m} (early : h < i) (vu : A (v i) u)
    (extra : A (v i) z ∨ L+1≤deg A u) (dom : ∀ j, j ≠ i → A (v i) (v j))
    (all : ∀ j : Fin m, i.val≤j.val → A (v j) u ∧ A (v j) (v h))
    (force : A u (v h) ∨ L=m) : Restored A x m L := by
  have dx := rws.distinct
  have out := rws.out
  have sep := rws.sep
  have xv := rws.root
  have mx : x ∈ armSet x u z v := by simp [armSet]
  have mu : u ∈ armSet x u z v := by simp [armSet]
  have mz : z ∈ armSet x u z v := by simp [armSet]
  have ins (j) : v j ∈ armSet x u z v := by simp [armSet]
  have high := rws.high (b:=v)
  have row (j) (n : j ≠ i) := rws.row j (b:=v) rfl
    (.inr ⟨i,Ne.symm n,rws.ori _ _ (dom j n)⟩)
  have := rws.xz
  have := rws.xu
  have := rws.zw
  have du := rws.du
  by_cases uw : A u (v h)
  · refine ⟨v i,u,h,Function.update v i z,armSet x u z v,?_,?_⟩
    · unfold Placement
      simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
      grind
    have t := lossSet (x:=x) (u:=u) (z:=z) (v:=v) (A:=A) (w:=v i) {i}
      (by simp;exact fun e => rws.ori _ _ e e)
    rw [card_singleton] at t
    have bound : L ≤ freeDeg A (armSet x u z v) (v i)+m := by
      rcases rws.cost i with p|⟨_,p,_⟩ <;> omega
    apply coverRank (.inl bound)
    intro j
    by_cases n : j=i
    · subst j;rw [Function.update_self];omega
    rw [Function.update_of_ne n];exact row j n
  have sm := force.resolve_left uw
  have g := midLoss (z:=z) (v:=v) rws.ori rws.xu (univ.filter fun j : Fin m => j.val < i.val)ᶜ
    (by intro j hj;simp at hj;exact rws.ori _ _ (all j hj).1)
  rw [card_compl,prefixSize,Fintype.card_fin] at g
  by_cases more : i.val+1 < m
  · let j : Fin m := ⟨i.val+1,more⟩
    have jv : j.val=i.val+1 := rfl
    have := all j (by omega)
    refine ⟨v i,v j,h,Function.update (Function.update v i z) j u,armSet x u z v,?_,?_⟩
    · unfold Placement
      simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
      grind (splits := 24)
    apply coverRank (.inr sm.le)
    intro l
    by_cases n : l=j
    · subst l;rw [Function.update_self];omega
    rw [Function.update_of_ne n]
    by_cases e : l=i
    · subst l;rw [Function.update_self];omega
    rw [Function.update_of_ne e];exact row l e
  have gu := midLoss (z:=z) (v:=v) rws.ori rws.xu {h,i} (by
    have := rws.ori _ _ vu
    simp only [mem_insert,mem_singleton];grind)
  rw [card_pair early.ne] at gu
  have pay : ∀ j : Fin m, L ≤ freeDeg A (armSet x u z v) (Function.update v i u j)+j.val := by
    intro j
    by_cases n : j=i
    · subst j;rw [Function.update_self];omega
    rw [Function.update_of_ne n];exact row j n
  by_cases iz : A (v i) z
  · refine ⟨v i,z,h,Function.update v i u,armSet x u z v,?_,coverRank (.inr sm.le) pay⟩
    unfold Placement
    simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
    grind
  by_cases zi : A z (v i)
  · have := dom h early.ne
    refine ⟨z,v i,h,Function.update v i u,armSet x u z v,?_,coverRank (.inr sm.le) pay⟩
    unfold Placement
    simp only [Function.Injective,Function.update_apply,mem_insert,mem_singleton]
    grind
  exact spareMove rws sm (by omega) early dom vu (by rw [← sm];exact extra.resolve_left iz) zi

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable (rws : ArmRows A x u z h v L)
include rws
set_option maxHeartbeats 3000000 in
theorem rowsRestore (backup : y=u ∨ ∃ j,v j=y) (yz : A y z) (dy : L+m≤deg A y) :
    Restored A x m L := by
  by_cases b : freeDeg A (armSet x u z v) u + m < L
  · exact middleMove rws b backup yz dy
  by_contra fail
  apply fail
  refine ⟨u,z,h,v,armSet x u z v,⟨rws.xu,rws.uz,rws.zw,rws.root,fun _ _ => rws.sep _ _,
    fun j => by simpa using rws.out j,by simp [armSet],by simp [armSet],by simp [armSet],
    by simp [armSet]⟩,?_⟩
  intro F S q room mid rows
  by_contra! bad
  apply fail
  have mid' (p : 0 < q) : freeDeg A (armSet x u z v) u ≤ F.card := card_le_card (mid p)
  have live : S.Nonempty := card_pos.mp (by by_contra! g;have := mid' (by omega);omega)
  let N (j) := exits A {x,u,z} (v j)
  have weak (j : Fin m) : L+m ≤ (N j).card+j.val+2 := by
    change L+m ≤ freeDeg A {x,u,z} (v j)+j.val+2
    rcases rws.cost j with p|⟨_,p,_⟩ <;> omega
  obtain ⟨i,sz,cnt,tail⟩ := cutPoint live (by omega : F.card+m < S.card+L) (by
    intro j hj
    have e : freeDeg A (armSet x u z v) (v j) ≤ F.card := card_le_card (rows j hj)
    have t := lossSet (x:=x) (u:=u) (z:=z) (v:=v) (A:=A) (w:=v j) {j}
      (by simp;exact fun e => rws.ori _ _ e e)
    rw [card_singleton] at t
    have g : L+m ≤ freeDeg A {x,u,z} (v j)+j.val+2 := weak j
    omega)
  have rig := rigidSuffix N v (fun j l e f => rws.ori _ _ (mem_filter.mp e).2.2
    (mem_filter.mp f).2.2) F sz.symm weak (by
      intro j ge t ht
      by_cases p : t ∈ univ.image v
      · exact mem_union_right _ p
      obtain ⟨_,nt,ed⟩ := mem_filter.mp ht
      exact mem_union_left _ (rows j ((tail j).mpr ge) (mem_filter.mpr
        ⟨mem_univ _,by simp [armSet] at *;tauto,ed⟩)))
  have late (j : Fin m) (ge : i.val ≤ j.val) :
      h < j ∧ A (v j) u ∧ (A (v j) z ∨ L+1 ≤ deg A u) := by
    have eq : freeDeg A {x,u,z} (v j)+j.val+2 = L+m := (rig _ ge).2
    rcases rws.cost j with p|⟨e,_,a,c⟩
    · omega
    exact ⟨e,a,c⟩
  have hit (j l : Fin m) (ge : i.val ≤ j.val) (lt : l.val < i.val ∨ j.val < l.val) :
      A (v j) (v l) := by
    have e : v l ∈ N j := by
      rw [(rig _ ge).1]
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,lt⟩))
    exact (mem_filter.mp e).2.2
  obtain ⟨early,vu,extra⟩ := late i le_rfl
  refine recoverTail rws early vu extra (fun j n => hit i j le_rfl (by omega))
    (fun j ge => ⟨(late j ge).2.1,hit j h ge (.inl early)⟩) ?_
  by_cases uw : A u (v h)
  · exact .inl uw
  right
  have := rws.size
  by_contra ne
  have := mid' (by omega)
  have g := midLoss (z:=z) (v:=v) rws.ori rws.xu
    (insert h (univ.filter fun j : Fin m => j.val < i.val)ᶜ) (by
      intro j hj
      rcases mem_insert.mp hj with rfl|e
      · exact uw
      simp at e
      exact rws.ori _ _ (late j e).2.1)
  rw [card_insert_of_notMem (by simp [early]),card_compl,
    prefixSize,Fintype.card_fin] at g
  have := rws.du
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 3000000 in
theorem installBackup (rws : ArmRows A x u z h v L) (ha : 4 ≤ m)
    (xy : A x y) (yz : A y z) (dy : L+m≤deg A y) : Restored A x m L := by
  by_cases b : y=u ∨ ∃ j, v j=y
  · exact rowsRestore rws b yz dy
  push Not at b
  have ori := rws.ori
  have yx : y ≠ x := by rintro rfl;exact ori _ _ xy xy
  have yn : y ≠ z := by rintro rfl;exact ori _ _ yz yz
  have t : ∃ j : Fin m, 1 ≤ j.val ∧ j ≠ h := by
    by_cases g : h.val=1
    · exact ⟨⟨2,by omega⟩,by simp,by intro e;have := congrArg Fin.val e;simp at this;omega⟩
    exact ⟨⟨1,by omega⟩,by simp,by intro e;have := congrArg Fin.val e;simp at this;omega⟩
  obtain ⟨i,pos,n⟩ := t
  have g := spentBound (A:=A) (Z:=∅) (W:={x,u,z}) (v:=y) (D:={u,z}) (by
    have := ori _ _ xy
    simp only [mem_insert,mem_singleton];grind)
  rw [card_pair rws.distinct.2.2] at g
  have p : deg A y ≤ freeDeg A {x,u,z} y+2 := by simpa [deg,freeDeg] using g
  apply rowsRestore (v:=Function.update v i y) (h:=h) (u:=u) _ 
    (.inr ⟨i,Function.update_self ..⟩) yz dy
  refine ⟨ori,rws.xu,rws.xz,rws.uz,by rw [Function.update_of_ne n.symm];exact rws.zw,
    ?_,?_,?_,rws.size,rws.dz,rws.du,rws.last,?_⟩
  · have := rws.root;simp only [Function.update_apply];grind
  · have := rws.sep;simp only [Function.update_apply];grind
  · have := rws.out;simp only [Function.update_apply];grind
  intro j
  by_cases e : j=i
  · subst j;rw [Function.update_self];left;omega
  rw [Function.update_of_ne e];exact rws.cost _

set_option maxHeartbeats 3000000 in
theorem repairArm : ArmRepair := by
  intro k hk V inst A ori T tree r root s t₀ C a shape ha ends unit x y u z h v base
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
  have total : C.card = a+0+1 := by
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
      _ = a+0+1 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d rt,d st⟩),
          card_union_of_disjoint (d rs),shape.left,shape.mid,shape.last]
  have terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i ci j e ij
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

  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))
  have sz := Fintype.card_le_of_injective leaf ileaf
  rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,
    (tripleSize tree root shape).1,total] at sz
  let m := a+0+1
  let L := k-m-3
  have eq : k = L+m+3 := by unfold L m;omega
  obtain ⟨xy,yz,xz,xu,uz,_,dy,dz,du,last,inj,out,zw,xv,cost⟩ := base
  have rows : ArmRows A x u z h v L := by
    refine ⟨ori,xu,xz,uz,zw,xv,fun _ _ => @inj _ _,fun j => by simpa using out j,
      by unfold L m;omega,by unfold m at *;omega,by omega,?_,?_⟩
    · change Budget A (L+m+3) L _ _ _
      rw [← eq];exact last
    intro j
    specialize cost j
    unfold price at cost
    unfold m at eq
    rcases cost with p|⟨e,p,a',b'⟩
    · left;omega
    right;exact ⟨e,by omega,a',b'.imp_right (fun _ => by omega)⟩
  obtain ⟨p,d,i,f,I,pl,pay⟩ := installBackup rows (by omega) xy yz (by unfold m at eq;omega)
  exact payPlacement ori hk tree root shape ends unit rfl pl pay

theorem four_iff : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ FourResidual := four_of_repair repairArm

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} {A H : V → V → Prop} {f : V → ℕ} {P Q : V → Prop} {x y z : V}

def NoPath (A : V → V → Prop) (f : V → ℕ) :=
  ∀ a b c d, A a b → A b c → A c d → a ≠ d →
    (A d a ∧ f d < f a) ∨ (A d b ∧ f d < f b) ∨ (A c a ∧ f c < f a ∧ f c < f d)

def Turns (H : V → V → Prop) (z : V) :=
  ∀ x y, H x z → H z y → H y x

structure Interior (H : V → V → Prop) (P Q : V → Prop) (f : V → ℕ) : Prop where
  cycle : ∀ a b, H a b → ∃ c, H b c ∧ H c a
  bend : ∀ z, ¬Turns H z →
    (∀ p, H p z → f p < f z) ∧ (∀ q, H z q → f z < f q)
  src : ∀ a b, H a b → P b → f a < f b
  tgt : ∀ a b, H a b → Q a → f a < f b
  link : ∀ a b, H a b → P a → ¬ Q b

set_option maxHeartbeats 2000000 in
theorem noSquare (ori : ∀ x y, A x y → ¬ A y x) (ng : NoPath A f)
    (a b c d : V) (ab : A a b) (bc : A b c) (cd : A c d) (da : A d a) : False := by
  suffices rot : ∀ a b c d, A a b → A b c → A c d → A d a →
      f a ≤ f d → f b ≤ f d → f c ≤ f d → False by
    have := rot a b c d ab bc cd da
    have := rot b c d a bc cd da ab
    have := rot c d a b cd da ab bc
    have := rot d a b c da ab bc cd
    grind
  intro i j l m ij jl lm mi _ _ _
  have ne {p q} (e : A p q) : p ≠ q := by rintro rfl;exact ori _ _ e e
  have := ng i j l m ij jl lm (ne mi).symm
  have := ng j l m i jl lm mi (ne ij).symm
  have := ng l m i j lm mi ij (ne jl).symm
  have := ng l i j m
  have := ne lm
  have : A l i := by grind
  have : A j m := by grind
  grind

def innerArc (A : V → V → Prop) (x y : V) :=
  (∃ p, A p x) ∧ A x y ∧ ∃ q, A y q

def fed (A : V → V → Prop) (x : V) := ∃ s, A s x ∧ ∀ t, ¬ A t s
def drains (A : V → V → Prop) (x : V) := ∃ s, A x s ∧ ∀ t, ¬ A s t

set_option maxHeartbeats 3000000 in
theorem orderedInterior (ori : ∀ x y, A x y → ¬ A y x) (ng : NoPath A f) :
    Interior (innerArc A) (fed A) (drains A) f := by
  have block (a b c d) (ab : A a b) (bc : A b c) (cd : A c d) :
      a = d ∨ (A d b ∧ f d < f b) ∨ (A c a ∧ f c < f a ∧ f c < f d) := by
    by_cases e : a=d
    · exact .inl e
    rcases ng a b c d ab bc cd e with ⟨h,_⟩|h
    · exact (noSquare ori ng a b c d ab bc cd h).elim
    exact .inr h
  have tri (a b c) (ab : A a b) (bc : A b c) (ca : A c a) : innerArc A a b :=
    ⟨⟨c,ca⟩,ab,c,bc⟩
  have cycle (a b) (e : innerArc A a b) : ∃ c, innerArc A b c ∧ innerArc A c a := by
    obtain ⟨⟨p,pa⟩,ab,q,bq⟩ := e
    rcases block p a b q pa ab bq with eq|⟨qa,_⟩|⟨bp,_⟩
    · subst q;exact ⟨p,tri _ _ _ bq pa ab,tri _ _ _ pa ab bq⟩
    · exact ⟨q,tri _ _ _ bq qa ab,tri _ _ _ qa ab bq⟩
    exact ⟨p,tri _ _ _ bp pa ab,tri _ _ _ pa ab bp⟩
  have lo (y z w) (yz : innerArc A y z) (zw : innerArc A z w) (op : ¬ innerArc A w y) :
      f y < f z ∧ f z < f w ∧ (∀ p, A p y → f z < f p) ∧ (∀ q, A w q → f q < f z) := by
    have n : ¬ A w y := fun e => op (tri _ _ _ e yz.2.1 zw.2.1)
    have left (p) (py : A p y) : A z p ∧ f z < f p ∧ f z < f w := by
      have := block _ _ _ _ py yz.2.1 zw.2.1
      grind
    have right (q) (wq : A w q) : A q z ∧ f q < f z := by
      have := block _ _ _ _ yz.2.1 zw.2.1 wq
      grind
    obtain ⟨p,py⟩ := yz.1
    obtain ⟨q,wq⟩ := zw.2.2
    obtain ⟨zp,zp',zw'⟩ := left p py
    obtain ⟨qz,qz'⟩ := right q wq
    have := block _ _ _ _ qz zp py
    exact ⟨by grind,zw',fun i e => (left i e).2.1,fun i e => (right i e).2⟩
  refine ⟨cycle,?_,?_,?_,?_⟩
  · intro z bad
    unfold Turns at bad
    push Not at bad
    obtain ⟨y,w,yz,zw,op⟩ := bad
    have g := lo y z w yz zw op
    constructor
    · intro p pz
      by_cases e : innerArc A w p
      · exact g.2.2.2 p e.2.1
      exact (lo p z w pz zw e).1
    intro q zq
    by_cases e : innerArc A q y
    · exact g.2.2.1 q e.2.1
    exact (lo y z q yz zq e).2.1
  · rintro a b ab ⟨s,sb,no⟩
    obtain ⟨c,bc,ca⟩ := cycle a b ab
    have := block _ _ _ _ sb bc.2.1 ca.2.1
    have := ab.2.1
    have := no c
    clear block cycle tri lo
    have := ca.2.1
    grind
  · rintro a b ab ⟨s,as',no⟩
    obtain ⟨c,bc,ca⟩ := cycle a b ab
    have := block _ _ _ _ bc.2.1 ca.2.1 as'
    have := ab.2.1
    have := no c
    clear block cycle tri lo
    have := bc.2.1
    grind
  rintro a b ab ⟨s,sa,n⟩ ⟨t,bt,o⟩
  have := block _ _ _ _ sa ab.2.1 bt
  grind

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} {A H : V → V → Prop} {f : V → ℕ} {P Q : V → Prop} {x y z : V}

def vacant (H : V → V → Prop) (P Q : V → Prop) (x : V) :=
  (∀ p, H p x → ¬ P p) ∧ (∀ q, H x q → ¬ Q q)

theorem clearCorner (h : Interior H P Q f) (xy : H x y) (yz : H y z) (zx : H z x)
    (a : Turns H x) (b : Turns H y) (c : Turns H z) :
    vacant H P Q x ∨ vacant H P Q y ∨ vacant H P Q z := by
  have left {i j p q} (ti : Turns H i) (tj : Turns H j)
      (ij : H i j) (pi : H p i) (qj : H q j) := tj _ _ qj (ti _ _ pi ij)
  have right {i j p q} (ti : Turns H i) (tj : Turns H j)
      (ij : H i j) (ip : H i p) (jq : H j q) := ti _ _ (tj _ _ ij jq) ip
  have cross {i j l p q} (ti : Turns H i) (tj : Turns H j) (tl : Turns H l)
      (ij : H i j) (jl : H j l) (pi : H p i) (lq : H l q) :=
    tj _ _ (tl _ _ jl lq) (ti _ _ pi ij)
  have dich (i) (e : ¬vacant H P Q i) :
      (∃ p, H p i ∧ P p) ∨ (∃ q, H i q ∧ Q q) := by
    unfold vacant at e
    by_cases g : ∀ p, H p i → ¬P p
    · right;have t : ¬ (∀ q, H i q → ¬ Q q) := fun v => e ⟨g,v⟩;push Not at t;exact t
    left;push Not at g;exact g
  by_contra! fail
  rcases dich x fail.1 with ⟨i,e,u⟩|⟨i,e,u⟩
  · rcases dich z fail.2.2 with ⟨l,g,w⟩|⟨l,g,w⟩
    · rcases dich y fail.2.1 with ⟨j,d,v⟩|⟨j,d,v⟩
      · have := h.src _ _ (left a b xy e d) v
        have := h.src _ _ (left b c yz d g) w
        have := h.src _ _ (left c a zx g e) u
        omega
      exact h.link _ _ (cross c a b zx xy g d) w v
    exact h.link _ _ (cross a b c xy yz e g) u w
  rcases dich y fail.2.1 with ⟨j,d,v⟩|⟨j,d,v⟩
  · exact h.link _ _ (cross b c a yz zx d e) v u
  rcases dich z fail.2.2 with ⟨l,g,w⟩|⟨l,g,w⟩
  · exact h.link _ _ (cross c a b zx xy g d) w v
  have := h.tgt _ _ (right a b xy e d) u
  have := h.tgt _ _ (right b c yz d g) v
  have := h.tgt _ _ (right c a zx g e) w
  omega

def guards (H : V → V → Prop) (P Q : V → Prop) (C : Finset V) :=
  (∀ x, ¬Turns H x → x ∈ C) ∧ (∀ x ∈ C, vacant H P Q x) ∧
  ∀ x ∈ C, ∀ y ∈ C, ¬H x y

theorem firstGuards [Fintype V] (h : Interior H P Q f) :
    ∃ C, guards H P Q C := by
  refine ⟨univ.filter fun z => ¬Turns H z,?_⟩
  simp only [guards,mem_filter,mem_univ,true_and]
  refine ⟨fun _ e => e,?_,?_⟩
  · intro z e
    obtain ⟨lo,hi⟩ := h.bend z e
    constructor
    · intro p pz t
      obtain ⟨q,zq,qp⟩ := h.cycle _ _ pz
      exact (lo p pz).not_ge ((hi q zq).trans (h.src _ _ qp t)).le
    intro q zq t
    obtain ⟨p,qp,pz⟩ := h.cycle _ _ zq
    exact (hi q zq).not_ge ((h.tgt _ _ qp t).trans (lo p pz)).le
  intro x nx y ny xy
  obtain ⟨z,yz,zx⟩ := h.cycle _ _ xy
  have := (h.bend _ nx).1 _ zx
  have := (h.bend _ nx).2 _ xy
  have := (h.bend _ ny).2 _ yz
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} {A H : V → V → Prop} {f : V → ℕ} {P Q : V → Prop} {x y z : V}

set_option maxHeartbeats 3000000 in
theorem interiorColors [Fintype V] (h : Interior H P Q f) (irr : ∀ x, ¬H x x) :
    ∃ g : V → ℕ, (∀ x, g x < 3) ∧ (∀ x y, H x y → g x ≠ g y) ∧
      (∀ x, P x → g x ≠ 0) ∧ (∀ x, Q x → g x ≠ 1) := by
  obtain ⟨D,gd⟩ := firstGuards h
  obtain ⟨C,hC,mx⟩ := exists_max_image (univ.filter (guards H P Q)) Finset.card
    ⟨D,mem_filter.mpr ⟨mem_univ _,gd⟩⟩
  obtain ⟨bend,vac,ind⟩ := (mem_filter.mp hC).2
  have closed (a) (n : a ∉ C) : Turns H a := by by_contra d;exact n (bend _ d)
  let L := fun x => ∃ c ∈ C, H x c
  let R := fun x => ∃ c ∈ C, H c x
  have fromL (x y) (xy : H x y) (e : L y) : R x := by
    obtain ⟨c,hc,yc⟩ := e
    exact ⟨c,hc,closed y (fun g => ind _ g _ hc yc) _ _ xy yc⟩
  have fromR (x y) (xy : H x y) (e : R x) : L y := by
    obtain ⟨c,hc,cx⟩ := e
    exact ⟨c,hc,closed x (fun g => ind _ hc _ g cx) _ _ cx xy⟩
  have dis (x) (a : L x) (b : R x) : False := by
    obtain ⟨c,hc,cx⟩ := b
    obtain ⟨d,hd,dc⟩ := fromL c x cx a
    exact ind _ hd _ hc dc
  have addC (x) (a : ¬L x) (b : ¬R x) (nx : x ∉ C) (v : vacant H P Q x) : False := by
    have inc : guards H P Q (insert x C) := by
      refine ⟨fun z n => mem_insert_of_mem (bend z n),?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|e
        · exact v
        exact vac i e
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|e <;> rcases mem_insert.mp hj with rfl|g
      · exact irr _ ij
      · exact a ⟨_,g,ij⟩
      · exact b ⟨_,e,ij⟩
      exact ind _ e _ g ij
    have := mx _ (mem_filter.mpr ⟨mem_univ _,inc⟩)
    rw [card_insert_of_notMem nx] at this
    omega
  refine ⟨fun a => if L a then 0 else if R a then 1 else 2,?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro x;split_ifs <;> decide
  · intro x y xy eq
    have nl : ¬L y := by
      intro e;have r := fromL _ _ xy e;rw [if_neg (fun t => dis x t r),if_pos r,if_pos e] at eq;contradiction
    have nr : ¬R x := fun e => nl (fromR _ _ xy e)
    simp only [if_neg nl,if_neg nr] at eq
    have l : ¬L x := by intro e;rw [if_pos e] at eq;split at eq <;> contradiction
    have r : ¬R y := by intro e;rw [if_pos e,if_neg l] at eq;contradiction
    obtain ⟨z,yz,zx⟩ := h.cycle _ _ xy
    have a : ¬L z := fun g => r (fromL _ _ yz g)
    have b : ¬R z := fun g => l (fromR _ _ zx g)
    have nx : x ∉ C := fun g => r ⟨x,g,xy⟩
    have ny : y ∉ C := fun g => l ⟨y,g,xy⟩
    have nz : z ∉ C := fun g => nl ⟨z,g,yz⟩
    rcases clearCorner h xy yz zx (closed x nx) (closed y ny) (closed z nz) with v|v|v
    · exact addC x l nr nx v
    · exact addC y nl r ny v
    exact addC z a b nz v
  · intro x px
    have n : ¬L x := by rintro ⟨c,hc,e⟩;exact (vac c hc).1 x e px
    rw [if_neg n];split <;> decide
  intro x qx
  have n : ¬R x := by rintro ⟨c,hc,e⟩;exact (vac c hc).2 x e qx
  rw [if_neg n];split <;> decide

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} {A H : V → V → Prop} {f : V → ℕ} {P Q : V → Prop} {x y z : V}

variable [Fintype V]
theorem paintInterior (ori : ∀ x y, A x y → ¬ A y x) (ng : NoPath A f) :
    Paint A univ 3 := by
  obtain ⟨g,small,proper,left,right⟩ := interiorColors (orderedInterior ori ng)
    (fun x e => ori _ _ e.2.1 e.2.1)
  let p (x) := ∃ a, A a x
  let q (x) := ∃ a, A x a
  refine ⟨fun x => if p x then if q x then g x else 1 else 0,?_,?_⟩
  · intro x _
    dsimp only;split_ifs <;> first | decide | exact small _
  intro x _ y _ e
  have py : p y := ⟨x,e⟩
  have qx : q x := ⟨y,e⟩
  simp only [if_pos py,if_pos qx]
  by_cases a : p x <;> by_cases b : q y
  · simpa only [if_pos a,if_pos b] using (show g x ≠ g y from proper x y ⟨a,e,b⟩)
  · rw [if_pos a,if_neg b]
    exact right x ⟨y,e,fun w h => b ⟨w,h⟩⟩
  · rw [if_neg a,if_pos b]
    exact Ne.symm (left y ⟨x,e,fun w h => a ⟨w,h⟩⟩)
  rw [if_neg a,if_neg b];decide

theorem orderedPathG {B : Finset V} (ori : ∀ x y, A x y → ¬ A y x)
    (inj : Set.InjOn f (B : Set V)) (bad : ¬Paint A B 3) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, A a b ∧ A b c ∧ A c d ∧ a ≠ d ∧
      (A d a → f a < f d) ∧ (A d b → f b < f d) ∧
      (A c a → f a < f c ∨ f d < f c) := by
  let E (x y) := x ∈ B ∧ y ∈ B ∧ A x y
  suffices ¬NoPath E f by
    unfold NoPath at this
    push Not at this
    obtain ⟨a,b,c,d,⟨ha,hb,ab⟩,⟨_,hc,bc⟩,⟨_,hd,cd⟩,n,h,i,j⟩ := this
    have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
    refine ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,n,?_,?_,?_⟩
    · intro e
      exact lt_of_le_of_ne (h ⟨hd,ha,e⟩) (fun t => n (inj ha hd t))
    · intro e
      exact lt_of_le_of_ne (i ⟨hd,hb,e⟩) (fun t => ne e (inj hd hb t.symm))
    intro e
    have ca : f c ≠ f a := fun t => ne e (inj hc ha t)
    have dc : f c ≠ f d := fun t => ne cd (inj hc hd t)
    specialize j ⟨hc,ha,e⟩
    omega
  intro no
  obtain ⟨g,s,t⟩ := paintInterior (fun x y e d => ori x y e.2.2 d.2.2) no
  exact bad ⟨g,fun x _ => s x (mem_univ _),fun x hx y hy e =>
    t x (mem_univ _) y (mem_univ _) ⟨hx,hy,e⟩⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def fourCredit (A : V → V → Prop) (Z : Finset V) (k m : ℕ) (x : V) (δ : ℕ) :=
  ∀ q ≤ m, q ≤ ((exits A Z x).filter fun v => k - (5 + freeDeg A Z v) < q).card + δ

set_option maxHeartbeats 2000000 in
theorem transferFour {P D : Finset V} {p a b c : V} {δ : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (st : Stock A P p k 3 m) (eq : Z = {p,a,b,c}) (cap : D.card ≤ δ)
    (loss : ∀ t ∈ Z, t ∉ P → A p t → t ∈ D) :
    fourCredit A Z k m p δ ∨
    ∃ v ∉ Z, A p v ∧ k ≤ deg A v + m + 2 ∧
      a ∉ P ∧ b ∉ P ∧ c ∉ P ∧ A v a ∧ A v b ∧ A v c := by
  by_cases ok : fourCredit A Z k m p δ
  · exact .inl ok
  right
  unfold fourCredit at ok
  push Not at ok
  obtain ⟨q,hq,bad⟩ := ok
  have hi := st.2 (q-1) (by omega)
  let U := (exits A Z p).filter fun v => k - (5 + freeDeg A Z v) < q
  have miss : ¬ offers A P p k 3 (q-1) ⊆ U ∪ D := by
    intro t
    have := (card_le_card t).trans (card_union_le U D)
    unfold U at this;omega
  obtain ⟨v,hv,n⟩ := not_subset.mp miss
  obtain ⟨_,np,pv,pay⟩ := mem_filter.mp hv
  have out : v ∉ Z := fun e => n (mem_union_right _ (loss v e np pv))
  have le : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  refine ⟨v,out,pv,by omega,?_⟩
  have large (i j : V) (cover : ∀ t ∈ Z, t ∉ P → A v t → t ∈ ({i,j} : Finset V)) :
      False := by
    have spent := spentBound cover
    have cc := card_insert_le i ({j} : Finset V)
    rw [card_singleton] at cc
    exact n (mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,out,pv⟩,by omega⟩))
  have := ori _ _ pv
  have aa := large b c
  have bb := large a c
  have cc := large a b
  rw [eq] at aa bb cc
  simp only [mem_insert,mem_singleton] at aa bb cc
  suffices (a ∉ P ∧ A v a) ∧ (b ∉ P ∧ A v b) ∧ (c ∉ P ∧ A v c) by tauto
  refine ⟨?_,?_,?_⟩
  · by_contra g;apply aa;grind
  · by_contra g;apply bb;grind
  by_contra g;apply cc;grind

def FourBase (A : V → V → Prop) (k m : ℕ) :=
  ∃ a b c d, A a b ∧ A b c ∧ A c d ∧ a ≠ d ∧
    k ≤ deg A a + 3 ∧ k ≤ deg A b + m + 2 ∧ k ≤ deg A c + 3 ∧ k ≤ deg A d + 3 ∧
    fourCredit A {a,b,c,d} k m c 1 ∧ fourCredit A {a,b,c,d} k m d 0

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 3000000 in
theorem externalFour {B : Finset V} {f : V → ℕ} {p v a b : V}
    (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m)
    (hp : p ∈ B) (ha : a ∈ B) (hb : b ∈ B) (pb : p ≠ b)
    (pa' : f p < f a) (pb' : f p < f b)
    (pv : A p v) (va : A v a) (vb : A v b) (ab : A a b)
    (dv : k ≤ deg A v + m + 2) : FourBase A k m := by
  have pa : p ∈ beforeSet B f a := mem_filter.mpr ⟨hp,pa'⟩
  have pp : p ∈ beforeSet B f b := mem_filter.mpr ⟨hp,pb'⟩
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have := ori _ _ va
  have := ori _ _ ab
  have := ori _ _ vb
  refine ⟨p,v,a,b,pv,va,ab,pb,totalDegree (ord.2 _ hp),dv,totalDegree (ord.2 _ ha),
    totalDegree (ord.2 _ hb),?_,?_⟩
  · apply (transferFour (a:=p) (b:=v) (c:=b) (D:={b}) ori (ord.2 _ ha)
      (by ext;simp only [mem_insert,mem_singleton];tauto) (by simp) ?_).resolve_right
    · rintro ⟨_,_,_,_,n,_⟩;exact n pa
    simp only [mem_insert,mem_singleton];grind
  apply (transferFour (a:=p) (b:=v) (c:=a) (D:=∅) ori (ord.2 _ hb)
    (by ext;simp only [mem_insert,mem_singleton];tauto) (by simp) ?_).resolve_right
  · rintro ⟨_,_,_,_,n,_⟩;exact n pp
  simp only [mem_insert,mem_singleton];grind

set_option maxHeartbeats 3000000 in
theorem findFour (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (pos : 0 < m) (room : m+3 ≤ k) : FourBase A k m := by
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (by decide) pos room
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,n,da,db,ca⟩ := orderedPathG ori ord.1 bad
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have up {a b} (ha : a ∈ B) (hb : b ∈ B) (n : a ≠ b) (e : a ∉ beforeSet B f b) :
      f b < f a := by
    have t : f a ≠ f b := fun eq => n (ord.1 ha hb eq)
    exact lt_of_not_ge fun g => e (mem_filter.mpr ⟨ha,lt_of_le_of_ne g t⟩)
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have D : fourCredit A {a,b,c,d} k m d 0 ∨ FourBase A k m := by
    have tr := transferFour (a:=a) (b:=b) (c:=c) (Z:={a,b,c,d}) (δ:=0) (D:=∅)
      ori (ord.2 _ hd) (by ext;simp only [mem_insert,mem_singleton];tauto) (by simp) (by
        have ad (e : A d a) : a ∈ beforeSet B f d := mem_filter.mpr ⟨ha,da e⟩
        have bd (e : A d b) : b ∈ beforeSet B f d := mem_filter.mpr ⟨hb,db e⟩
        have := ori _ _ cd
        simp only [mem_insert,mem_singleton];grind)
    rcases tr with g|⟨v,_,dv,p,na,nb,_,va,vb,_⟩
    · exact .inl g
    have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
    exact .inr (externalFour ori ord hd ha hb bd.symm (up ha hd n na) (up hb hd bd nb)
      dv va vb ab p)
  rcases D with g|g
  · let t := if f d < f c then a else d
    have tr := transferFour (a:=a) (b:=b) (c:=d) (Z:={a,b,c,d}) (δ:=1) (D:={t})
      ori (ord.2 _ hc) (by ext;simp only [mem_insert,mem_singleton];tauto) (by simp) (by
        have := ori _ _ bc
        have ac (e : A c a) : a ∈ beforeSet B f c ∨ f d < f c :=
          (ca e).imp_left (fun l => mem_filter.mpr ⟨ha,l⟩)
        have dc (e : f d < f c) : d ∈ beforeSet B f c := mem_filter.mpr ⟨hd,e⟩
        simp only [mem_insert,mem_singleton,t];grind)
    rcases tr with cc|⟨v,_,cv,p,na,nb,_,va,vb,_⟩
    · have := totalDegree (ord.2 _ hb)
      exact ⟨a,b,c,d,ab,bc,cd,n,totalDegree (ord.2 _ ha),by omega,totalDegree (ord.2 _ hc),
        totalDegree (ord.2 _ hd),cc,g⟩
    have ac : a ≠ c := by rintro rfl;exact ori _ _ ab bc
    exact externalFour ori ord hc ha hb (ne bc).symm (up ha hc ac na) (up hb hc (ne bc) nb)
      cv va vb ab p
  exact g

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

omit [Fintype V] in
theorem oneSlack {I : Type} [Fintype I] (F : I → Finset V) (cost : V → ℕ)
    (sz : Fintype.card I = m)
    (each : ∀ i q, q ≤ m → q ≤ ((F i).filter fun t => cost t < q).card + 1)
    (top : ∃ i, ∀ q ≤ m, q ≤ ((F i).filter fun t => cost t < q).card) :
    ∀ S : Finset I, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun t => cost t < q).card + m := by
  intro S q hq
  have g (i) (hi : i ∈ S) : ((F i).filter fun t => cost t < q).card ≤
      ((S.biUnion F).filter fun t => cost t < q).card :=
    card_le_card (filter_subset_filter _ (fun t ht => mem_biUnion.mpr ⟨i,hi,ht⟩))
  obtain ⟨j,t⟩ := top
  have le := card_le_univ S
  by_cases e : j ∈ S
  · have := g j e;have := t q hq;omega
  have lt := card_lt_card (show S ⊂ univ from ⟨subset_univ S,fun d => e (d (mem_univ j))⟩)
  rw [card_univ] at lt
  by_cases live : S.Nonempty
  · obtain ⟨i,hi⟩ := live
    have := g _ hi;have := each i q hq;omega
  rw [not_nonempty_iff_eq_empty.mp live,card_empty];omega

structure LastPair (T : Digraph (Fin k)) (r s t d : Fin k) (C : Finset (Fin k)) : Prop where
  rs : T.Adj r s
  st : T.Adj s t
  td : T.Adj t d
  sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t,d}
  cover : ∀ i ∈ C, T.Adj t i ∨ T.Adj d i
  last : ∃ i ∈ C, T.Adj d i
  size : 2 ≤ C.card

set_option maxHeartbeats 4000000 in
theorem expandLastPair (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : LastPair T r s t₀ d C) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have td := shape.td
  have oriT := tree.1
  have sep : r ≠ s ∧ r ≠ t₀ ∧ r ≠ d ∧ s ≠ t₀ ∧ s ≠ d ∧ t₀ ≠ d := by
    have := no r
    have := no s
    have := no t₀
    have := oriT _ _ st
    have := oriT _ _ td
    grind
  have H : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 4 := by
    rw [shape.core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have eq := card_sdiff_add_card_eq_card shape.sub
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  have sz := shape.size
  obtain ⟨a,b,c,w,ab,bc,cw,n,da,db,dc,dw,cc,ww⟩ :=
    findFour ori chi (by omega : 0 < C.card) (by omega)
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  let F := fun i : ↥C => exits A Z (if T.Adj d i.val then w else c)
  let cost := fun p => k - (5 + freeDeg A Z p)
  refine (cutsSave ori hk tree root C (card_pos.mp (by omega)) shape.sub ?_ ?_ g ?_ ?_ ?_
    F ?_ cost ?_ ?_).1
  · intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := shape.cover _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  · intro i hi
    exact (shape.cover i hi).elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc
    have := ori _ _ cw
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind
  · intro i hi _ _
    rw [shape.core] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · left;rw [gr];omega
    · right;exact ⟨⟨_,rs⟩,by rw [gs];omega⟩
    · left;rw [gt];omega
    left;rw [gd];omega
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp hp
    refine ⟨out,?_⟩
    intro j ed
    have := shape.cover _ i.property
    change A (if T.Adj d i.val then w else c) p at e
    grind
  · intro i p _
    right;rw [im,H];unfold cost;omega
  apply oneSlack F cost (by simp)
  · intro i q hq
    unfold F
    split
    · exact (ww q hq).trans (Nat.add_le_add_left (by decide : 0 ≤ 1) _)
    exact cc q hq
  obtain ⟨i,hi,di⟩ := shape.last
  refine ⟨⟨i,hi⟩,?_⟩
  simp only [F,if_pos di]
  exact fun q hq => by simpa only [Nat.add_zero] using ww q hq


theorem expandLastOnly (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (rs : T.Adj r s) (st : T.Adj s t₀) (td : T.Adj t₀ d)
    (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t₀,d}) (last : ∀ i ∈ C, T.Adj d i)
    (size : 2 ≤ C.card) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < C.card)
  exact expandLastPair ori hk chi tree root (s:=s) (t₀:=t₀) (d:=d) (C:=C)
    ⟨rs,st,td,sub,core,fun j h => .inr (last _ h),⟨i,hi,last _ hi⟩,size⟩

end OutwardFan

/- Burr P6 DN by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See expandMiddle and expandRootMany. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

omit [Fintype V] in
theorem demandHall {J : Type} [Fintype J] (F : J → Finset V) (E : J → ℕ)
    (low : ∀ j, E j ≤ (F j).card)
    (count : ∀ h, 1 ≤ h → h ≤ Fintype.card J → (univ.filter fun j => E j < h).card < h) :
    ∀ S : Finset J, S.card ≤ (S.biUnion F).card := by
  intro S
  by_contra! bad
  have b := count S.card (by omega) (card_le_univ S)
  apply b.not_ge
  exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
    ((low j).trans (card_le_card (fun t e => mem_biUnion.mpr ⟨j,hj,e⟩))) bad⟩

omit [Fintype V] in
theorem deficitTest {J : Type} [Fintype J] (s : J → ℕ) (h : ℕ) (hh : h < Fintype.card J) :
    (univ.filter fun j => Fintype.card J - s j < Fintype.card J - h).card <
      Fintype.card J - h ↔ h+1 ≤ (univ.filter fun j => s j ≤ h).card := by
  have eq : (univ.filter fun j => Fintype.card J - s j < Fintype.card J - h) =
      (univ.filter fun j => s j ≤ h)ᶜ := by ext j;simp;omega
  rw [eq,card_compl];omega

omit [Fintype V] in
theorem oneWeakHall {J : Type} [Fintype J] (F : J → Finset V)
    (w : Fin m → J) (inj : Function.Injective w)
    (floorTop : ∀ i, Fintype.card J ≤ (F (w i)).card + i.val)
    (D : Finset J) (other : ∀ j, j ∉ D → Fintype.card J ≤ (F j).card + m)
    (few : ∀ j ∈ D, D.card ≤ (F j).card) :
    ∀ S : Finset J, S.card ≤ (S.biUnion F).card := by
  intro S
  by_contra! bad
  have cap (j) (hj : j ∈ S) : (F j).card < S.card :=
    (card_le_card (show F j ⊆ S.biUnion F from fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩)).trans_lt bad
  by_cases sub : S ⊆ D
  · obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < S.card)
    exact (cap j hj).not_ge ((card_le_card sub).trans (few j (sub hj)))
  obtain ⟨j,hj,n⟩ := not_subset.mp sub
  have e := other j n
  have := cap j hj
  let q := Fintype.card J - S.card
  have b := card_le_univ S
  let g (i : Fin (q+1)) := w ⟨i.val,by unfold q at *;omega⟩
  have le := card_le_card_of_injOn g (s:=univ) (t:=Sᶜ)
    (by intro i _;apply mem_compl.mpr;intro h
        have := cap _ h
        have f := floorTop ⟨i.val,by unfold q at *;omega⟩
        change (F (g i)).card < S.card at this
        change Fintype.card J ≤ (F (g i)).card+i.val at f
        unfold q at *;omega)
    (by intro i _ l _ eq;exact Fin.ext (congrArg (@Fin.val m) (inj eq)))
  rw [card_univ,Fintype.card_fin,card_compl] at le
  unfold q at le;omega

def Tickets (A : V → V → Prop) (Z : Finset V) (k m : ℕ) (d q : V) :=
  ∀ (J : Type) [Fintype J], Fintype.card J = m → ∀ j : J,
    ∃ (f : J → V) (p : J ≃ Fin m), Function.Injective f ∧ f j = q ∧
    (∀ i, f i ∉ Z) ∧ (∀ i, i ≠ j → A d (f i)) ∧
    ∀ i, k ≤ freeDeg A (Z ∪ univ.image f) (f i) + (p i).val + m + 4

set_option maxHeartbeats 2000000 in
theorem issue (ori : ∀ x y, A x y → ¬ A y x) {d q : V}
    (dc : fourCredit A Z k m d 0) (out : q ∉ Z)
    (price : k ≤ freeDeg A Z q + 4 + m) : Tickets A Z k m d q := by
  intro J inst sz j
  let F (i : J) := if i=j then ({q} : Finset V) else exits A Z d
  let cost (t) := k-(5+freeDeg A Z t)
  have cuts : ∀ S : Finset J, ∀ l ≤ m, S.card+l ≤
      ((S.biUnion F).filter fun t => cost t < l).card+m := by
    intro S l hl
    have := card_le_univ S
    by_cases e : ∃ i ∈ S, i ≠ j
    · obtain ⟨i,hi,n⟩ := e
      have sub : exits A Z d ⊆ S.biUnion F := fun t ht =>
        mem_biUnion.mpr ⟨i,hi,by simpa [F,n] using ht⟩
      have a := card_le_card (filter_subset_filter (fun t => cost t < l) sub)
      have b : l ≤ ((exits A Z d).filter fun t => cost t < l).card := dc l hl
      omega
    have sub : S ⊆ {j} := by intro i hi;simp;by_contra n;exact e ⟨i,hi,n⟩
    have small := card_le_card sub
    rw [card_singleton] at small
    by_cases g : S.card+l ≤ m
    · omega
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    have eq := mem_singleton.mp (sub hi)
    have good : q ∈ (S.biUnion F).filter fun t => cost t < l :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,by simp [F,eq]⟩,by unfold cost;omega⟩
    have := card_pos.mpr ⟨q,good⟩
    omega
  obtain ⟨f,p,fi,pi,ok⟩ := (jointHall F cost m).mp cuts
  let r (i : J) : Fin m := ⟨p i,(ok i).2.2⟩
  have ri : Function.Injective r := fun _ _ e => pi (congrArg Fin.val e)
  let idx := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ri,by simp [sz]⟩)
  have eq : f j=q := by simpa [F] using (ok j).1
  have oth (i) (n : i ≠ j) : f i ∉ Z ∧ A d (f i) :=
    (mem_filter.mp (show f i ∈ exits A Z d by simpa [F,n] using (ok i).1)).2
  refine ⟨f,idx,fi,eq,?_,fun i n => (oth _ n).2,?_⟩
  · intro i;by_cases n : i=j
    · rwa [n,eq]
    exact (oth _ n).1
  intro i
  have le := spentBound (A:=A) (v:=f i) (Z:=Z) (W:=Z ∪ univ.image f)
    (D:=(univ.erase i).image f) (by
      intro t ht nt e
      obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left nt)
      exact mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,mem_univ _⟩))
  have b := card_image_le (s:=univ.erase i) (f:=f)
  rw [card_erase_of_mem (mem_univ _),card_univ,sz] at b
  have a : k-(5+freeDeg A Z (f i)) ≤ (idx i).val := (ok i).2.1
  have := (idx i).isLt
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

noncomputable def wants (T : Digraph (Fin k)) (i : Fin k) :=
  univ.filter fun j : Leaves T => T.Adj i j.val

def Seat (A : V → V → Prop) (Z : Finset V) (q x : V) (k m : ℕ) :=
  ∀ U : Finset V, U.card ≤ m → q ∈ U → k ≤ freeDeg A (Z ∪ U) x + m + 4 + m

def FlexSeat (A : V → V → Prop) (Z : Finset V) (q x : V) (k m N : ℕ) :=
  Seat A Z q x k m ∨ ∀ U : Finset V, U.card ≤ m → q ∈ U → N ≤ freeDeg A (Z ∪ U) x

structure Spur (T : Digraph (Fin k)) (r s t d : Fin k) (C : Finset (Fin k)) (mid : Bool) : Prop where
  rs : T.Adj r s
  st : T.Adj s t
  td : T.Adj t d
  sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t,d}
  extra : ∃ j : ↥C, T.Adj (if mid then s else r) j.val ∧ ∀ i : ↥C, i ≠ j → T.Adj d i.val
  size : 2 ≤ C.card

def Launch (A : V → V → Prop) (k m S T : ℕ) (mid : Bool) :=
  ∃ a b c d q, A a b ∧ A b c ∧ A c d ∧ a ≠ d ∧ A (if mid then b else a) q ∧
    Tickets A {a,b,c,d} k m d q ∧ Seat A {a,b,c,d} q a k m ∧ Seat A {a,b,c,d} q d k m ∧
    ((FlexSeat A {a,b,c,d} q b k m S ∧ Seat A {a,b,c,d} q c k m) ∨
     (Seat A {a,b,c,d} q b k m ∧ FlexSeat A {a,b,c,d} q c k m T))

set_option maxHeartbeats 5000000 in
theorem spurPay (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} {mid : Bool} (shape : Spur T r s t₀ d C mid)
    (base : Launch A k C.card (wants T s).card (wants T t₀).card mid) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨a,b,c,w,q,ab,bc,cw,n,xq,tick,da,dw,cap⟩ := base
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have td := shape.td
  have oriT := tree.1
  have sep : r ≠ s ∧ r ≠ t₀ ∧ r ≠ d ∧ s ≠ t₀ ∧ s ≠ d ∧ t₀ ≠ d := by
    have := no r
    have := no s
    have := no t₀
    have := oriT _ _ st
    have := oriT _ _ td
    grind
  have H : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 4 := by
    rw [shape.core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have eq := card_sdiff_add_card_eq_card shape.sub
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  have sz := shape.size

  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e

  have sub := shape.sub
  obtain ⟨j,aj,dj⟩ := shape.extra
  have cover (i : ↥C) : T.Adj (if mid then s else r) i.val ∨ T.Adj d i.val := by
    by_cases e : i=j
    · exact .inl (e.symm ▸ aj)
    exact .inr (dj i e)
  have terminal (i) (hi : i ∈ C) (l) (e : T.Adj i l) (hl : l ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : False := by
    have := off _ hi
    by_cases cl : l ∈ C
    · have g := cover ⟨l,cl⟩
      split at g <;> grind
    have mem := mem_sdiff.mpr ⟨hl,cl⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)) := by
    rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc
    have := ori _ _ cw
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  have arcs (i l) (e : T.Adj i l) (hj : l ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : A (g i) (g l) := by
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind

  obtain ⟨f,idx,fi,fj,out,ed,tip⟩ := tick (↥C) (by simp) j
  have allowed (i : ↥C) : f i ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ l, T.Adj l i.val → A (g l) (f i) := by
    rw [im]
    refine ⟨out i,?_⟩
    intro l e
    by_cases eq : i=j
    · subst i;rw [uniq _ _ _ e aj,fj];split <;> grind
    rw [uniq _ _ _ e (dj _ eq),gd];exact ed _ eq
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed i).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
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
    · simpa [G,a,b] using (allowed ⟨j,b⟩).2 i e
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

  let U := univ.image f
  have cu : U.card ≤ C.card := by simpa [U] using (card_image_le (s:=univ) (f:=f))
  have qu : q ∈ U := mem_image.mpr ⟨j,mem_univ _,fj⟩
  have safe : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image G ⊆ Z ∪ U := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    by_cases e : i ∈ C
    · rw [gf ⟨i,e⟩];exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    apply mem_union_left
    rw [← im]
    simp only [G,dif_neg e]
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,e⟩)
  have room (i) (l : Leaves T) (e : T.Adj i l.val) :
      freeDeg A (Z ∪ U) (G i) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G l).card := by
    apply card_le_card
    intro p h
    obtain ⟨_,ext,vp⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _,fun d => ext (safe d),fun a ha => ?_⟩
    rw [uniq _ _ _ ha e];exact vp
  have lc : Fintype.card (Leaves T) = k-C.card-4 := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin];omega
  have top (i : ↥C) (l : Leaves T) (e : T.Adj i.val l.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G l).card + (idx i).val := by
    have h := room _ l e
    rw [gf] at h
    have p : k ≤ freeDeg A (Z ∪ U) (f i) + (idx i).val + C.card + 4 := tip i
    omega
  have ex : ∃ x : Fin k, (x=s ∨ x=t₀) ∧ FlexSeat A Z q (g x) k C.card (wants T x).card ∧
      ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, i ≠ x → Seat A Z q (g i) k C.card := by
    rw [shape.core]
    rcases cap with ⟨l,h⟩|⟨l,h⟩
    · refine ⟨s,.inl rfl,by rwa [gs],?_⟩
      intro i hi ni
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · rwa [gr]
      · contradiction
      · rwa [gt]
      rwa [gd]
    refine ⟨t₀,.inr rfl,by rwa [gt],?_⟩
    intro i hi ni
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rwa [gr]
    · rwa [gs]
    · contradiction
    rwa [gd]
  obtain ⟨x,xst,flex,rest⟩ := ex
  let D := if Seat A Z q (g x) k C.card then ∅ else wants T x
  refine ⟨G,ok.1,ok.2,oneWeakHall _ (fun i => leaf (idx.symm i))
    (ileaf.comp idx.symm.injective) ?_ D ?_ ?_⟩
  · intro i
    simpa only [Equiv.apply_symm_apply] using top _ _ (edge (idx.symm i))
  · intro l nl
    have jr : l.val ≠ r := fun h => mem_compl.mp l.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root l.val).cases_tail.resolve_left jr
    by_cases ci : i ∈ C
    · exact (top ⟨i,ci⟩ l e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    have se : Seat A Z q (g i) k C.card := by
      by_cases ix : i=x
      · subst i;by_contra nn;exact nl (by simp [D,nn,wants,e])
      exact rest i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) ix
    have t := se U cu qu
    have p := room i l e
    have gi : G i = g i := by simp [G,ci]
    rw [gi] at p
    change Fintype.card (Leaves T) ≤ _
    rw [lc]
    omega
  intro l hl
  unfold D at hl ⊢
  split at hl
  · simp at hl
  next noSeat =>
    rw [if_neg noSeat]
    have e := room x l (mem_filter.mp hl).2
    have nx : x ∉ C := by intro h;have := off _ h;grind
    simp only [G,dif_neg nx] at e
    exact (flex.resolve_left noSeat U cu qu).trans e

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {p q a₁ b c d : V} {P D : Finset V} {i j S T' M : ℕ} {mid : Bool}

theorem placeBound (ori : ∀ x y, A x y → ¬ A y x) (Zc : Z.card ≤ 4) (inZ : x ∈ Z)
    (high : k ≤ deg A x + m + 1 ∨ ∃ p ∈ Z, A p x ∧ k ≤ deg A x + m + 2) :
    Seat A Z q x k m := by
  intro U cu _
  have e := outside ori (Z ∪ U) (mem_union_left U inZ) (n:=if k ≤ deg A x+m+1 then 1 else 2)
    (by split
        · exact .inl rfl
        next no =>
          obtain ⟨t,ht,tx,_⟩ := high.resolve_left no
          exact .inr ⟨rfl,t,mem_union_left _ ht,tx⟩)
  have b := card_union_le Z U
  unfold freeDeg
  split at e
  · omega
  next no =>
    obtain ⟨_,_,_,h⟩ := high.resolve_left no
    omega

omit [Fintype V] in
theorem fourSize (a b c d : V) : ({a,b,c,d} : Finset V).card ≤ 4 := by
  have := card_insert_le a ({b,c,d} : Finset V)
  have := card_insert_le b ({c,d} : Finset V)
  have := card_insert_le c ({d} : Finset V)
  rw [card_singleton] at this
  omega

theorem stockOut (st : Stock A P x k 3 M) (lt : i < M)
    (size : D.card ≤ i) (loss : ∀ t ∈ Z, t ∉ P → A x t → t ∈ D) :
    ∃ v ∉ Z, A x v ∧ k ≤ deg A v + 3+i ∧ k ≤ freeDeg A P v + 3+i := by
  have := st.2 i lt
  obtain ⟨v,hv,n⟩ := not_subset.mp (show ¬offers A P x k 3 i ⊆ D from
    fun e => by have := card_le_card e;omega)
  obtain ⟨_,u,e,pay⟩ := mem_filter.mp hv
  have b : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  exact ⟨v,fun t => n (loss _ t u e),e,by omega,pay⟩

theorem charge (ori : ∀ x y, A x y → ¬ A y x) (eq : Z = {x,b,c,d}) (xq : A x q)
    (pay : k ≤ freeDeg A P q + 3+i) :
    k ≤ freeDeg A Z q + 5+i ∨
      (b ∉ P ∧ c ∉ P ∧ d ∉ P ∧ A q b ∧ A q c ∧ A q d) := by
  by_cases h : k ≤ freeDeg A Z q + 5+i
  · exact .inl h
  right
  have force (s t : V) : ¬∀ u ∈ Z, u ∉ P → A q u → u ∈ ({s,t} : Finset V) := by
    intro r
    have := spentBound r
    have p := card_insert_le s ({t} : Finset V)
    rw [card_singleton] at p
    omega
  have := ori _ _ xq
  have aa := force c d
  have bb := force b d
  have cc := force b c
  rw [eq] at aa bb cc
  simp only [mem_insert,mem_singleton] at aa bb cc
  suffices (b ∉ P ∧ A q b) ∧ (c ∉ P ∧ A q c) ∧ (d ∉ P ∧ A q d) by tauto
  refine ⟨?_,?_,?_⟩
  · by_contra g;apply aa;grind
  · by_contra g;apply bb;grind
  by_contra g;apply cc;grind

theorem shortPrice (ori : ∀ x y, A x y → ¬ A y x) (sz : Z.card ≤ 4)
    (hx : x ∈ Z) (e : A x q) (big : k ≤ deg A q + 3) (hm : 2 ≤ m) :
    k ≤ freeDeg A Z q + 4+m := by
  have b := spentBound (A:=A) (v:=q) (Z:=∅) (W:=Z) (D:=Z.erase x) (by
    intro t ht _ qt
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e qt,ht⟩)
  rw [card_erase_of_mem hx] at b
  have le : deg A q ≤ freeDeg A Z q + (Z.card-1) := by simpa [deg,freeDeg] using b
  omega

theorem finalStock (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P d k 3 M)
    (big : m ≤ M) (eq : Z = {d,a₁,b,c}) (past : a₁ ∈ P)
    (loss : ∀ x ∈ Z, A d x → x ∈ P) : fourCredit A Z k m d 0 := by
  have lo : Stock A P d k 3 m := ⟨st.1,fun i hi => st.2 i (by omega)⟩
  apply (transferFour (D:=∅) ori lo eq (by simp) (fun t ht n e => (n (loss _ ht e)).elim)).resolve_right
  rintro ⟨_,_,_,_,no,_⟩;exact no past

theorem quickLaunch (ori : ∀ x y, A x y → ¬ A y x) (hm : 2 ≤ m)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (ne : a₁ ≠ d)
    (ha : k ≤ deg A a₁ + 3) (hb : k ≤ deg A b + m+2) (hc : k ≤ deg A c + m+2)
    (hd : k ≤ deg A d + m+2) (eq : Z = {a₁,b,c,d}) (dc : fourCredit A Z k m d 0)
    (out : q ∉ Z) (e : A (if mid then b else a₁) q)
    (pay : k ≤ freeDeg A Z q + 4+m) : Launch A k m S T' mid := by
  subst Z
  have size := fourSize a₁ b c d
  exact ⟨a₁,b,c,d,q,ab,bc,cd,ne,e,issue ori dc out pay,
    placeBound ori size (by simp) (.inl (by omega)),
    placeBound ori size (by simp) (.inr ⟨c,by simp,cd,hd⟩),
    .inl ⟨.inl (placeBound ori size (by simp) (.inr ⟨a₁,by simp,ab,hb⟩)),
      placeBound ori size (by simp) (.inr ⟨b,by simp,bc,hc⟩)⟩⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

theorem lostThree (ori : ∀ x y, A x y → ¬ A y x)
    (hq : A x q) (eq : Z = {x,b,c,d}) (pay : k ≤ deg A q + 3+M) :
    k ≤ freeDeg A Z q + 6+M := by
  have t := spentBound (A:=A) (Z:=∅) (W:=Z) (v:=q) (D:={b,c,d}) (by
    have := ori _ _ hq
    rw [eq];simp only [mem_insert,mem_singleton];grind)
  have a := card_insert_le b ({c,d} : Finset V)
  have h := card_insert_le c ({d} : Finset V)
  rw [card_singleton] at h
  have g : deg A q ≤ freeDeg A Z q + ({b,c,d} : Finset V).card := by simpa [deg,freeDeg] using t
  omega

set_option maxHeartbeats 4000000 in
theorem pivotLast (ori : ∀ x y, A x y → ¬ A y x) (hm : 2 ≤ m) (big : m ≤ M)
    (ord : Ordered A B f k 3 M)
    (ha : a₁ ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (n : a₁ ≠ d)
    (da : A d a₁ → f a₁ < f d) (db : A d b → f b < f d)
    (no : ¬fourCredit A {a₁,b,c,d} k m d 0) : Launch A k m S R mid := by
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have st : Stock A (beforeSet B f d) d k 3 m :=
    ⟨(ord.2 d hd).1,fun i hi => (ord.2 d hd).2 i (by omega)⟩
  have loss : ∀ t ∈ ({a₁,b,c,d} : Finset V), t ∉ beforeSet B f d → A d t → t ∈ (∅ : Finset V) := by
    have ad (e : A d a₁) : a₁ ∈ beforeSet B f d := mem_filter.mpr ⟨ha,da e⟩
    have bd (e : A d b) : b ∈ beforeSet B f d := mem_filter.mpr ⟨hb,db e⟩
    have := ori _ _ cd
    simp only [mem_insert,mem_singleton];grind
  obtain ⟨v,out,dv,dv',na,nb,_,va,vb,vc⟩ := (transferFour (a:=a₁) (b:=b) (c:=c)
    (δ:=0) ori st (by ext;simp only [mem_insert,mem_singleton];tauto)
    (by simp) loss).resolve_left no
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have lo : d ∈ beforeSet B f b := mem_filter.mpr ⟨hd,lt_of_not_ge fun e =>
    nb (mem_filter.mpr ⟨hb,lt_of_le_of_ne e (fun t => bd (ord.1 hb hd t))⟩)⟩
  have g (l : V) (lb : A l b) : fourCredit A {d,l,a₁,b} k m b 0 := by
    apply finalStock ori (ord.2 _ hb) big (a₁:=d) (b:=l) (c:=a₁)
      (by ext;simp only [mem_insert,mem_singleton];tauto) lo
    have := ori _ _ ab
    have := ori _ _ lb
    simp only [mem_insert,mem_singleton];grind
  have dd := totalDegree st
  have dh := totalDegree (ord.2 _ ha)
  have bh := totalDegree (ord.2 _ hb)
  have ch := totalDegree (ord.2 _ hc)
  have ac : a₁ ≠ c := by rintro rfl;exact ori _ _ ab bc
  simp only [mem_insert,mem_singleton] at out
  cases mid
  · obtain ⟨s,ns,ds,gs,fs⟩ := stockOut (Z:={d,v,a₁,b}) st (by omega : 1 < m)
      (D:={v}) (by simp) (by
        intro t ht nt e
        by_cases eq : t=v
        · exact mem_singleton.mpr eq
        have mem : t ∈ ({a₁,b,c,d} : Finset V) := by
          simp only [mem_insert,mem_singleton] at ht ⊢;grind
        exact (notMem_empty _ (loss t mem nt e)).elim)
    by_cases pay : k ≤ freeDeg A {d,v,a₁,b} s + 4+m
    · exact quickLaunch ori hm dv va ab bd.symm dd dv' (by omega) (by omega)
        rfl (g v vb) ns ds pay
    obtain ⟨_,_,_,sv,sa,sb⟩ := (charge (b:=v) (c:=a₁) (d:=b) ori rfl ds fs).resolve_left (by omega)
    have t := spentBound (A:=A) (Z:=∅) (W:={d,s,a₁,b}) (v:=v) (D:={a₁,b}) (by
      have := ori _ _ dv
      have := ori _ _ sv
      simp only [mem_insert,mem_singleton];grind)
    rw [card_pair (ne ab)] at t
    have le : deg A v ≤ freeDeg A {d,s,a₁,b} v + 2 := by simpa [deg,freeDeg] using t
    exact quickLaunch ori hm ds sa ab bd.symm dd (by omega) (by omega) (by omega)
      rfl (g s sb) (q:=v) (by simp only [mem_insert,mem_singleton];have := ne sv;grind) dv (by omega)
  have ext : c ∉ ({d,v,a₁,b} : Finset V) := by
    have := ne cd;have := ne bc
    simp only [mem_insert,mem_singleton];grind
  exact quickLaunch ori hm dv va ab bd.symm dd dv' (by omega) (by omega)
    rfl (g v vb) ext vc (shortPrice ori (fourSize ..) (by simp) vc ch hm)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

theorem earlier (ord : Ordered A B f k 3 M) (a : x ∈ B) (b : y ∈ B)
    (n : x ≠ y) (e : y ∉ beforeSet B f x) : x ∈ beforeSet B f y :=
  mem_filter.mpr ⟨a,lt_of_not_ge fun h => e (mem_filter.mpr ⟨b,
    lt_of_le_of_ne h (fun t => n (ord.1 a b t.symm))⟩)⟩

set_option maxHeartbeats 2000000 in
theorem launchRoot (ori : ∀ x y, A x y → ¬ A y x)
    (big : m ≤ M) (ord : Ordered A B f k 3 M)
    (ha : a₁ ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (n : a₁ ≠ d)
    (dc : fourCredit A {a₁,b,c,d} k m d 0) (hm : 4 ≤ m) :
    Launch A k m S R false := by
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have ac : a₁ ≠ c := by rintro rfl;exact ori _ _ ab bc
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have aa := totalDegree (ord.2 _ ha)
  have bb := totalDegree (ord.2 _ hb)
  have cc := totalDegree (ord.2 _ hc)
  have dd := totalDegree (ord.2 _ hd)
  obtain ⟨v,out,av,dv,free⟩ := stockOut (Z:={a₁,b,c,d}) (ord.2 _ ha)
    (by omega : 3 < M) (D:={b,c,d}) (by
      rw [card_insert_of_notMem (by simp [(ne bc),bd]),card_pair (ne cd)])
    (by simp only [mem_insert,mem_singleton];grind)
  rcases charge (b:=b) (c:=c) (d:=d) ori rfl av free with pay|⟨_,_,off,_,vc,vd⟩
  · exact quickLaunch ori (by omega) ab bc cd n aa (by omega) (by omega) (by omega)
      rfl dc out av (by omega)
  have past := earlier ord ha hd n off
  have last : fourCredit A {a₁,v,c,d} k m d 0 := by
    apply finalStock ori (ord.2 _ hd) big (a₁:=a₁) (b:=v) (c:=c)
      (by ext;simp only [mem_insert,mem_singleton];tauto) past
    have := ori _ _ vd
    have := ori _ _ cd
    simp only [mem_insert,mem_singleton];grind
  have ext : b ∉ ({a₁,v,c,d} : Finset V) := by
    have := ne ab;have := ne bc
    simp only [mem_insert,mem_singleton] at out ⊢;grind
  exact quickLaunch ori (by omega) av vc cd n aa (by omega) (by omega) (by omega) rfl
    last ext ab (shortPrice ori (fourSize ..) (by simp) ab bb (by omega))

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

set_option maxHeartbeats 2000000 in
theorem spurSize (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : Spur T r s t₀ d C mid) :
    (wants T s).card + (wants T t₀).card + 2*C.card + 4 ≤ k := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have td := shape.td
  have oriT := tree.1
  have sep : r ≠ s ∧ r ≠ t₀ ∧ r ≠ d ∧ s ≠ t₀ ∧ s ≠ d ∧ t₀ ≠ d := by
    have := no r
    have := no s
    have := no t₀
    have := oriT _ _ st
    have := oriT _ _ td
    grind
  have H : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 4 := by
    rw [shape.core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have eq := card_sdiff_add_card_eq_card shape.sub
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  have sz := shape.size
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e

  have sub := shape.sub
  obtain ⟨j,aj,dj⟩ := shape.extra
  have cover (i : ↥C) : T.Adj (if mid then s else r) i.val ∨ T.Adj d i.val := by
    by_cases e : i=j
    · exact .inl (e.symm ▸ aj)
    exact .inr (dj i e)
  have terminal (i) (hi : i ∈ C) (l) (e : T.Adj i l) (hl : l ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : False := by
    have := off _ hi
    by_cases cl : l ∈ C
    · have g := cover ⟨l,cl⟩
      split at g <;> grind
    have mem := mem_sdiff.mpr ⟨hl,cl⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))

  have diff : Disjoint (wants T s) (wants T t₀) := disjoint_left.mpr fun i a b =>
    sep.2.2.2.1 (uniq _ _ _ (mem_filter.mp a).2 (mem_filter.mp b).2)
  have rest : wants T s ∪ wants T t₀ ⊆ (univ.image leaf)ᶜ := by
    intro l hl
    apply mem_compl.mpr
    intro n
    obtain ⟨i,_,rfl⟩ := mem_image.mp n
    have p := off _ i.property
    rcases mem_union.mp hl with a|a
    · exact p.2.1 (uniq _ _ _ (edge i) (mem_filter.mp a).2)
    exact p.2.2.1 (uniq _ _ _ (edge i) (mem_filter.mp a).2)
  have h := card_le_card rest
  rw [card_union_of_disjoint diff,card_compl,card_image_of_injective _ ileaf,
    card_univ,Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin] at h
  have g := Fintype.card_le_of_injective leaf ileaf
  rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin] at g
  omega

theorem spurFromPath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {l : Fin k} (shape : Spur T r s t₀ l C mid)
    (get : ∀ (B : Finset V) (f : V → ℕ), Ordered A B f k 3 (C.card+2) →
      ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, A a b → A b c → A c d → a ≠ d →
        (A d a → f a < f d) → (A d b → f b < f d) → fourCredit A {a,b,c,d} k C.card d 0 →
        Launch A k C.card (wants T s).card (wants T t₀).card mid) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have sz := spurSize tree root shape
  have hm := shape.size
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=C.card+2) (by decide)
    (by omega) (by omega)
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,n,da,db,_⟩ := orderedPathG ori ord.1 bad
  apply spurPay ori hk tree root shape
  by_cases e : fourCredit A {a,b,c,d} k C.card d 0
  · exact get B f ord a ha b hb c hc d hd ab bc cd n da db e
  exact pivotLast ori hm (by omega) ord ha hb hc hd ab bc cd n da db e

theorem expandRootMany (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {l : Fin k} (shape : Spur T r s t₀ l C false) (hm : 4 ≤ C.card) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  apply spurFromPath ori hk chi tree root shape
  intro B f ord a ha b hb c hc d hd ab bc cd n _ _ dc
  exact launchRoot ori (by omega) ord ha hb hc hd ab bc cd n dc hm

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

variable {Z W D : Finset V}

theorem consume (loss : ∀ w ∈ W, A x w → w ∈ D) :
    deg A x ≤ freeDeg A W x + D.card := by
  have h := spentBound (Z:=∅) (fun w hw _ => loss w hw)
  simpa [freeDeg,deg] using h

theorem twoTickets (ext : q ∉ Z) (ext' : p ∉ Z) (n : q ≠ p)
    (edge : A d p) (lo : k ≤ freeDeg A (Z ∪ {q,p}) q + 7)
    (hi : k ≤ freeDeg A (Z ∪ {q,p}) p + 6) : Tickets A Z k 2 d q := by
  intro J inst sz j
  let e := Fintype.equivFinOfCardEq sz
  let g := e.trans (Equiv.swap (e j) 1)
  have gj : g j = 1 := by simp [g]
  let f (i : J) := if i=j then q else p
  have zero (i) (ne : i ≠ j) : (g i).val = 0 := by
    have z : g i ≠ 1 := fun a => ne (g.injective (a.trans gj.symm))
    revert z;generalize g i = t;decide +revert
  have inj : Function.Injective f := by
    intro i l eq
    by_cases a : i=j
    · by_cases b : l=j <;> simp_all only [f,if_pos,if_neg,not_false_eq_true]
    by_cases b : l=j
    · simp [f,a,b,n.symm] at eq
    exact g.injective (Fin.ext ((zero _ a).trans (zero _ b).symm))
  have eq : univ.image f = {q,p} := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      by_cases h : i=j <;> simp [f,h]
    rw [card_image_of_injective _ inj,card_univ,sz,card_pair n]
  refine ⟨f,g,inj,by simp [f],?_,?_,?_⟩
  · intro i;unfold f;split <;> assumption
  · intro i ne;simpa [f,ne] using edge
  intro i
  rw [eq]
  by_cases a : i=j
  · subst i;simpa [f,gj,add_assoc] using lo
  simpa [f,a,zero i a,add_assoc] using hi

theorem cheapOne (dc : fourCredit A Z k m d 0) (hm : 2 ≤ m) :
    ∃ p ∉ Z, A d p ∧ k ≤ freeDeg A Z p + 5 := by
  have h := dc 1 (by omega)
  rw [Nat.add_zero] at h
  obtain ⟨p,hp⟩ := card_pos.mp h
  obtain ⟨a,b⟩ := mem_filter.mp hp
  exact ⟨p,(mem_filter.mp a).2.1,(mem_filter.mp a).2.2,by omega⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

variable {v : V}
set_option maxHeartbeats 1600000 in
theorem turnMiddle (ori : ∀ x y, A x y → ¬ A y x)
    (hm : 2 ≤ m) (big : m ≤ M) (ord : Ordered A B f k 3 M)
    (ha : a₁ ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (n : a₁ ≠ d)
    (bv : A b v) (va : A v a₁) (vc : A v c) (dv : ¬ A d v)
    (prior : b ∈ beforeSet B f d) (high : k ≤ deg A v + 5)
    (fits : ¬ A v d ∨ k ≤ deg A v + 4 ∨ S=0 ∨ S+m+2 ≤ deg A v) :
    Launch A k m S R true := by
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have ac : a₁ ≠ c := by rintro rfl;exact ori _ _ ab bc
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have aa := totalDegree (ord.2 _ ha)
  have bb := totalDegree (ord.2 _ hb)
  have cc := totalDegree (ord.2 _ hc)
  have dd := totalDegree (ord.2 _ hd)
  have last : fourCredit A {b,v,c,d} k m d 0 := by
    apply finalStock ori (ord.2 _ hd) big (a₁:=b) (b:=v) (c:=c)
      (by ext;simp only [mem_insert,mem_singleton];tauto) prior
    have := ori _ _ cd
    simp only [mem_insert,mem_singleton];grind
  have ext : a₁ ∉ ({b,v,c,d} : Finset V) := by
    simp [ne ab,(ne va).symm,ac,n]
  have size := fourSize b v c d
  refine ⟨b,v,c,d,a₁,bv,vc,cd,bd,va,
    issue ori last ext (shortPrice ori size (by simp) va aa hm),
    placeBound ori size (by simp) (.inl (by omega)),
    placeBound ori size (by simp) (.inl (by omega)),
    .inl ⟨?_,placeBound ori size (by simp) (.inl (by omega))⟩⟩
  have := ori _ _ bv
  rcases fits with m1|m2|m3|m4
  · left;intro U cu _
    have g := consume (W:={b,v,c,d} ∪ U) (D:=insert c U) (A:=A) (x:=v) (by
      simp only [mem_union,mem_insert,mem_singleton];grind)
    have := card_insert_le c U
    omega
  · exact .inl (placeBound ori size (by simp) (.inr ⟨b,by simp,bv,by omega⟩))
  · right;intros;omega
  right;intro U cu _
  have g := consume (W:={b,v,c,d} ∪ U) (D:=insert c (insert d U)) (A:=A) (x:=v) (by
    simp only [mem_union,mem_insert,mem_singleton];grind)
  have := card_insert_le c (insert d U)
  have := card_insert_le d U
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

variable {v : V}

set_option maxHeartbeats 2500000 in
theorem thirdMiddle (ori : ∀ x y, A x y → ¬ A y x)
    (hm : 2 ≤ m) (big : m ≤ M) (ord : Ordered A B f k 3 M)
    (ha : a₁ ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (n : a₁ ≠ d)
    (bv : A b v) (vd : A v d) (prior : b ∈ beforeSet B f d)
    (da : A d a₁ → f a₁ < f d) (high : k ≤ deg A v + 5)
    (out : v ∉ ({a₁,b,c,d} : Finset V)) (lim : S+R+2*m+4 ≤ k) :
    Launch A k m S R true := by
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have ac : a₁ ≠ c := by rintro rfl;exact ori _ _ ab bc
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have aa := totalDegree (ord.2 _ ha)
  have bb := totalDegree (ord.2 _ hb)
  have cc := totalDegree (ord.2 _ hc)
  have dd := totalDegree (ord.2 _ hd)
  have last : fourCredit A {a₁,b,v,d} k m d 0 := by
    apply finalStock ori (ord.2 _ hd) big (a₁:=b) (b:=v) (c:=a₁)
      (by ext;simp only [mem_insert,mem_singleton];tauto) prior
    have back : A d a₁ → a₁ ∈ beforeSet B f d := fun e => mem_filter.mpr ⟨ha,da e⟩
    have := ori _ _ vd
    simp only [mem_insert,mem_singleton];grind
  have ext : c ∉ ({a₁,b,v,d} : Finset V) := by
    have := ne bc;have := ne cd
    simp only [mem_insert,mem_singleton] at out ⊢;grind
  by_cases w : A v a₁ ∧ A v c ∧ S+m+2 ≤ deg A v ∨ A v a₁ ∧ A v c ∧ S=0
  · exact turnMiddle ori hm big ord ha hb hc hd ab bc cd n bv (by tauto) (by tauto)
      (ori _ _ vd) prior high (by tauto)
  have size := fourSize a₁ b v d
  refine ⟨a₁,b,v,d,c,ab,bv,vd,n,bc,
    issue ori last ext (shortPrice ori size (by simp) bc cc hm),
    placeBound ori size (by simp) (.inl (by omega)),
    placeBound ori size (by simp) (.inl (by omega)),
    .inr ⟨placeBound ori size (by simp) (.inl (by omega)),?_⟩⟩
  have := ori _ _ bv
  by_cases va : A v a₁
  · by_cases vc : A v c
    · right;intro U cu _
      have u := consume (W:={a₁,b,v,d} ∪ U) (D:=insert a₁ (insert d U)) (A:=A) (x:=v) (by
        simp only [mem_union,mem_insert,mem_singleton];grind)
      have := card_insert_le a₁ (insert d U)
      have := card_insert_le d U
      have : ¬ (S+m+2 ≤ deg A v ∨ S=0) := by tauto
      omega
    left;intro U cu hu
    have u := consume (W:={a₁,b,v,d} ∪ U) (D:=insert a₁ (insert d (U.erase c))) (A:=A) (x:=v)
      (by simp only [mem_union,mem_insert,mem_singleton,mem_erase];grind)
    have := card_insert_le a₁ (insert d (U.erase c))
    have := card_insert_le d (U.erase c)
    have := card_erase_of_mem hu
    omega
  left;intro U cu _
  have u := consume (W:={a₁,b,v,d} ∪ U) (D:=insert d U) (A:=A) (x:=v)
    (by simp only [mem_union,mem_insert,mem_singleton];grind)
  have := card_insert_le d U
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}

variable {v : V}

set_option maxHeartbeats 2500000 in
theorem hardMiddle (ori : ∀ x y, A x y → ¬ A y x)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (n : a₁ ≠ d)
    (bd' : A b d) (bv : A b v) (dv : A d v)
    (aa : k ≤ deg A a₁ + 3) (bb : k ≤ deg A b + 3)
    (cc : k ≤ deg A c + 3) (dd : k ≤ deg A d + 3)
    (dc : fourCredit A {a₁,b,c,d} k 2 d 0)
    (out : v ∉ ({a₁,b,c,d} : Finset V))
    (lo : k ≤ freeDeg A {a₁,b,c,d} v + 7) (high : k ≤ deg A v + 5) :
    Launch A k 2 S R true := by
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have ac : a₁ ≠ c := by rintro rfl;exact ori _ _ ab bc
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have nn (x) : ¬ A x x := fun e => ori _ _ e e

  obtain ⟨p,ep,dp,hi⟩ := cheapOne dc le_rfl
  by_cases low : k ≤ freeDeg A {a₁,b,c,d} v + 6
  · exact quickLaunch ori le_rfl ab bc cd n aa (by omega) (by omega) (by omega) rfl dc out bv low
  have np : v ≠ p := by rintro rfl;omega
  by_cases vp : A v p
  · have ext : c ∉ ({a₁,b,d,v} : Finset V) := by
      have := ne bc;have := ne cd
      simp only [mem_insert,mem_singleton] at out ⊢;grind
    have ext' : p ∉ ({a₁,b,d,v} : Finset V) := by
      simp only [mem_insert,mem_singleton] at ep ⊢;grind
    have nh : a₁ ≠ v := by simp only [mem_insert,mem_singleton] at out;grind
    have size := fourSize a₁ b d v
    refine ⟨a₁,b,d,v,c,ab,bd',dv,nh,bc,
      twoTickets ext ext' (by simp only [mem_insert,mem_singleton] at ep;grind) vp ?_ ?_,
      placeBound ori size (by simp) (.inl (by omega)),?_,
      .inl ⟨.inl (placeBound ori size (by simp) (.inl (by omega))),
        placeBound ori size (by simp) (.inl (by omega))⟩⟩
    · have := ori _ _ bc
      have u := consume (W:={a₁,b,d,v} ∪ {c,p}) (D:={a₁,d,v,p}) (A:=A) (x:=c)
        (by simp only [mem_union,mem_insert,mem_singleton];grind)
      have := fourSize a₁ d v p
      omega
    · have := ori _ _ vp
      have u := spentBound (Z:={a₁,b,c,d}) (W:={a₁,b,d,v} ∪ {c,p}) (D:=∅) (A:=A) (v:=p)
        (by simp only [mem_union,mem_insert,mem_singleton,notMem_empty];grind)
      rw [card_empty] at u
      omega
    intro U cu _
    have := ori _ _ bv;have := ori _ _ dv
    have u := consume (W:={a₁,b,d,v} ∪ U) (D:=insert a₁ U) (A:=A) (x:=v)
      (by simp only [mem_union,mem_insert,mem_singleton];grind)
    have := card_insert_le a₁ U
    omega
  have size := fourSize a₁ b c d
  refine ⟨a₁,b,c,d,v,ab,bc,cd,n,bv,twoTickets out ep np dp ?_ ?_,
    placeBound ori size (by simp) (.inl (by omega)),
    placeBound ori size (by simp) (.inl (by omega)),
    .inl ⟨.inl (placeBound ori size (by simp) (.inl (by omega))),
      placeBound ori size (by simp) (.inl (by omega))⟩⟩
  · have u := spentBound (Z:={a₁,b,c,d}) (W:={a₁,b,c,d} ∪ {v,p}) (D:=∅) (A:=A) (v:=v)
      (by simp only [mem_union,mem_insert,mem_singleton,notMem_empty];grind)
    rw [card_empty] at u
    omega
  have u := spentBound (Z:={a₁,b,c,d}) (W:={a₁,b,c,d} ∪ {v,p}) (D:={v}) (A:=A) (v:=p)
    (by simp only [mem_union,mem_insert,mem_singleton];grind)
  rw [card_singleton] at u
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {a₁ b c d p q : V} {S R M : ℕ} {mid : Bool} {B : Finset V} {f : V → ℕ}


set_option maxHeartbeats 3600000 in
theorem launchMiddle (ori : ∀ x y, A x y → ¬ A y x)
    (hm : 2 ≤ m) (big : m ≤ M) (ord : Ordered A B f k 3 M)
    (ha : a₁ ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a₁ b) (bc : A b c) (cd : A c d) (n : a₁ ≠ d)
    (dc : fourCredit A {a₁,b,c,d} k m d 0)
    (large : 2 < M) (da : A d a₁ → f a₁ < f d) (lim : S+R+2*m+4 ≤ k) :
    Launch A k m S R true := by
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl;exact ori _ _ e e
  have ac : a₁ ≠ c := by rintro rfl;exact ori _ _ ab bc
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have aa := totalDegree (ord.2 _ ha)
  have bb := totalDegree (ord.2 _ hb)
  have cc := totalDegree (ord.2 _ hc)
  have dd := totalDegree (ord.2 _ hd)
  have ba := ori _ _ ab
  by_cases sat : A b d ∧ c ∉ beforeSet B f b ∧ d ∉ beforeSet B f b
  · have prior := earlier ord hb hd bd sat.2.2
    obtain ⟨v,out,bv,high,free⟩ := stockOut (Z:={a₁,b,c,d}) (ord.2 _ hb)
      large (D:={c,d}) (by rw [card_pair (ne cd)])
      (by simp only [mem_insert,mem_singleton];grind)
    by_cases vd : A v d
    · exact thirdMiddle ori hm big ord ha hb hc hd ab bc cd n bv vd prior da high out lim
    by_cases pay : k ≤ freeDeg A {a₁,b,c,d} v + 4+m
    · exact quickLaunch ori hm ab bc cd n aa (by omega) (by omega) (by omega)
        rfl dc out bv pay
    have vb := ori _ _ bv
    have lose (D : Finset V) (h : ∀ t ∈ ({a₁,b,c,d} : Finset V), A v t → t ∈ D) :
        2 ≤ D.card := by
      have u := consume h
      omega
    have va : A v a₁ := by
      by_contra h
      have g := lose {c} (by simp only [mem_insert,mem_singleton];grind)
      rw [card_singleton] at g;omega
    have vc : A v c := by
      by_contra h
      have g := lose {a₁} (by simp only [mem_insert,mem_singleton];grind)
      rw [card_singleton] at g;omega
    by_cases dv : A d v
    · have u := consume (W:={a₁,b,c,d}) (D:={a₁,c}) (A:=A) (x:=v)
        (by simp only [mem_insert,mem_singleton];grind)
      rw [card_pair ac] at u
      have mm : m = 2 := by omega
      subst m
      exact hardMiddle ori ab bc cd n sat.1 bv dv aa bb cc dd dc out (by omega) high
    exact turnMiddle ori hm big ord ha hb hc hd ab bc cd n bv va vc dv prior high (.inl vd)
  obtain ⟨v,out,bv,high,free⟩ := stockOut (Z:={a₁,b,c,d}) (ord.2 _ hb)
    (by omega : 1 < M) (D:={if c ∈ beforeSet B f b then d else c}) (by simp)
    (by simp only [mem_insert,mem_singleton];grind)
  have eq : ({a₁,b,c,d} : Finset V) = {b,a₁,c,d} := by
    ext;simp only [mem_insert,mem_singleton];tauto
  rcases charge ori eq bv free with pay|⟨_,_,off,va,vc,vd⟩
  · exact quickLaunch ori hm ab bc cd n aa (by omega) (by omega) (by omega)
      rfl dc out bv (by omega)
  exact turnMiddle ori hm big ord ha hb hc hd ab bc cd n bv va vc (ori _ _ vd)
    (earlier ord hb hd bd off) (by omega) (.inr (.inl (by omega)))

theorem expandMiddle (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {l : Fin k} (shape : Spur T r s t₀ l C true) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  apply spurFromPath ori hk chi tree root shape
  intro B f ord a ha b hb c hc d hd ab bc cd n da _ dc
  have hm := shape.size
  exact launchMiddle ori hm (by omega) ord ha hb hc hd ab bc cd n dc (by omega)
    da (spurSize tree root shape)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
theorem priorityPool {t : ℕ} (Bad : V → Prop) (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 2 ≤ t) (hm : 0 < m) (room : m+t ≤ k) :
    ∃ B f, Ordered A B f k t m ∧ ¬Paint A B (2*t-3) ∧
      ∀ x ∈ B, ∀ y ∈ B, f x < f y → Bad x → Bad y := by
  let first (P : Finset V) (x : V) := Bad x → ∀ y ∉ P, Stock A P y k t m → Bad y
  let L := univ.filter fun B : Finset V => ∃ f, Set.InjOn f (B : Set V) ∧ ∀ x ∈ B, Stock A (beforeSet B f x) x k t m ∧ first (beforeSet B f x) x
  have start : ∅ ∈ L := mem_filter.mpr ⟨mem_univ _,fun _ => 0,by simp [Set.InjOn],by simp⟩
  obtain ⟨B,hb,top⟩ := exists_max_image L Finset.card ⟨_,start⟩
  obtain ⟨f,inj,good⟩ := (mem_filter.mp hb).2
  refine ⟨B,f,⟨inj,fun x hx => (good x hx).1⟩,?_,?_⟩
  case refine_2 =>
    intro x hx y hy lt bad
    have sub : beforeSet B f x ⊆ beforeSet B f y :=
      fun _ hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,lt_trans (mem_filter.mp hw).2 lt⟩
    have mono (v) : freeDeg A (beforeSet B f y) v ≤ freeDeg A (beforeSet B f x) v := by
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp h).2.1 (sub a),(mem_filter.mp h).2.2⟩
    apply (good x hx).2 bad y (fun h => lt_asymm lt (mem_filter.mp h).2)
    have st := (good y hy).1
    refine ⟨st.1.trans (Nat.add_le_add_right (mono y) _),fun i hi => lt_of_lt_of_le (st.2 i hi) (card_le_card ?_)⟩
    intro v hv
    obtain ⟨_,n,e,g⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,fun a => n (sub a),e,by have := mono v;omega⟩
  intro paint
  obtain ⟨z,nz,ok⟩ : ∃ z ∉ B, Stock A B z k t m ∧ first B z := by
    by_cases g : ∃ y ∉ B, Stock A B y k t m ∧ ¬ Bad y
    · obtain ⟨y,a,b,c⟩ := g
      exact ⟨y,a,b,fun h => (c h).elim⟩
    obtain ⟨y,a,b⟩ := nextStock ori chi ht hm room B paint
    exact ⟨y,a,b,fun _ u n h => Classical.byContradiction fun e => g ⟨u,n,h,e⟩⟩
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

/- Burr P6 DO by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See cutsLate and forkDensity. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {J : Type} [Fintype J] {F : J → Finset V} {cost : V → ℕ}

def LateCuts (F : J → Finset V) (cost : V → ℕ) (m : ℕ) :=
  ∀ S : Finset J, ∀ q ≤ m, 2 ≤ q →
    S.card + q ≤ ((S.biUnion F).filter fun z => cost z < q).card + m

omit [Fintype V] in
theorem parentsLate {P : Type} (parent : J → P) (N : P → Finset V)
    (g : ∀ U : Finset P, ∀ q ≤ m, 2 ≤ q →
      (univ.filter fun i => parent i ∈ U).card + q ≤
        ((U.biUnion N).filter fun z => cost z < q).card + m)
    : LateCuts (fun i => N (parent i)) cost m := by
  intro S q hi lo
  have r := g (S.image parent) q hi lo
  rw [image_biUnion] at r
  have h : S ⊆ univ.filter fun i => parent i ∈ S.image parent :=
    fun i a => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ a⟩
  exact le_trans (Nat.add_le_add_right (card_le_card h) _) r

omit [Fintype V] in
theorem lastUnion (sz : Fintype.card J = m)
    (each : ∀ i q, q ≤ m → 2 ≤ q → q ≤ ((F i).filter fun z => cost z < q).card + 1) :
    LateCuts F cost m ↔ ∀ q ≤ m, 2 ≤ q →
      q ≤ ((univ.biUnion F).filter fun z => cost z < q).card := by
  constructor
  · intro g q hi lo
    have h := g univ q hi lo
    rw [card_univ,sz] at h
    omega
  intro g S q hi lo
  by_cases e : S = univ
  · subst S
    rw [card_univ,sz]
    have := g q hi lo;omega
  have h := card_lt_card (show S ⊂ univ from Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,e⟩)
  rw [card_univ,sz] at h
  by_cases b : S.Nonempty
  · obtain ⟨i,a⟩ := b
    have := each i q hi lo
    have le := card_le_card (filter_subset_filter (fun z => cost z < q)
      (show F i ⊆ S.biUnion F from fun z hz => mem_biUnion.mpr ⟨i,a,hz⟩))
    omega
  rw [not_nonempty_iff_eq_empty.mp b,card_empty];omega

theorem lateSelect (hm : 2 ≤ m) (sz : Fintype.card J = m) (cuts : LateCuts F cost m) :
    ∃ f : J → V, ∃ idx : J ≃ Fin m, Function.Injective f ∧
      ∀ i, f i ∈ F i ∧ cost (f i) ≤ max 1 (idx i).val := by
  let ρ (v : V) := if cost v ≤ 1 then 0 else cost v
  have h : ∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => ρ z < q).card + m := by
    intro S q hq
    by_cases z : q = 0
    · have := card_le_univ S;omega
    have eq : ((S.biUnion F).filter fun z => ρ z < q) =
        ((S.biUnion F).filter fun z => cost z < max 2 q) := by
      apply filter_congr;intro v _;unfold ρ;split <;> omega
    rw [eq]
    have := cuts S (max 2 q) (by omega) (by omega);omega
  obtain ⟨f,p,fi,pi,ok⟩ := (jointHall F ρ m).mp h
  let r (i : J) : Fin m := ⟨p i,(ok i).2.2⟩
  have inj : Function.Injective r := fun _ _ b => pi (congrArg Fin.val b)
  refine ⟨f,Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [sz]⟩),fi,fun i => ⟨(ok i).1,?_⟩⟩
  change cost (f i) ≤ max 1 (p i)
  have := (ok i).2.1
  unfold ρ at this;split at this <;> omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {J : Type} [Fintype J] {F : J → Finset V} {cost : V → ℕ}
omit [Fintype V] [Fintype J] in
theorem exchangeFirst (hm : 2 ≤ m) (p : J ≃ Fin m) (E : J → ℕ)
    (all : ∀ i, k ≤ E i + max 1 (p i).val)
    (pair : ∀ i j, i ≠ j → (p i).val ≤ 1 → (p j).val ≤ 1 → k ≤ E i ∨ k ≤ E j) :
    ∃ g : J ≃ Fin m, ∀ i, k ≤ E i + (g i).val := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have n : p.symm a ≠ p.symm b := fun e => by have := p.symm.injective e;omega
  rcases pair _ _ n (by simp [ha]) (by simp [hb]) with h|h
  · refine ⟨p, fun i => ?_⟩
    have := all i
    by_cases e : p i = a
    · rw [← e,p.symm_apply_apply] at h;omega
    omega
  refine ⟨p.trans (Equiv.swap a b),fun i => ?_⟩
  have := all i
  change k ≤ E i + (Equiv.swap a b (p i)).val
  by_cases e : p i = a
  · rw [e,Equiv.swap_apply_left];omega
  by_cases d : p i = b
  · rw [← d,p.symm_apply_apply] at h;omega
  rw [Equiv.swap_apply_of_ne_of_ne e d]
  omega

set_option maxHeartbeats 2200000 in
theorem lateFloor (ori : ∀ x y, A x y → ¬ A y x) (hm : 2 ≤ m)
    (sz : Fintype.card J = m) (cuts : LateCuts F cost m)
    (pay : ∀ i z, z ∈ F i → k ≤ freeDeg A Z z + Z.card + 1 + cost z) :
    ∃ f : J → V, ∃ idx : J ≃ Fin m, Function.Injective f ∧
      ∀ i, f i ∈ F i ∧ k ≤ freeDeg A (Z ∪ univ.image f) (f i) + (Z.card+m) + (idx i).val := by
  obtain ⟨f,p,inj,ok⟩ := lateSelect hm sz cuts
  let U := univ.image f
  have szU : U.card = m := by unfold U;rw [card_image_of_injective _ inj,card_univ,sz]
  have mem (i) : f i ∈ U := mem_image_of_mem _ (mem_univ i)
  have no (i) : ¬ A (f i) (f i) := fun h => ori _ _ h h
  let E (i) := freeDeg A (Z ∪ U) (f i) + (Z.card+m)
  have all (i) : k ≤ E i + max 1 (p i).val := by
    have le := spentBound (A:=A) (Z:=Z) (W:=Z ∪ U) (v:=f i) (D:=U.erase (f i))
      (fun t ht n e => mem_erase.mpr ⟨by rintro rfl;exact no i e,(mem_union.mp ht).resolve_left n⟩)
    rw [card_erase_of_mem (mem i)] at le
    have := pay _ _ (ok i).1
    have := (ok i).2
    unfold E;omega
  have save (i j) (ne : i ≠ j) (hi : (p i).val ≤ 1) (miss : ¬ A (f i) (f j)) : k ≤ E i := by
    have le := spentBound (A:=A) (Z:=Z) (W:=Z ∪ U) (v:=f i) (D:=(U.erase (f i)).erase (f j))
      (fun t ht n e => mem_erase.mpr ⟨by rintro rfl;exact miss e,
        mem_erase.mpr ⟨by rintro rfl;exact no i e,(mem_union.mp ht).resolve_left n⟩⟩)
    rw [card_erase_of_mem (mem_erase.mpr ⟨inj.ne ne.symm,mem j⟩),card_erase_of_mem (mem i)] at le
    have := pay _ _ (ok i).1
    have := (ok i).2
    unfold E;omega
  obtain ⟨g,h⟩ := exchangeFirst hm p E all (by
    intro i j ne hi hj
    by_cases e : A (f i) (f j)
    · exact .inr (save j i ne.symm hj (ori _ _ e))
    exact .inl (save i j ne hi e))
  exact ⟨f,g,inj,fun i => ⟨(ok i).1,h i⟩⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 4000000 in
theorem cutsLate (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + C.card))
    (F : ↥C → Finset V)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (pay : ∀ i z, z ∈ F i → k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z +
      ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g).card + 1 + cost z)
    (hm : 2 ≤ C.card) (cuts : LateCuts F cost C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let Z := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g
  obtain ⟨f,idx,fi,good⟩ := lateFloor ori hm (Fintype.card_coe C) cuts pay
  let I := Z ∪ univ.image f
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
    have inside (b) (hb : b ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : G b ∈ I := by
      by_cases h : b ∈ C
      · exact mem_union_right _ (mem_image.mpr ⟨⟨b,h⟩,mem_univ _,(gf ⟨b,h⟩).symm⟩)
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,h⟩,by simp [G,h]⟩)
    have eq : Z.card + C.card = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card := by
      unfold Z
      rw [card_image_of_injOn inj,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
    have h : k ≤ freeDeg A I (G i.val) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + (idx i).val := by
      rw [gf,← eq];exact (good i).2
    have le : freeDeg A I (G i.val) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card := by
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
  exact ⟨G,ok.1,ok.2,hall⟩
end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 4000000 in
theorem extendPriority {t : ℕ} (Bad : V → Prop) (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 2 ≤ t) (hm : 0 < m) (room : m+t ≤ k) :
    ∀ (S : Finset V) (h : V → ℕ), Ordered A S h k t m → (∀ x ∈ S, ¬ Bad x) →
    ∃ B f, S ⊆ B ∧ (∀ x ∈ S, beforeSet B f x = beforeSet S h x) ∧
      Ordered A B f k t m ∧ ¬Paint A B (2*t-3) ∧
      (∀ x ∈ B, ∀ y ∈ B, f x < f y → Bad x → Bad y) ∧
      ∀ z ∉ B, ¬Stock A B z k t m := by
  intro S oldf st safe
  let first (P : Finset V) (x : V) := Bad x → ∀ y ∉ P, Stock A P y k t m → Bad y
  let L := univ.filter fun B : Finset V => ∃ f, S ⊆ B ∧
    (∀ x ∈ S, beforeSet B f x = beforeSet S oldf x) ∧ Set.InjOn f (B : Set V) ∧
    ∀ x ∈ B, Stock A (beforeSet B f x) x k t m ∧ first (beforeSet B f x) x
  have start : S ∈ L := mem_filter.mpr ⟨mem_univ _,oldf,Subset.rfl,fun _ _ => rfl,
    st.1,fun x hx => ⟨st.2 _ hx,fun e => (safe x hx e).elim⟩⟩
  obtain ⟨B,hb,top⟩ := exists_max_image L Finset.card ⟨_,start⟩
  obtain ⟨f,subS,pr,inj,good⟩ := (mem_filter.mp hb).2
  suffices full : ∀ z ∉ B, ¬Stock A B z k t m by
    refine ⟨B,f,subS,pr,⟨inj,fun x hx => (good x hx).1⟩,?_,?_,full⟩
    · intro paint
      obtain ⟨z,n,e⟩ := nextStock ori chi ht hm room B paint
      exact full _ n e
    intro x hx y hy lt bad
    have sub : beforeSet B f x ⊆ beforeSet B f y :=
      fun _ hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,lt_trans (mem_filter.mp hw).2 lt⟩
    have mono (v) : freeDeg A (beforeSet B f y) v ≤ freeDeg A (beforeSet B f x) v := by
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp h).2.1 (sub a),(mem_filter.mp h).2.2⟩
    apply (good x hx).2 bad y (fun h => lt_asymm lt (mem_filter.mp h).2)
    have st := (good y hy).1
    refine ⟨st.1.trans (Nat.add_le_add_right (mono y) _),fun i hi => lt_of_lt_of_le (st.2 i hi) (card_le_card ?_)⟩
    intro v hv
    obtain ⟨_,n,e,g⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,fun a => n (sub a),e,by have := mono v;omega⟩
  intro w nw sw
  obtain ⟨z,nz,ok⟩ : ∃ z ∉ B, Stock A B z k t m ∧ first B z := by
    by_cases g : ∃ y ∉ B, Stock A B y k t m ∧ ¬ Bad y
    · obtain ⟨y,a,b,c⟩ := g
      exact ⟨y,a,b,fun h => (c h).elim⟩
    exact ⟨w,nw,sw,fun _ u n h => Classical.byContradiction fun e => g ⟨u,n,h,e⟩⟩
  let g x := if x=z then B.sup f + 1 else f x
  have old (x) (hx : x ∈ B) : g x = f x := if_neg (by rintro rfl;exact nz hx)
  have high (x) (hx : x ∈ B) : g x < g z := by
    rw [old x hx,show g z = B.sup f + 1 from if_pos rfl]
    exact Nat.lt_succ_of_le (le_sup hx)
  have pre (x) (b : x ∈ B) : beforeSet (insert z B) g x = beforeSet B f x := by
      ext w
      simp only [beforeSet,mem_filter,mem_insert,old _ b]
      by_cases c : w ∈ B
      · simp [c,old _ c]
      have h := high _ b
      rw [old _ b] at h
      simp [c];grind
  have add : insert z B ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,g,fun _ h => mem_insert_of_mem (subS h),
      fun x h => (pre x (subS h)).trans (pr _ h),?_,?_⟩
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
    rw [pre x b];exact good _ b
  have := top _ add
  rw [card_insert_of_notMem nz] at this
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
variable {B S : Finset V} {f : V → ℕ} {M : ℕ}

theorem lightenStock (s : Stock A B x k 3 M) : Stock A B x k 4 M := by
  refine ⟨by have := s.1;omega, fun i hi => lt_of_lt_of_le (s.2 _ hi) (card_le_card ?_)⟩
  intro v hv
  obtain ⟨a,b,c,d⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨a,b,c,by omega⟩

theorem noPast (st : Stock A B x k 4 M) (weak : k > deg A x + 3)
    (e : A x y) : y ∉ B := by
  intro hy
  have sub : insert y (exits A B x) ⊆ univ.filter (A x) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact mem_filter.mpr ⟨mem_univ _,e⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.2⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (by intro h;exact (mem_filter.mp h).2.1 hy)] at le
  change freeDeg A B x + 1 ≤ deg A x at le
  have := st.1;omega

structure Layered (A : V → V → Prop) (S B : Finset V) (f : V → ℕ) (k M : ℕ) : Prop where
  sub : S ⊆ B
  strong : Ordered A S f k 3 M
  all : Ordered A B f k 4 M
  past : ∀ x ∈ S, beforeSet B f x = beforeSet S f x
  stopS : ∀ z ∉ S, ¬Stock A S z k 3 M
  stopB : ∀ z ∉ B, ¬Stock A B z k 4 M
  badS : ¬Paint A S 3
  badB : ¬Paint A B 5
  tail : ∀ x ∈ B, ∀ y ∈ B, f x < f y → k > deg A x+3 → k > deg A y+3

set_option maxHeartbeats 2000000 in
theorem mixedPool (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 0 < M) (room : M+4 ≤ k) :
    ∃ S B f, Layered A S B f k M := by
  obtain ⟨S,h,_,_,st,not3,_,sat⟩ := extendPriority (fun _ => False)
    ori chi (t:=3) (by decide) hm (by omega) ∅ (fun _ => 0)
    ⟨by simp [Set.InjOn],by simp⟩ (by simp)
  have hs : Ordered A S h k 4 M := ⟨st.1,fun x hx => lightenStock (st.2 _ hx)⟩
  obtain ⟨B,f,sub,pre,ok,not5,tail,full⟩ := extendPriority (fun x => k > deg A x+3)
    ori chi (by decide) hm room S h hs (fun _ hx => not_lt.mpr (totalDegree (st.2 _ hx)))
  have eq (x) (hx : x ∈ S) : beforeSet S f x = beforeSet S h x := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,b⟩ := mem_filter.mp hv
      rw [← pre x hx];exact mem_filter.mpr ⟨sub a,b⟩
    intro hv
    have := (mem_filter.mp hv).1
    rw [← pre x hx] at hv
    exact mem_filter.mpr ⟨this,(mem_filter.mp hv).2⟩
  refine ⟨S,B,f,sub,⟨fun _ a _ b => ok.1 (sub a) (sub b),?_⟩,ok,
    fun x hx => (pre x hx).trans (eq x hx).symm,sat,full,not3,not5,tail⟩
  intro x hx;rw [eq x hx];exact st.2 x hx

theorem weakForward (layers : Layered A S B f k M) (ori : ∀ x y, A x y → ¬ A y x)
    (hx : x ∈ B) (hy : y ∈ B) (weak : k > deg A x+3) (a : A x y) :
    f x < f y ∧ deg A y + 4 = k := by
  have ne : x ≠ y := by rintro rfl;exact ori _ _ a a
  have h : f x < f y := lt_of_not_ge fun e =>
    noPast (layers.all.2 x hx) weak a (mem_filter.mpr ⟨hy,lt_of_le_of_ne e
      (fun g => ne (layers.all.1 hx hy g.symm))⟩)
  have := layers.tail _ hx _ hy h weak
  have := totalDegree (layers.all.2 _ hy)
  exact ⟨h,by omega⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def PairCredit (A : V → V → Prop) (Z : Finset V) (k m : ℕ) (c d : V) :=
  fourCredit A Z k m c 1 ∧ fourCredit A Z k m d 1 ∧
  ∀ q ≤ m, 2 ≤ q → q ≤ ((exits A Z c ∪ exits A Z d).filter
    fun v => k - (5 + freeDeg A Z v) < q).card

def SplitBase (A : V → V → Prop) (k m : ℕ) (mid : Bool) :=
  ∃ a b c d, A a b ∧ A b c ∧ A (if mid then b else a) d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    k ≤ deg A a + 1 + m ∧ k ≤ deg A b + 2 + m ∧
    k ≤ deg A c + 2 + m ∧ k ≤ deg A d + 2 + m ∧
    PairCredit A {a,b,c,d} k m c d

structure SplitTips (T : Digraph (Fin k)) (r s t d : Fin k) (C : Finset (Fin k)) (mid : Bool) : Prop where
  rs : T.Adj r s
  st : T.Adj s t
  arm : T.Adj (if mid then s else r) d
  sep : r ≠ s ∧ r ≠ t ∧ r ≠ d ∧ s ≠ t ∧ s ≠ d ∧ t ≠ d
  sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t,d}
  cover : ∀ i ∈ C, T.Adj t i ∨ T.Adj d i
  first : ∃ i ∈ C, T.Adj t i
  last : ∃ i ∈ C, T.Adj d i
  size : 2 ≤ C.card

set_option maxHeartbeats 4000000 in
theorem expandSplitTips (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {mid : Bool} {d : Fin k} (shape : SplitTips T r s t₀ d C mid)
    (found : SplitBase A k C.card mid) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  obtain ⟨a,b,c,w,ab,bc,bw,n,da,db,dc,dw,cc,ww,union⟩ := found
  have td : ∃ p, T.Adj p d := ⟨_,arm⟩
  have hom : A (if mid then b else a) w := bw
  have sz := shape.size
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  let F := fun i : ↥C => exits A Z (if T.Adj d i.val then w else c)
  let cost := fun p => k - (5 + freeDeg A Z p)
  refine cutsLate ori hk tree root C shape.sub ?_ g ?_ ?_ ?_ F ?_ cost ?_ sz ?_
  · intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := shape.cover _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc

    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    cases mid <;> simp only [Bool.false_eq_true,if_false,if_true] at arm hom <;> grind
  · intro i hi _ _
    rw [shape.core] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · left;rw [gr];omega
    · right;exact ⟨⟨_,rs⟩,by rw [gs];omega⟩
    · right;exact ⟨⟨_,st⟩,by rw [gt];omega⟩
    right;exact ⟨td,by rw [gd];omega⟩
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp hp
    refine ⟨out,?_⟩
    intro j ed
    have := shape.cover _ i.property
    change A (if T.Adj d i.val then w else c) p at e
    grind
  · intro i p _
    rw [im,show Z.card = 4 from H];unfold cost;omega
  refine (lastUnion (F:=F) (cost:=cost) (by simp) ?_).mpr ?_
  swap
  · intro q hi lo
    have subU : exits A Z c ∪ exits A Z w ⊆ univ.biUnion F := by
      obtain ⟨u,hu,eu⟩ := shape.first
      obtain ⟨v,hv,ev⟩ := shape.last
      have nu : ¬ T.Adj d u := fun e => sep.2.2.2.2.2 (uniq _ _ _ eu e)
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_biUnion.mpr ⟨⟨u,hu⟩,mem_univ _,by simpa [F,nu] using h⟩
      exact mem_biUnion.mpr ⟨⟨v,hv⟩,mem_univ _,by simpa [F,ev] using h⟩
    exact (union q hi lo).trans (card_le_card (filter_subset_filter _ subU))
  intro i q hi lo
  unfold F;split
  · exact ww q hi
  exact cc q hi

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 2500000 in
theorem nextTall {t : ℕ} (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 3 ≤ t) (hm : 0 < m) (room : m+t ≤ k)
    (B : Finset V) (paint : Paint A B (2*t-4)) :
    ∃ x, x ∉ B ∧ k ≤ freeDeg A B x + (t-1) ∧ Stock A B x k t m := by
  obtain ⟨f,small,proper⟩ := paint
  by_contra! fail
  have cut (v : V) : ∃ i < m, v ∉ B → k ≤ freeDeg A B v + (t-1) →
      (offers A B v k t i).card ≤ i := by
    by_cases h : v ∉ B ∧ k ≤ freeDeg A B v + (t-1)
    · have n : ¬∀ i < m, i < (offers A B v k t i).card :=
        fun g => fail v h.1 h.2 ⟨by omega,g⟩
      push Not at n
      obtain ⟨i,hi,w⟩ := n
      exact ⟨i,hi,fun _ _ => w⟩
    exact ⟨0,hm,fun a b => (h ⟨a,b⟩).elim⟩
  choose a ha using cut
  let H v := k ≤ freeDeg A B v + (t-1)
  let lo v := if v ∈ B then f v else if H v then 2*t-3 else 2*(k-2-freeDeg A B v)
  let hi v := if v ∈ B then f v else if H v then 2*t-3+2*a v else 2*k-4
  let P v := univ.filter fun w => A v w ∧ lo w ≤ hi v ∧ lo v ≤ hi w
  have floor (v) (n : v ∉ B) : 2*t-4 ≤ lo v := by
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


end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 4000000 in
theorem extendTall {t : ℕ} (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 3 ≤ t) (hm : 0 < m) (room : m+t ≤ k) :
    ∀ (S : Finset V) (h : V → ℕ), Ordered A S h k t m → (∀ x ∈ S, k ≤ freeDeg A (beforeSet S h x) x + (t-1)) →
    ∃ B f, S ⊆ B ∧ (∀ x ∈ S, beforeSet B f x = beforeSet S h x) ∧
      Ordered A B f k t m ∧ ¬Paint A B (2*t-4) ∧
      (∀ x ∈ B, k ≤ freeDeg A (beforeSet B f x) x + (t-1)) ∧
      ∀ z ∉ B, k ≤ freeDeg A B z + (t-1) → ¬Stock A B z k t m := by
  intro S oldf st safe
  let first (P : Finset V) (x : V) := k ≤ freeDeg A P x + (t-1)
  let L := univ.filter fun B : Finset V => ∃ f, S ⊆ B ∧
    (∀ x ∈ S, beforeSet B f x = beforeSet S oldf x) ∧ Set.InjOn f (B : Set V) ∧
    ∀ x ∈ B, Stock A (beforeSet B f x) x k t m ∧ first (beforeSet B f x) x
  have start : S ∈ L := mem_filter.mpr ⟨mem_univ _,oldf,Subset.rfl,fun _ _ => rfl,
    st.1,fun x hx => ⟨st.2 _ hx,safe x hx⟩⟩
  obtain ⟨B,hb,top⟩ := exists_max_image L Finset.card ⟨_,start⟩
  obtain ⟨f,subS,pr,inj,good⟩ := (mem_filter.mp hb).2
  suffices full : ∀ z ∉ B, k ≤ freeDeg A B z + (t-1) → ¬Stock A B z k t m by
    refine ⟨B,f,subS,pr,⟨inj,fun x hx => (good x hx).1⟩,?_,?_,full⟩
    · intro paint
      obtain ⟨z,n,g,e⟩ := nextTall ori chi ht hm room B paint
      exact full _ n g e
    exact fun x hx => (good x hx).2
  intro z nz degZ stZ
  have ok : Stock A B z k t m ∧ first B z := ⟨stZ,degZ⟩
  let g x := if x=z then B.sup f + 1 else f x
  have old (x) (hx : x ∈ B) : g x = f x := if_neg (by rintro rfl;exact nz hx)
  have high (x) (hx : x ∈ B) : g x < g z := by
    rw [old x hx,show g z = B.sup f + 1 from if_pos rfl]
    exact Nat.lt_succ_of_le (le_sup hx)
  have pre (x) (b : x ∈ B) : beforeSet (insert z B) g x = beforeSet B f x := by
      ext w
      simp only [beforeSet,mem_filter,mem_insert,old _ b]
      by_cases c : w ∈ B
      · simp [c,old _ c]
      have h := high _ b
      rw [old _ b] at h
      simp [c];grind
  have add : insert z B ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,g,fun _ h => mem_insert_of_mem (subS h),
      fun x h => (pre x (subS h)).trans (pr _ h),?_,?_⟩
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
    rw [pre x b];exact good _ b
  have := top _ add
  rw [card_insert_of_notMem nz] at this
  omega


end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

theorem rankedTall {t : ℕ} (score : V → ℕ) (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (ht : 3 ≤ t) (hm : 0 < m) (room : m+t ≤ k) :
    ∃ B f, Ordered A B f k t m ∧ ¬Paint A B (2*t-4) ∧
      (∀ x ∈ B, k ≤ freeDeg A (beforeSet B f x) x + (t-1)) ∧
      ∀ x ∈ B, ∀ y ∈ B, f x < f y → score y ≤ score x := by
  let first (P : Finset V) (x : V) := k ≤ freeDeg A P x + (t-1) ∧ ∀ y ∉ P, Stock A P y k t m → k ≤ freeDeg A P y + (t-1) → score y ≤ score x
  let L := univ.filter fun B : Finset V => ∃ f, Set.InjOn f (B : Set V) ∧ ∀ x ∈ B, Stock A (beforeSet B f x) x k t m ∧ first (beforeSet B f x) x
  have start : ∅ ∈ L := mem_filter.mpr ⟨mem_univ _,fun _ => 0,by simp [Set.InjOn],by simp⟩
  obtain ⟨B,hb,top⟩ := exists_max_image L Finset.card ⟨_,start⟩
  obtain ⟨f,inj,good⟩ := (mem_filter.mp hb).2
  refine ⟨B,f,⟨inj,fun x hx => (good x hx).1⟩,?_,fun x hx => (good x hx).2.1,?_⟩
  case refine_2 =>
    intro x hx y hy lt
    have sub : beforeSet B f x ⊆ beforeSet B f y :=
      fun _ hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,lt_trans (mem_filter.mp hw).2 lt⟩
    have mono (v) : freeDeg A (beforeSet B f y) v ≤ freeDeg A (beforeSet B f x) v := by
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp h).2.1 (sub a),(mem_filter.mp h).2.2⟩
    refine (good x hx).2.2 y (fun h => lt_asymm lt (mem_filter.mp h).2) ?_ ((good y hy).2.1.trans (Nat.add_le_add_right (mono y) _))
    have st := (good y hy).1
    refine ⟨st.1.trans (Nat.add_le_add_right (mono y) _),fun i hi => lt_of_lt_of_le (st.2 i hi) (card_le_card ?_)⟩
    intro v hv
    obtain ⟨_,n,e,g⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,fun a => n (sub a),e,by have := mono v;omega⟩
  intro paint
  let W := univ.filter fun y => y ∉ B ∧ Stock A B y k t m ∧ k ≤ freeDeg A B y + (t-1)
  obtain ⟨v,nv,hv,sv⟩ := nextTall ori chi ht hm room B paint
  obtain ⟨z,hz,mx⟩ := exists_max_image W score ⟨v,mem_filter.mpr ⟨mem_univ _,nv,sv,hv⟩⟩
  obtain ⟨_,nz,sz,dz⟩ := mem_filter.mp hz
  have ok : Stock A B z k t m ∧ first B z :=
    ⟨sz,dz,fun y n s d => mx y (mem_filter.mpr ⟨mem_univ _,n,s,d⟩)⟩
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
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 2000000 in
theorem forkDensity {B : Finset V} (ori : ∀ x y, A x y → ¬ A y x)
    (bad : ¬Paint A B 4) :
    (∃ a ∈ B, ∃ b ∈ B, A a b ∧ 3 ≤ (B.filter (A a)).card ∧ 2 ≤ (B.filter (A b)).card) ∨
    ∃ U ⊆ B, U.Nonempty ∧ ∀ x ∈ U, 2 ≤ (U.filter (A x)).card := by
  by_contra! fail
  let G := fromRel A
  let D := B.filter fun x => (B.filter (A x)).card < 3
  let L (x : V) : Finset (Fin 4) :=
    if (D.filter (A x)).card < 2 then univ.erase 0 else univ
  have ss : D ⊆ B := filter_subset _ _
  have sparse (U : Finset V) (sub : U ⊆ D) (ne : U.Nonempty) :
      ∃ x∈U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have small (x) (hx : x ∈ U) :
        2*(U.filter (A x)).card ≤ (L x).card ∧
        ((U.filter (A x)).card < 2 → 2*(U.filter (A x)).card < (L x).card) := by
      have := (mem_filter.mp (sub hx)).2
      have := card_le_card (filter_subset_filter (A x) (sub.trans ss))
      have := card_le_card (filter_subset_filter (A x) sub)
      unfold L
      split <;> simp [card_erase_of_mem] <;> omega
    obtain ⟨x,hx,h⟩ := fail.2 U (sub.trans ss) ne
    have strict := sum_lt_sum
      (fun x hx => (small x hx).1.trans (none x hx))
      ⟨x,hx,((small x hx).2 h).trans_le (none x hx)⟩
    rw [← Finset.mul_sum] at strict
    exact strict.ne (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori U).symm
  obtain ⟨paint,mem,diff⟩ :=
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor G (by decide : 0 < 4) L D sparse
  have big (x) (hx : x ∈ B) (n : x ∉ D) : 3 ≤ (B.filter (A x)).card :=
    le_of_not_gt fun h => n (mem_filter.mpr ⟨hx,h⟩)
  have cross (x y) (hx : x ∈ D) (hy : y ∈ B) (n : y ∉ D) (e : A x y ∨ A y x) :
      (paint x).val ≠ 0 := by
    have low : (D.filter (A x)).card < 2 := by
      rcases e with h|h
      · have lt := card_lt_card (show D.filter (A x) ⊂ B.filter (A x) from
          ⟨filter_subset_filter _ ss, fun q =>
            n (mem_filter.mp (q (mem_filter.mpr ⟨hy,h⟩))).1⟩)
        have := (mem_filter.mp hx).2
        omega
      exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ ss))
        (fail.1 _ hy _ (ss hx) h (big _ hy n))
    have ok := mem x hx
    simp only [L,if_pos low] at ok
    exact fun eq => (mem_erase.mp ok).1 (Fin.ext eq)
  apply bad
  refine ⟨fun x => if x ∈ D then (paint x).val else 0,?_,?_⟩
  · intro x _; dsimp only; split
    · exact (paint x).isLt
    decide
  intro x hx y hy h
  dsimp only
  split_ifs with e f f
  · exact fun eq => diff x e y f ((fromRel_adj _ _ _).mpr
      ⟨by rintro rfl;exact ori _ _ h h,.inl h⟩) (Fin.ext eq)
  · exact cross x y e hy f (.inl h)
  · exact Ne.symm (cross y x f hx e (.inr h))
  have := fail.1 x hx y hy h (big _ hx e)
  have := big _ hy f
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

theorem positionStock {P D : Finset V} {t e : ℕ}
    (st : Stock A P x k t m) (loss : ∀ v ∈ Z, v ∉ P → A x v → v ∈ D)
    (drop : ∀ v ∉ Z, A x v → freeDeg A P v ≤ freeDeg A Z v + e) :
    fourCredit A Z k m x (t+e-5+D.card) := by
  intro q hi
  by_cases sm : q ≤ t+e-5
  · omega
  have off := st.2 (q-1-(t+e-5)) (by omega)
  let U := (exits A Z x).filter fun v => k - (5+freeDeg A Z v) < q
  have sub : offers A P x k t (q-1-(t+e-5)) ⊆ U ∪ D := by
    intro v h
    obtain ⟨_,n,o,p⟩ := mem_filter.mp h
    by_cases a : v ∈ Z
    · exact mem_union_right _ (loss _ a n o)
    have := drop v a o
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,o⟩,by omega⟩)
  have := (card_le_card sub).trans (card_union_le U D)
  unfold U at this;omega

theorem fromPosition {P : Finset V} {t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k t m)
    (inside : x ∈ Z) (out : x ∉ P) :
    fourCredit A Z k m x (t+((Z \ P).erase x).card-5+((Z \ P).filter (A x)).card) := by
  refine positionStock st (fun _ h n o => mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,n⟩,o⟩) ?_
  intro v _ e
  apply spentBound
  intro w h n o
  exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e o,mem_sdiff.mpr ⟨h,n⟩⟩

noncomputable def highOut (A : V → V → Prop) (k : ℕ) (x : V) :=
  univ.filter fun y => A x y ∧ k ≤ deg A y + 3

theorem highPayment (ori : ∀ x y, A x y → ¬ A y x) (size : Z.card = 4)
    (h : x ∈ Z) {q : ℕ} (pos : 2 ≤ q) :
    (highOut A k x).card ≤ ((exits A Z x).filter fun v => k - (5+freeDeg A Z v) < q).card +
      (Z.filter (A x)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  obtain ⟨_,e,a⟩ := mem_filter.mp hv
  by_cases b : v ∈ Z
  · exact mem_union_right _ (mem_filter.mpr ⟨b,e⟩)
  have t := spentBound (A:=A) (Z:=∅) (W:=Z) (D:=Z.erase x) (v:=v)
    (fun y hy _ g => mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e g,hy⟩)
  rw [card_erase_of_mem h,size] at t
  have low : deg A v ≤ freeDeg A Z v + (4-1) := by simpa [freeDeg,deg] using t
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b,e⟩,by omega⟩)

omit [Fintype V] in
theorem exactCollision (U W : Finset V) (q : ℕ)
    (a : q ≤ U.card+1) (b : q ≤ W.card+1) (fail : (U ∪ W).card < q) :
    U = W ∧ U.card + 1 = q := by
  have i : U ⊆ U ∪ W := subset_union_left
  have j : W ⊆ U ∪ W := subset_union_right
  have := card_le_card i
  exact ⟨(eq_of_subset_of_card_le i (by omega)).trans
    (eq_of_subset_of_card_le j (by omega)).symm,by omega⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

omit [Fintype V] in
theorem distinctPair (U W : Finset V) :
    (1 ≤ U.card ∧ 1 ≤ W.card ∧ 2 ≤ (U ∪ W).card) ↔
      ∃ u ∈ U, ∃ w ∈ W, u ≠ w := by
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨u,hu⟩ := card_pos.mp a
    obtain ⟨w,hw⟩ := card_pos.mp b
    by_contra! all
    have le : U ∪ W ⊆ {u} := by
      intro v hv
      rw [mem_singleton]
      rcases mem_union.mp hv with h|h
      · exact (all _ h _ hw).trans (all _ hu _ hw).symm
      exact (all _ hu _ h).symm
    have := card_le_card le
    rw [card_singleton] at this;omega
  rintro ⟨u,hu,w,hw,n⟩
  refine ⟨card_pos.mpr ⟨_,hu⟩,card_pos.mpr ⟨_,hw⟩,?_⟩
  rw [←card_pair n]
  apply card_le_card
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact mem_union_left _ hu
  exact mem_union_right _ hw

theorem pairAtTwo :
    PairCredit A Z k 2 x y ↔
      ∃ u ∈ exits A Z x, ∃ w ∈ exits A Z y, u ≠ w ∧
        k ≤ freeDeg A Z u + 6 ∧ k ≤ freeDeg A Z w + 6 := by
  let p (v : V) := k - (5+freeDeg A Z v) < 2
  have one (x) : fourCredit A Z k 2 x 1 ↔ 1 ≤ ((exits A Z x).filter p).card := by
    constructor
    · intro h;have := h 2 le_rfl; unfold p;omega
    intro h q hq
    by_cases eq : q = 2
    · subst q;unfold p at h;omega
    omega
  unfold PairCredit
  rw [one,one]
  have h : (∀ q ≤ 2, 2 ≤ q → q ≤ ((exits A Z x ∪ exits A Z y).filter
      fun v => k - (5+freeDeg A Z v) < q).card) ↔
      2 ≤ ((exits A Z x).filter p ∪ (exits A Z y).filter p).card := by
    rw [←filter_union]
    exact ⟨fun g => g 2 le_rfl le_rfl,fun g q a b => by have e := le_antisymm a b;subst q;exact g⟩
  rw [h,distinctPair]
  simp only [mem_filter,p]
  constructor
  · rintro ⟨u,⟨i,j⟩,w,⟨a,b⟩,n⟩
    exact ⟨u,i,w,a,n,by omega,by omega⟩
  rintro ⟨u,i,w,a,n,h₁,h₂⟩
  exact ⟨u,⟨i,by omega⟩,w,⟨a,by omega⟩,n⟩

end OutwardFan

/- Burr P6 DP by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial H2 of #290001. See expandFirst and expandSecond. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {b c d : V} {f : V → ℕ}
def ManyOut (A : V → V → Prop) (x : V) := ∃ y z, A x y ∧ A x z ∧ y ≠ z

def EarlyArc (A : V → V → Prop) (f : V → ℕ) (x y : V) := A x y ∧ f x < f y

def NiceOne (A : V → V → Prop) (f : V → ℕ) (a b c d : V) :=
  (¬ EarlyArc A f c a ∧ ¬ EarlyArc A f c d ∧ ¬ (EarlyArc A f d b ∧ EarlyArc A f d c)) ∨
  (¬ EarlyArc A f d b ∧ ¬ EarlyArc A f d c ∧ ¬ (EarlyArc A f c a ∧ EarlyArc A f c d))

def MissOne (A : V → V → Prop) (f : V → ℕ) :=
  ∀ a b c d, A a b → A b c → A a d → b ≠ d → c ≠ d → ¬ NiceOne A f a b c d

def CasesOne (A : V → V → Prop) (f : V → ℕ) :=
  ∀ a b c d, A a b → A b c → A a d → b ≠ d → c ≠ d →
  (¬ A a c ∧ ¬ A c a ∧ A d b ∧ A c d ∧ f c < f d ∧ f d < f b) ∨
  (A c a ∧ ¬ A b d ∧ ¬ A d b ∧ A d c ∧ f b < f c ∧ f d < f c ∧ f c < f a) ∨
  (A c a ∧ A d b ∧ ¬ A c d ∧ ¬ A d c ∧ f c < f a ∧ f d < f b)

omit [Fintype V]
set_option maxHeartbeats 5000000 in
theorem relabelOne (ori : ∀ x y, A x y → ¬ A y x) (fail : MissOne A f) :
    CasesOne A f := by
  intro a b c d ab bc ad bd cd
  have ac : a ≠ c := by rintro rfl; exact ori _ _ ab bc
  have ab' : a ≠ b := by rintro rfl; exact ori _ _ ab ab
  have bc' : b ≠ c := by rintro rfl; exact ori _ _ bc bc
  have ad' : a ≠ d := by rintro rfl; exact ori _ _ ad ad
  unfold MissOne NiceOne EarlyArc at fail
  have t0 := fail a b c d
  have t1 := fail a b d c
  have t2 := fail a c d b
  have t3 := fail a d b c
  have t4 := fail a d c b
  have t5 := fail b c a d
  have t6 := fail c a b d
  have t7 := fail c d b a
  have t8 := fail d c a b
  have i := ori a c
  have j := ori b d
  have e := ori c d
  have l := ori a b ab
  have r := ori b c bc
  have s := ori a d ad
  clear fail ori
  grind (splits := 40) only

theorem anotherOut (hx : ManyOut A x) (y : V) : ∃ z, A x z ∧ z ≠ y := by
  obtain ⟨u,v,hu,hv,ne⟩ := hx
  by_cases uy : u = y
  · exact ⟨v,hv,uy ▸ ne.symm⟩
  exact ⟨u,hu,uy⟩

theorem uniqueLow (hx : ¬ ManyOut A x) (hy : A x y) (hz : A x z) : y = z :=
  by_contra fun h => hx ⟨y,z,hy,hz,h⟩

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def Peels (A : V → V → Prop) (C : Finset V) :=
  ∀ U : Finset V, U ⊆ C → U.Nonempty → ∃ x ∈ U, ∀ y ∈ U, ¬ A x y

theorem lowCover (ori : ∀ x y, A x y → ¬ A y x)
    (D : Finset V) (lo : ∀ x ∈ D, ¬ ManyOut A x) (dag : Peels A D) :
    ∃ C : Finset V, D ⊆ C ∧ (∀ x ∈ C, ¬ ManyOut A x) ∧ Peels A C ∧
      ∀ x, ¬ ManyOut A x → x ∉ C → ∃ y ∈ C, A x y := by
  let P := univ.filter fun C : Finset V =>
    D ⊆ C ∧ (∀ x ∈ C, ¬ ManyOut A x) ∧ Peels A C
  obtain ⟨C,hC,top⟩ := exists_max_image P Finset.card
    ⟨D,mem_filter.mpr ⟨mem_univ _,Subset.rfl,lo,dag⟩⟩
  obtain ⟨sub,lc,pc⟩ := (mem_filter.mp hC).2
  refine ⟨C,sub,lc,pc,?_⟩
  intro x low nx
  by_contra! bad
  have ok : insert x C ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact low
      exact lc _ h
    intro U su ne
    by_cases hx : x ∈ U
    · refine ⟨x,hx,?_⟩
      intro y hy xy
      rcases mem_insert.mp (su hy) with rfl|h
      · exact ori _ _ xy xy
      exact bad _ h xy
    exact pc U (fun y hy => (mem_insert.mp (su hy)).resolve_left
      (by rintro rfl; exact hx hy)) ne
  simpa [card_insert_of_notMem nx] using top _ ok

theorem paintPeel (C : Finset V) (lo : ∀ x ∈ C, ¬ ManyOut A x) (dag : Peels A C) :
    ∃ d : V → Bool, (∀ x ∈ C, ∀ y ∈ C, A x y → d x ≠ d y) ∧
    ∀ x ∈ C, ∀ y, A x y → ManyOut A y → d x = true := by
  let valid (U : Finset V) : Prop := ∃ d : V → Bool,
    (∀ x ∈ U, ∀ y ∈ C, A x y → y ∈ U ∧ d x ≠ d y) ∧
    ∀ x ∈ U, ∀ y, A x y → ManyOut A y → d x = true
  let P := C.powerset.filter valid
  have empty : ∅ ∈ P := mem_filter.mpr ⟨by simp,fun _ => false,by simp⟩
  obtain ⟨U,hU,top⟩ := exists_max_image P Finset.card ⟨_,empty⟩
  obtain ⟨sub,d,col,out⟩ := mem_filter.mp hU
  have sc := mem_powerset.mp sub
  by_cases h : C ⊆ U
  · exact ⟨d,fun x hx y hy a => (col _ (h hx) y hy a).2, fun x hx => out _ (h hx)⟩
  obtain ⟨x,hx,sink⟩ := dag (C \ U) sdiff_subset (sdiff_nonempty.mpr h)
  obtain ⟨xc,nx⟩ := mem_sdiff.mp hx
  let g v := if v = x then decide (¬ ∃ y ∈ U, A x y ∧ d y = true) else d v
  have old (y) (hy : y ∈ U) : g y = d y := if_neg (by rintro rfl;exact nx hy)
  have ok : insert x U ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xc sc),g,?_,?_⟩
    · intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|hu
      · have ju : j ∈ U := by
          by_contra n
          exact sink j (mem_sdiff.mpr ⟨hj,n⟩) ij
        refine ⟨mem_insert_of_mem ju,?_⟩
        rw [old _ ju]
        have e : (∃ y ∈ U, A i y ∧ d y = true) ↔ d j = true := by
          constructor
          · rintro ⟨y,_,iy,dy⟩
            rwa [uniqueLow (lo _ xc) ij iy]
          exact fun hh => ⟨j,ju,ij,hh⟩
        simp [g,e]
      obtain ⟨ju,dj⟩ := col i hu j hj ij
      exact ⟨mem_insert_of_mem ju,by rwa [old _ hu,old _ ju]⟩
    intro i hi j ij q
    rcases mem_insert.mp hi with rfl|hu
    · simp only [g,if_pos rfl,decide_eq_true_eq]
      rintro ⟨y,hy,iy,_⟩
      exact lo _ (sc hy) (uniqueLow (lo _ xc) ij iy ▸ q)
    rw [old _ hu]
    exact out _ hu j ij q
  simpa [card_insert_of_notMem nx] using top _ ok

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def TouchQ (A : V → V → Prop) (S : V → Prop) (x : V) :=
  ¬ ManyOut A x ∧ ∃ y, ManyOut A y ∧ S y ∧ (A x y ∨ A y x)

set_option maxHeartbeats 1500000 in
theorem palette (ori : ∀ x y, A x y → ¬ A y x)
    (S : V → Prop) {p : ℕ} (bound : 3 ≤ p)
    (splitQ : ∀ x y, ManyOut A x → ManyOut A y → A x y → (S x ↔ ¬ S y))
    (force : ∀ x y, ManyOut A x → ¬ S x → ¬ ManyOut A y → A x y → p = 3 →
      ∃ z, A y z ∧ ManyOut A z)
    (acyc : Peels A (univ.filter (TouchQ A S))) :
    Paint A univ p := by
  obtain ⟨C,sub,lo,dag,into⟩ := lowCover ori _ (fun _ h => (mem_filter.mp h).2.1) acyc
  obtain ⟨d,col,out⟩ := paintPeel C lo dag
  let g x := if ManyOut A x then (if S x then 0 else 1) else
    if x ∈ C then (if d x then 2 else if p = 3 then 1 else 3) else 0
  have mix (x y) (qx : ManyOut A x) (ly : ¬ ManyOut A y)
      (ad : A x y ∨ A y x) : g x ≠ g y := by
    have inC (s : S x) : y ∈ C := sub (mem_filter.mpr
      ⟨mem_univ _,ly,x,qx,s,ad.symm⟩)
    have bit (s : ¬ S x) (yc : y ∈ C) (eq : p = 3) : d y = true := by
      rcases ad with a|a
      · obtain ⟨z,yz,qz⟩ := force _ _ qx s ly a eq
        exact out _ yc z yz qz
      exact out _ yc x a qx
    simp only [g,if_pos qx,if_neg ly]
    split_ifs <;> grind
  refine ⟨g,?_,?_⟩
  · intro x _
    unfold g
    split_ifs <;> omega
  intro x _ y _ xy
  by_cases qx : ManyOut A x
  · by_cases qy : ManyOut A y
    · have h := splitQ _ _ qx qy xy
      simp only [g,if_pos qx,if_pos qy]
      split_ifs <;> grind
    exact mix x y qx qy (.inl xy)
  by_cases qy : ManyOut A y
  · exact (mix y x qy qx (.inr xy)).symm
  have both (xc : x ∈ C) (yc : y ∈ C) := col _ xc _ yc xy
  have either (nx : x ∉ C) : y ∈ C := by
    obtain ⟨z,hz,e⟩ := into _ qx nx
    rwa [uniqueLow qx xy e]
  simp only [g,if_neg qx,if_neg qy]
  split_ifs <;> grind

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def NiceTwo (A : V → V → Prop) (f : V → ℕ) (a c d : V) :=
  ¬ EarlyArc A f c a ∧ ¬ EarlyArc A f c d

def PrevQ (A : V → V → Prop) (b : V) := ∃ a, ManyOut A a ∧ A a b

theorem orderedTwo (ori : ∀ x y, A x y → ¬ A y x) (f : V → ℕ)
    (hard : ¬ Paint A univ 4) : ∃ a b c d, A a b ∧ A b c ∧ A b d ∧
      c ≠ d ∧ NiceTwo A f a c d := by
  by_contra! fail
  have rule (a b c d : V) (ab : A a b) (bc : A b c) (bd : A b d) (cd : c ≠ d) :
      f c < f a ∧ (A c a ∨ (A c d ∧ A d a)) := by
    have g := fail a b c d ab bc bd cd
    have h := fail a b d c ab bd bc cd.symm
    unfold NiceTwo EarlyArc at g h
    grind only
  have lt (a b c : V) (ab : A a b) (qb : ManyOut A b) (bc : A b c) : f c < f a := by
    obtain ⟨d,bd,dc⟩ := anotherOut qb c
    exact (rule a b c d ab bc bd dc.symm).1
  have child (b c : V) (qb : ManyOut A b) (pb : PrevQ A b) (bc : A b c) :
      ¬ ManyOut A c ∧ (∃ d, A c d ∧ (ManyOut A d ∨ ∃ e, A d e ∧ ManyOut A e)) := by
    obtain ⟨a,qa,ab⟩ := pb
    obtain ⟨d,bd,dc⟩ := anotherOut qb c
    rcases (rule a b c d ab bc bd dc.symm).2 with ca|⟨cd,da⟩
    · refine ⟨fun qc => ?_,a,ca,.inl qa⟩
      have := lt b c a bc qc ca
      have := lt c a b ca qa ab
      have := lt a b c ab qb bc
      omega
    refine ⟨fun qc => ?_,d,cd,.inr ⟨a,da,qa⟩⟩
    exact (lt b c d bc qc cd).not_ge (lt d a b da qa ab).le
  apply hard
  refine palette ori (PrevQ A) (by decide) ?_ (by intros; omega) ?_
  · intro a b qa qb ab
    exact iff_of_false (fun pa => (child a b qa pa ab).1 qb)
      (fun n => n ⟨a,qa,ab⟩)
  intro U sub ne
  by_contra! all
  have low (i) (hi : i ∈ U) := (mem_filter.mp (sub hi)).2.1
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,xy⟩ := all x hx
  obtain ⟨z,hz,yz⟩ := all y hy
  obtain ⟨b,qb,pb,bx⟩ := (mem_filter.mp (sub hx)).2.2
  have bx' := bx.resolve_left (fun e => low _ hy (uniqueLow (low x hx) e xy ▸ qb))
  obtain ⟨d,xd,qd⟩ := (child b x qb pb bx').2
  rw [uniqueLow (low x hx) xd xy] at qd
  obtain ⟨e,ye,qe⟩ := qd.resolve_left (low _ hy)
  exact low _ hz (uniqueLow (low y hy) ye yz ▸ qe)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def EndQ (A : V → V → Prop) (a : V) := ¬ ∃ b, A a b ∧ ManyOut A b

omit [Fintype V] in
theorem feederOne {f : V → ℕ} (ori : ∀ x y, A x y → ¬ A y x)
    (rule : CasesOne A f) (a b d : V) (ab : A a b) (qb : ManyOut A b)
    (ad : A a d) (bd : b ≠ d) : A d b ∧ ¬ ManyOut A d := by
  have db : A d b := by
    by_contra bad
    have cycle (c) (bc : A b c) (cd : c ≠ d) : A c a ∧ f b < f a ∧ ¬ A b d := by
      have := rule a b c d ab bc ad bd cd
      grind only
    obtain ⟨c,bc,cd⟩ := anotherOut qb d
    obtain ⟨ca,lt,n⟩ := cycle c bc cd
    obtain ⟨e,be,ec⟩ := anotherOut qb c
    have ea := (cycle e be (by rintro rfl; exact n be)).1
    have ae : a ≠ e := by rintro rfl; exact ori _ _ ea ea
    have h := rule b c a e bc ca be ec.symm ae
    have i := ori _ _ ab
    have j := ori _ _ ea
    grind only
  refine ⟨db,fun qd => ?_⟩
  obtain ⟨c,dc,cb⟩ := anotherOut qd b
  have h := rule a d c b ad dc ab bd.symm cb
  have i := ori _ _ db
  grind only

omit [Fintype V] in
theorem endOne {f : V → ℕ} (ori : ∀ x y, A x y → ¬ A y x)
    (rule : CasesOne A f) (a b : V) (qa : ManyOut A a) (ab : A a b)
    (qb : ManyOut A b) : EndQ A b := by
  rintro ⟨z,bz,qz⟩
  obtain ⟨d,ad,db⟩ := anotherOut qa b
  obtain ⟨c,bc,cz⟩ := anotherOut qb z
  obtain ⟨db',ld⟩ := feederOne ori rule _ _ _ ab qb ad db.symm
  obtain ⟨cz',lc⟩ := feederOne ori rule _ _ _ bz qz bc cz.symm
  have cd : c ≠ d := by rintro rfl;exact ori _ _ bc db'
  have h := rule a b c d ab bc ad db.symm cd
  have nca : ¬ A c a := fun ca => ori _ _ ab (uniqueLow lc cz' ca ▸ bz)
  have ncd : ¬ A c d := fun e => ld (uniqueLow lc cz' e ▸ qz)
  grind only

theorem orderedOne (ori : ∀ x y, A x y → ¬ A y x) (f : V → ℕ)
    (hard : ¬ Paint A univ 3) : ∃ a b c d, A a b ∧ A b c ∧ A a d ∧
      b ≠ d ∧ c ≠ d ∧ NiceOne A f a b c d := by
  by_contra! fail
  have rule := relabelOne ori (f := f) fail
  apply hard
  refine palette ori (EndQ A) (by decide) ?_ ?_ ?_
  · intro a b qa qb ab
    exact iff_of_false (fun h => h ⟨b,ab,qb⟩) (fun n => n (endOne ori rule a b qa ab qb))
  · intro a d _ na ld ad _
    obtain ⟨b,ab,qb⟩ := not_not.mp na
    exact ⟨b,(feederOne ori rule a b d ab qb ad (by rintro rfl;exact ld qb)).1,qb⟩
  intro U sub ne
  by_contra! all
  have low (i) (hi : i ∈ U) := (mem_filter.mp (sub hi)).2.1
  obtain ⟨y,hy,mn⟩ := exists_min_image U f ne
  obtain ⟨z,hz,yz⟩ := all y hy
  obtain ⟨w,hw,zw⟩ := all z hz
  obtain ⟨a,qa,_,ay⟩ := (mem_filter.mp (sub hy)).2.2
  have ay' := ay.resolve_left (fun e => low _ hz (uniqueLow (low y hy) e yz ▸ qa))
  obtain ⟨d,ad,dy⟩ := anotherOut qa y
  by_cases zd : z = d
  · subst d
    have wy : w ≠ y := by rintro rfl; exact ori _ _ yz zw
    have h := rule a z w y ad zw ay' dy wy
    have nwa : ¬ A w a := by
      intro wa
      obtain ⟨i,hi,wi⟩ := all w hw
      exact low _ hi (uniqueLow (low w hw) wa wi ▸ qa)
    have := mn w hw
    grind only
  have h := rule a y z d ay' yz ad dy.symm zd
  have nza : ¬ A z a := fun za => low _ hw (uniqueLow (low z hz) za zw ▸ qa)
  have := mn z hz
  grind only

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {P D B : Finset V} {t q : ℕ} {f : V → ℕ}

noncomputable def ahead (A : V → V → Prop) (Z P : Finset V) (x : V) :=
  (Z \ P).filter (A x)

theorem transferOrTurn (st : Stock A P x k t m) (hq : q ≤ m)
    (bad : ((exits A Z x).filter fun v => k - (Z.card+1+freeDeg A Z v) < q).card +
      (ahead A Z P x).card < q) :
    ∃ v ∉ Z, v ∉ P ∧ A x v ∧ k+1 ≤ deg A v+t+q ∧
      Z.card+2 ≤ (ahead A Z P v).card+t := by
  have off := st.2 (q-1) (by omega)
  let U := (exits A Z x).filter fun v => k - (Z.card+1+freeDeg A Z v) < q
  have miss : ¬ offers A P x k t (q-1) ⊆ U ∪ ahead A Z P x := by
    intro sub
    have := (card_le_card sub).trans (card_union_le U _)
    unfold U at this
    omega
  obtain ⟨v,hv,n⟩ := not_subset.mp miss
  obtain ⟨_,np,pv,pay⟩ := mem_filter.mp hv
  have out : v ∉ Z := fun e => n (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,np⟩,pv⟩))
  have le : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  refine ⟨v,out,np,pv,by omega,?_⟩
  by_contra! small
  have spent := spentBound (Z:=P) (W:=Z) (v:=v) (A:=A) (D:=ahead A Z P v)
    (fun _ h j e => mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,j⟩,e⟩)
  exact n (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,out,pv⟩,by omega⟩))

theorem retainedStock (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k t m)
    (h : x ∈ Z) (out : x ∉ P) 
    (saved : D ⊆ P) :
    ∀ q ≤ m, q ≤ (((exits A Z x) \ D).filter fun v => k - (5+freeDeg A Z v) < q).card +
      (t + (Z \ P).card - 6 + (ahead A Z P x).card) := by
  intro q hq
  let e := t + (Z \ P).card - 6
  by_cases sm : q ≤ e
  · unfold e at sm; omega
  have off := st.2 (q-1-e) (by omega)
  let U := ((exits A Z x) \ D).filter fun v => k - (5+freeDeg A Z v) < q
  have sub : offers A P x k t (q-1-e) ⊆ U ∪ ahead A Z P x := by
    intro v hv
    obtain ⟨_,np,xv,pay⟩ := mem_filter.mp hv
    by_cases a : v ∈ Z
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,np⟩,xv⟩)
    have le := spentBound (Z:=P) (W:=Z) (v:=v) (A:=A) (D:=(Z \ P).erase x)
      (fun _ j n o => mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xv o,mem_sdiff.mpr ⟨j,n⟩⟩)
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨h,out⟩)] at le
    have pos := card_pos.mpr (show (Z \ P).Nonempty from ⟨x,mem_sdiff.mpr ⟨h,out⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,a,xv⟩,fun j => np (saved j)⟩,by unfold e at *;omega⟩)
  have := (card_le_card sub).trans (card_union_le U _)
  unfold U e at *
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {J : Type} [Fintype J]

theorem unionTickets (ori : ∀ x y, A x y → ¬ A y x)
    (F : J → Finset V) (cost : V → ℕ) (sz : Fintype.card J = m)
    (cuts : ∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + m)
    (real : ∀ i z, z ∈ F i → ∀ j < m, cost z ≤ j →
      k ≤ freeDeg A Z z + Z.card + 1 + j ∨
      (j+1=m ∧ m ≤ freeDeg A Z z)) :
    ∃ f : J → V, ∃ idx : J ≃ Fin m, Function.Injective f ∧
      ∀ i, f i ∈ F i ∧ (k ≤ freeDeg A (Z ∪ univ.image f) (f i) + (Z.card+m) + (idx i).val ∨
       ((idx i).val+1=m ∧ 1 ≤ freeDeg A (Z ∪ univ.image f) (f i))) := by
  obtain ⟨f,p,fi,pi,ok⟩ := (jointHall F cost m).mp cuts
  let r (i : J) : Fin m := ⟨p i,(ok i).2.2⟩
  have ri : Function.Injective r := fun _ _ e => pi (congrArg Fin.val e)
  let idx := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ri,by simp [sz]⟩)
  refine ⟨f,idx,fi,fun i => ⟨(ok i).1,?_⟩⟩
  have le := spentBound (A:=A) (v:=f i) (Z:=Z) (W:=Z ∪ univ.image f)
    (D:=(univ.erase i).image f) (by
      intro t ht nt e
      obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left nt)
      exact mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,mem_univ _⟩))
  rw [card_image_of_injective _ fi,card_erase_of_mem (mem_univ _),card_univ,sz] at le
  have eq : (idx i).val = p i := rfl
  have := (ok i).2.2
  have := real i _ (ok i).1 _ this (ok i).2.1
  omega

omit [Fintype J] in
theorem capLast (F : J → Finset V) (cost : V → ℕ)
    (pos : 0 < m) (allowed : ∀ i z, z ∈ F i → cost z < m ∨ m ≤ freeDeg A Z z)
    (real : ∀ i z, z ∈ F i → k ≤ freeDeg A Z z + Z.card + 1 + cost z)
    (cuts : ∀ S : Finset J, ∀ q < m, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + m)
    (full : ∀ S : Finset J, S.card ≤ (S.biUnion F).card) :
    (∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => min (cost z) (m-1) < q).card + m) ∧
    ∀ i z, z ∈ F i → ∀ j < m, min (cost z) (m-1) ≤ j →
      k ≤ freeDeg A Z z + Z.card + 1 + j ∨ (j+1=m ∧ m ≤ freeDeg A Z z) := by
  constructor
  · intro S q hq
    rcases lt_or_eq_of_le hq with h|rfl
    · refine (cuts S q h).trans (Nat.add_le_add_right (card_le_card ?_) _)
      intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨a,by omega⟩
    have e : (S.biUnion F).filter (fun z => min (cost z) (q-1) < q) = S.biUnion F :=
      by ext; simp; omega
    rw [e]
    exact Nat.add_le_add_right (full S) _
  intro i z h j hj le
  have := allowed i z h
  have := real i z h
  omega

omit [Fintype V] in
theorem lastLeafHall (F : J → Finset V) (w : Fin m → J) (inj : Function.Injective w)
    (pos : 0 < m)
    (top : ∀ i : Fin m, i.val+1 < m → Fintype.card J ≤ (F (w i)).card + i.val)
    (last : ∀ i : Fin m, i.val+1 = m → 1 ≤ (F (w i)).card)
    (rest : ∀ j, (∀ i, j ≠ w i) → Fintype.card J ≤ (F j).card + (m-1)) :
    ∀ S : Finset J, S.card ≤ (S.biUnion F).card := by
  let h : Fin m := ⟨m-1,by omega⟩
  let e : Fin (m-1) → Fin m := fun i => ⟨i.val,by omega⟩
  have ie : Function.Injective e := fun _ _ a => Fin.ext (congrArg (@Fin.val m) a)
  refine oneWeakHall F (w ∘ e) (inj.comp ie) (fun i => top (e i) (by simp [e];omega))
    {w h} ?_ ?_
  · intro j n
    by_cases eq : ∃ i, j = w i
    · obtain ⟨i,rfl⟩ := eq
      have ne : i ≠ h := fun a => n (mem_singleton.mpr (congrArg w a))
      have := mt Fin.ext ne
      simp only [h] at this
      have := top i (by omega)
      omega
    exact rest j (not_exists.mp eq)
  intro j hj
  rw [mem_singleton.mp hj,card_singleton]
  exact last h (by simp [h];omega)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
set_option maxHeartbeats 4000000 in
theorem turnExpands (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    {e : Fin k} (ex : e ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C)
    (F : ↥C → Finset V)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (hm : 2 ≤ C.card)
    (cuts : ∀ S : Finset ↥C, ∀ q ≤ C.card, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + C.card)
    (real : ∀ i z, z ∈ F i → ∀ j < C.card, cost z ≤ j →
      k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z +
        ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g).card + 1 + j ∨
        (j+1=C.card ∧ C.card ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z))
    (safe : ∀ f : ↥C → V, Function.Injective f → (∀ i, f i ∈ F i) →
      let I := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∪ univ.image f
      let L := Fintype.card (Leaves T)
      ((∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, i ≠ e → L ≤ freeDeg A I (g i) + C.card) ∧
       (wants T e).card ≤ freeDeg A I (g e) ∧
       ∀ i, k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) (f i) +
        ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g).card + C.card) ∨
      (C.card + (wants T e).card = L ∧ L ≤ freeDeg A I (g e) + (C.card-1))) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let Z := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g
  obtain ⟨f,idx,fi,good⟩ := unionTickets ori F cost (Fintype.card_coe C) cuts real
  let I := Z ∪ univ.image f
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
  have inside (b) (hb : b ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : G b ∈ I := by
    by_cases h : b ∈ C
    · exact mem_union_right _ (mem_image.mpr ⟨⟨b,h⟩,mem_univ _,(gf ⟨b,h⟩).symm⟩)
    exact mem_union_left _ (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,h⟩,by simp [G,h]⟩)
  have eq : Z.card + C.card = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card := by
    unfold Z
    rw [card_image_of_injOn inj,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  have room (i) (j : Leaves T) (e : T.Adj i j.val) :
      freeDeg A I (G i) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card := by
    apply card_le_card
    intro v hv
    obtain ⟨u,n,a⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨u,?_,fun b f => ?_⟩
    · intro hv
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      exact n (inside b hb)
    rw [(parents tree root).2 _ _ _ f e]
    exact a
  let L := Fintype.card (Leaves T)
  have lc : L = k - (Z.card + C.card) := by
    unfold L Leaves
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,eq]
  let Q := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G
  let w (i : Fin C.card) := leaf (idx.symm i)
  have wi : Function.Injective w := ileaf.comp idx.symm.injective
  have off (i) : w i ∉ wants T e := by
    intro h
    have he := (parents tree root).2 _ _ _ (mem_filter.mp h).2 (edge (idx.symm i))
    exact (mem_sdiff.mp ex).2 (he.symm ▸ (idx.symm i).property)
  have em : G e = g e := dif_neg (mem_sdiff.mp ex).2
  have re (j) (hj : j ∈ wants T e) : freeDeg A I (g e) ≤ (Q j).card := by
    rw [← em];exact room e j (mem_filter.mp hj).2
  have tips (i : ↥C) (j : Leaves T) (ed : T.Adj i.val j.val) :
      L ≤ (Q j).card + (idx i).val ∨
      ((idx i).val+1=C.card ∧ 1 ≤ (Q j).card) := by
    have le : freeDeg A I (G i.val) ≤ (Q j).card := room _ j ed
    rw [gf] at le
    have h := (good i).2
    change k ≤ freeDeg A I (f i) + (Z.card+C.card) + (idx i).val ∨
      ((idx i).val+1=C.card ∧ 1 ≤ freeDeg A I (f i)) at h
    omega
  refine ⟨G,ok.1,ok.2,?_⟩
  rcases safe f fi (fun i => (good i).1) with ⟨cent,weak,normal⟩|⟨full,high⟩
  · have all (i : ↥C) (j : Leaves T) (ed : T.Adj i.val j.val) : L ≤ (Q j).card + (idx i).val := by
      rcases tips i j ed with h|⟨last,_⟩
      · exact h
      have cost' : k ≤ freeDeg A Z (f i) + Z.card + C.card := normal i
      have le := spentBound (A:=A) (v:=f i) (Z:=Z) (W:=I)
        (D:=(univ.erase i).image f) (by
          intro t ht nt a
          obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left nt)
          exact mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl;exact ori _ _ a a,mem_univ _⟩))
      rw [card_image_of_injective _ fi,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe] at le
      have h : freeDeg A I (G i.val) ≤ (Q j).card := room _ j ed
      rw [gf] at h
      omega
    refine oneWeakHall Q w wi ?_ (wants T e) ?_ (fun j hj => weak.trans (re j hj))
    · intro i
      simpa only [w,Equiv.apply_symm_apply] using all _ _ (edge (idx.symm i))
    intro j nj
    have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,ed⟩ := (root j.val).cases_tail.resolve_left jr
    by_cases ci : i ∈ C
    · exact (all ⟨i,ci⟩ j ed).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    have ne : i ≠ e := by rintro rfl; exact nj (mem_filter.mpr ⟨mem_univ _,ed⟩)
    have base : L ≤ freeDeg A I (g i) + C.card := cent i
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,ed⟩,ci⟩) ne
    have h := room _ j ed
    rw [show G i = g i from dif_neg ci] at h
    exact base.trans (Nat.add_le_add_right h _)
  have top (i) : L ≤ (Q (w i)).card + i.val ∨
      (i.val+1=C.card ∧ 1 ≤ (Q (w i)).card) := by
    simpa only [w,Equiv.apply_symm_apply] using tips _ _ (edge (idx.symm i))
  refine lastLeafHall Q w wi (by omega) ?_ ?_ ?_
  · intro i hi
    exact (top i).resolve_right (by omega)
  · intro i hi
    have : C.card + (wants T e).card = L := full
    change 1 ≤ (Q (w i)).card
    have := top i
    omega
  intro j nj
  have sub' : univ.image w ⊆ (wants T e)ᶜ := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_compl.mpr (off i)
  have eq' : univ.image w = (wants T e)ᶜ := by
    refine eq_of_subset_of_card_le sub' ?_
    rw [card_compl,card_image_of_injective _ wi,card_univ,Fintype.card_fin]
    omega
  have hj : j ∈ wants T e := by
    by_contra n
    obtain ⟨i,_,h⟩ := mem_image.mp (eq'.symm ▸ mem_compl.mpr n : j ∈ univ.image w)
    exact nj i h.symm
  exact high.trans (Nat.add_le_add_right (re _ hj) _)
end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {P : Finset V} {b c d : V}

theorem pivotFour (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k 4 m)
    (choose : ∀ y ∉ ({x,b,c,d} : Finset V), A x y → A y c → A y d →
      k ≤ deg A y + m + 2 → deg A b ≤ deg A y) :
    fourCredit A {x,b,c,d} k m x 4 := by
  let Z : Finset V := {x,b,c,d}
  intro q hq
  by_cases sm : q ≤ 4
  · omega
  let U := (exits A Z x).filter fun v => k - (5+freeDeg A Z v) < q
  have zle : ({c,d} : Finset V).card ≤ 2 := by
    simpa using card_insert_le c ({d} : Finset V)
  by_cases low : deg A b + q + 1 < k
  · have off := st.2 (q-3) (by omega)
    have sub : offers A P x k 4 (q-3) ⊆ U ∪ {c,d} := by
      intro y hy
      obtain ⟨i,_,xy,pay⟩ := mem_filter.mp hy
      have le : freeDeg A P y ≤ deg A y :=
        card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
      have nb : y ≠ b := by rintro rfl; omega
      have nx : y ≠ x := by rintro rfl; exact ori _ _ xy xy
      by_cases e : y ∈ Z
      · exact mem_union_right _ (by unfold Z at e; simp_all only [mem_insert,mem_singleton];tauto)
      have spent := spentBound (Z:=P) (W:=Z) (D:={b,c,d}) (v:=y) (A:=A) (by
        intro z hz _ yz
        exact (mem_insert.mp hz).resolve_left (by rintro rfl;exact ori _ _ xy yz))
      have k' := card_insert_le b ({c,d} : Finset V)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨i,e,xy⟩,by omega⟩)
    exact show q ≤ U.card + 4 from by
      have := (card_le_card sub).trans (card_union_le U _)
      omega
  have off := st.2 (q-2) (by omega)
  have sub : offers A P x k 4 (q-2) ⊆ U ∪ {b,c,d} := by
    intro y hy
    obtain ⟨i,_,xy,pay⟩ := mem_filter.mp hy
    have nx : y ≠ x := by rintro rfl; exact ori _ _ xy xy
    by_cases e : y ∈ Z
    · exact mem_union_right _ ((mem_insert.mp e).resolve_left nx)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨i,e,xy⟩,?_⟩)
    by_contra! bad
    have le : freeDeg A P y ≤ deg A y :=
      card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
    have no := ori _ _ xy
    have full (u w : V) (cover : ∀ t ∈ Z, A y t → t ∈ ({u,w} : Finset V)) : False := by
      have := spentBound (Z:=P) (W:=Z) (v:=y) (A:=A) (D:={u,w}) (fun t h _ => cover t h)
      have h := card_insert_le u ({w} : Finset V)
      rw [card_singleton] at h
      omega
    have yc : A y c := by
      by_contra n
      apply full b d
      unfold Z
      simp only [mem_insert,mem_singleton];grind
    have yd : A y d := by
      by_contra n
      apply full b c
      unfold Z
      simp only [mem_insert,mem_singleton];grind
    have mb := choose y e xy yc yd (by omega)
    have spent := spentBound (Z:=∅) (W:=Z) (D:={b,c,d}) (v:=y) (A:=A) (by
      intro z hz _ yz
      exact (mem_insert.mp hz).resolve_left (by rintro rfl;exact ori _ _ xy yz))
    have hh : freeDeg A ∅ y = deg A y := by simp [freeDeg,deg]
    have k' := card_insert_le b ({c,d} : Finset V)
    omega
  have k' := card_insert_le b ({c,d} : Finset V)
  exact show q ≤ U.card + 4 from by
    have := (card_le_card sub).trans (card_union_le U _)
    omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {b c d : V}

set_option maxHeartbeats 1500000 in
omit [Fintype V] in
theorem rotateThree
    (arc : A x y ∨ A x z ∨ A y x ∨ A y z ∨ A z x ∨ A z y)
    (D : V → ℕ)
    (dx : D x ≤ 3) (nx : ¬ A x y → ¬ A x z → D x ≤ 1)
    (one : ¬ A x y ∨ ¬ A x z → D x ≤ 2)
    (dy : D y ≤ 1) (ny : ¬ A y z → D y = 0) (dz : D z = 0) :
    ∃ b c d, ((b=x ∧ c=y ∧ d=z) ∨ (b=x ∧ c=z ∧ d=y) ∨
      (b=y ∧ c=x ∧ d=z) ∨ (b=y ∧ c=z ∧ d=x) ∨
      (b=z ∧ c=x ∧ d=y) ∨ (b=z ∧ c=y ∧ d=x)) ∧
      A b c ∧ D b ≤ 3 ∧ D c ≤ 1 ∧ D d ≤ 1 ∧ (D c = 0 ∨ D d = 0) ∧
      (2 < D b → A b d) := by
  by_cases xy : A x y
  · by_cases xz : A x z
    · exact ⟨x,y,z,by simp,xy,dx,dy,by omega,.inr dz,fun _ => xz⟩
    exact ⟨x,y,z,by simp,xy,dx,dy,by omega,.inr dz,by grind⟩
  by_cases xz : A x z
  · exact ⟨x,z,y,by simp,xz,dx,by omega,dy,.inl dz,by grind⟩
  have le := nx xy xz
  by_cases yx : A y x
  · exact ⟨y,x,z,by simp,yx,by omega,le,by omega,.inr dz,by omega⟩
  by_cases yz : A y z
  · exact ⟨y,z,x,by simp,yz,by omega,by omega,le,.inl dz,by omega⟩
  by_cases zx : A z x
  · exact ⟨z,x,y,by simp,zx,by omega,le,dy,.inr (ny yz),by omega⟩
  exact ⟨z,y,x,by simp,by grind,by omega,dy,le,.inl (ny yz),by omega⟩

theorem mixedCredits {j h g i r s b c d : ℕ}
    (pc : 0 < h) (pd : 0 < g)
    (hc : c ≤ 1) (hd : d ≤ 1) (zero : c = 0 ∨ d = 0)
    (hb : b ≤ h+g)
    (oj : i = 0 ∨ i = j) (oh : r = 0 ∨ r = h) (og : s = 0 ∨ s = g)
    (active : 0 < i+r+s) :
    (0 < i ∧ b + i+r+s ≤ j+h+g) ∨
    (0 < r ∧ c + i+r+s ≤ j+h+g) ∨
    (0 < s ∧ d + i+r+s ≤ j+h+g) := by
  omega

theorem rootCredits {j h g i r s b c d : ℕ}
    (pc : 0 < h) (pd : 2 ≤ g)
    (hc : c ≤ 2) (hd : d = 0) (hb : b ≤ h+g)
    (oj : i = 0 ∨ i = j) (oh : r = 0 ∨ r = h) (og : s = 0 ∨ s = g)
    (active : 0 < i+r+s) :
    (0 < i ∧ b + i+r+s ≤ j+h+g) ∨
    (0 < r ∧ c + i+r+s ≤ j+h+g) ∨
    (0 < s ∧ d + i+r+s ≤ j+h+g) := by
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

set_option maxHeartbeats 1500000 in
theorem forkStockOne (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 0 < m) (room : m+4 ≤ k) :
    ∃ (B : Finset V) (f : V → ℕ), Ordered A B f k 3 m ∧
      (∀ x ∈ B, k ≤ deg A x + 3) ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, A a b ∧ A b c ∧ A a d ∧
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        NiceOne A f a b c d := by
  obtain ⟨B,f,ord,hard⟩ := orderedPool ori chi (t:=3) (by decide) hm (by omega)
  have high (x) (hx : x ∈ B) := totalDegree (ord.2 x hx)
  let H x y := x ∈ B ∧ y ∈ B ∧ A x y
  have anti : ∀ x y, H x y → ¬ H y x := fun _ _ h g => ori _ _ h.2.2 g.2.2
  have hp : ¬ Paint H univ 3 := by
    rintro ⟨g,l,p⟩
    exact hard ⟨g,fun i _ => l i (mem_univ _),
      fun i hi j hj a => p i (mem_univ _) j (mem_univ _) ⟨hi,hj,a⟩⟩
  obtain ⟨a,b,c,d,⟨ha,hb,ab⟩,⟨_,hc,bc⟩,⟨_,hd,ad⟩,bd,cd,ok⟩ :=
    orderedOne anti f hp
  refine ⟨B,f,ord,high,a,ha,b,hb,c,hc,d,hd,ab,bc,ad,?_,?_⟩
  · grind
  simpa only [NiceOne,EarlyArc,H,ha,hb,hc,hd,true_and] using ok

set_option maxHeartbeats 1500000 in
theorem forkStockTwo (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 0 < m) (room : m+4 ≤ k) :
    ∃ (B : Finset V) (f : V → ℕ), Ordered A B f k 4 m ∧
      (∀ x ∈ B, k ≤ deg A x + 3) ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, A a b ∧ A b c ∧ A b d ∧
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        NiceTwo A f a c d := by
  obtain ⟨B,f,ord,hard,tall,_⟩ := rankedTall (fun _ => 0) ori chi (t:=4) (by decide) hm room
  have high (x) (hx : x ∈ B) : k ≤ deg A x + 3 := by
    have le : freeDeg A (beforeSet B f x) x ≤ deg A x :=
      card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
    have := tall _ hx
    omega
  let H x y := x ∈ B ∧ y ∈ B ∧ A x y
  have anti : ∀ x y, H x y → ¬ H y x := fun _ _ h g => ori _ _ h.2.2 g.2.2
  have hp : ¬ Paint H univ 4 := by
    rintro ⟨g,l,p⟩
    exact hard ⟨g,fun i _ => l i (mem_univ _),
      fun i hi j hj a => p i (mem_univ _) j (mem_univ _) ⟨hi,hj,a⟩⟩
  obtain ⟨a,b,c,d,⟨ha,hb,ab⟩,⟨_,hc,bc⟩,⟨_,hd,ad⟩,cd,ok⟩ :=
    orderedTwo anti f hp
  refine ⟨B,f,ord,high,a,ha,b,hb,c,hc,d,hd,ab,bc,ad,?_,?_⟩
  · grind
  simpa only [NiceTwo,EarlyArc,H,ha,hb,hc,hd,true_and] using ok

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

noncomputable def rootPrice (A : V → V → Prop) (Z : Finset V) (a : V) (k m l : ℕ) (v : V) :=
  if k ≤ deg A a + 3 ∧ 0 < l ∧ l+4+2*m=k ∧ A v a ∧ m ≤ freeDeg A Z v then
    min (k - (5 + freeDeg A Z v)) (m-1) else k - (5 + freeDeg A Z v)

def TicketLoss (A : V → V → Prop) (Z : Finset V) (a : V) (k m l : ℕ) (x : V) (δ : ℕ) :=
  ∀ q ≤ m, q ≤ ((exits A Z x).filter fun v => rootPrice A Z a k m l v < q).card + δ

theorem priceLE {a v : V} {l : ℕ} :
    rootPrice A Z a k m l v ≤ k - (5 + freeDeg A Z v) := by
  unfold rootPrice;split <;> omega

theorem ticketOfFour {a : V} {l δ : ℕ} (h : fourCredit A Z k m x δ) :
    TicketLoss A Z a k m l x δ := by
  intro q hq
  refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,priceLE.trans_lt (mem_filter.mp hy).2⟩

set_option maxHeartbeats 2000000 in
theorem rootTransfer {P D : Finset V} {p a b c r : V} (high : k ≤ deg A r + 3) (pos : r = a ∨ r = c) {δ : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    {l : ℕ} (room : l+4+2*m ≤ k) (st : Stock A P p k 3 m) (eq : Z = {p,a,b,c}) (cap : D.card ≤ δ)
    (loss : ∀ t ∈ Z, t ∉ P → A p t → t ∈ D) :
    TicketLoss A Z r k m l p δ ∨
    ∃ v ∉ Z, A p v ∧ (l = 0 ∨ l+4+m ≤ deg A v + 1) ∧
      a ∉ P ∧ b ∉ P ∧ c ∉ P ∧ A v a ∧ A v b ∧ A v c := by
  by_cases ok : TicketLoss A Z r k m l p δ
  · exact .inl ok
  right
  unfold TicketLoss at ok
  push Not at ok
  obtain ⟨q,hq,bad⟩ := ok
  have hi := st.2 (q-1) (by omega)
  let U := (exits A Z p).filter fun v => rootPrice A Z r k m l v < q
  have miss : ¬ offers A P p k 3 (q-1) ⊆ U ∪ D := by
    intro t
    have := (card_le_card t).trans (card_union_le U D)
    unfold U at this;omega
  obtain ⟨v,hv,n⟩ := not_subset.mp miss
  obtain ⟨_,np,pv,pay⟩ := mem_filter.mp hv
  have out : v ∉ Z := fun e => n (mem_union_right _ (loss v e np pv))
  have le : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have misscost : q ≤ rootPrice A Z r k m l v := by
    by_contra! h
    exact n (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,out,pv⟩,h⟩))
  have lim := priceLE (A:=A) (Z:=Z) (a:=r) (l:=l) (k:=k) (m:=m) (v:=v)
  have large (i j : V) (cover : ∀ t ∈ Z, t ∉ P → A v t → t ∈ ({i,j} : Finset V)) :
      False := by
    have spent := spentBound cover
    have cc := card_insert_le i ({j} : Finset V)
    rw [card_singleton] at cc
    omega
  have := ori _ _ pv
  have aa := large b c
  have bb := large a c
  have cc := large a b
  rw [eq] at aa bb cc
  simp only [mem_insert,mem_singleton] at aa bb cc
  have all : (a ∉ P ∧ A v a) ∧ (b ∉ P ∧ A v b) ∧ (c ∉ P ∧ A v c) := by
    refine ⟨?_,?_,?_⟩
    · by_contra g;apply aa;grind
    · by_contra g;apply bb;grind
    by_contra g;apply cc;grind
  refine ⟨v,out,pv,?_,by tauto⟩
  by_contra! small
  have spent := spentBound (Z:=P) (W:=Z) (D:={a,b,c}) (v:=v) (A:=A) (by
    intro i hi _ vi
    rw [eq] at hi
    exact (mem_insert.mp hi).resolve_left (by rintro rfl;exact ori _ _ pv vi))
  have cc := card_insert_le a ({b,c} : Finset V)
  have dd := card_insert_le b ({c} : Finset V)
  rw [card_singleton] at dd
  have hvr : A v r := by rcases pos with rfl|rfl <;> tauto
  unfold rootPrice at misscost
  rw [if_pos (show k ≤ deg A r + 3 ∧ 0 < l ∧ l+4+2*m=k ∧ A v r ∧ m ≤ freeDeg A Z v from ⟨high,by omega,by omega,hvr,by omega⟩)] at misscost
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

def OneSite (A : V → V → Prop) (k m l : ℕ) :=
  ∃ a b c d, A a b ∧ A b c ∧ A a d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (l = 0 ∨ l+4+m ≤ deg A a + 1) ∧
    k ≤ deg A b + 3 ∧ k ≤ deg A c + 3 ∧ k ≤ deg A d + 3 ∧
    ∃ i j, TicketLoss A {a,b,c,d} a k m l c i ∧ TicketLoss A {a,b,c,d} a k m l d j ∧
      i ≤ 1 ∧ j ≤ 1 ∧ (i = 0 ∨ j = 0)

variable {B : Finset V} {f : V → ℕ} {l : ℕ}

theorem smallLoss {P D E : Finset V} {δ : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k 3 m)
    (loss : ∀ i ∈ Z, i ∉ P → A x i → i ∈ D)
    (drop : ∀ i ∈ Z, i ∉ P → i ≠ x → i ∈ E)
    (bound : 3+E.card-5+D.card ≤ δ) : fourCredit A Z k m x δ := by
  have sc := positionStock (Z:=Z) (e:=E.card) st loss (fun v _ e =>
    spentBound (fun i hi n vi => drop i hi n (by rintro rfl;exact ori _ _ e vi)))
  exact fun q h => (sc q h).trans (Nat.add_le_add_left bound _)

set_option maxHeartbeats 2500000 in
theorem placeOrdered (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : f x < f y) (yz : f y < f z)
    (arc : A x y ∨ A x z ∨ A y x ∨ A y z ∨ A z x ∨ A z y)
    (vx : A u x) (vy : A u y) (vz : A u z)
    (pay : l = 0 ∨ l+4+m ≤ deg A u + 1) : OneSite A k m l := by
  let Z : Finset V := {u,x,y,z}
  have nx := ori _ _ vx
  have ny := ori _ _ vy
  have nz := ori _ _ vz
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have pm : x ∈ beforeSet B f y := mem_filter.mpr ⟨hx,xy⟩
  have pn : x ∈ beforeSet B f z := mem_filter.mpr ⟨hx,xy.trans yz⟩
  have po : y ∈ beforeSet B f z := mem_filter.mpr ⟨hy,yz⟩
  have cz : fourCredit A Z k m z 0 := by
    apply smallLoss (D:=∅) (E:={u}) ori (ord.2 z hz)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    simp
  have cy : fourCredit A Z k m y 1 := by
    apply smallLoss (D:={z}) (E:={u,z}) ori (ord.2 y hy)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_singleton]
  have mx := totalDegree (ord.2 _ hx)
  have my := totalDegree (ord.2 _ hy)
  have mz := totalDegree (ord.2 _ hz)
  have build (b c d : V) (eq : Z = {u,b,c,d})
      (perm : b ∈ ({x,y,z} : Finset V) ∧ c ∈ ({x,y,z} : Finset V) ∧ d ∈ ({x,y,z} : Finset V))
      (sep : b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (bc : A b c) (i j : ℕ) (p : fourCredit A Z k m c i) (q : fourCredit A Z k m d j)
      (hi : i ≤ 1) (hj : j ≤ 1) (e : i = 0 ∨ j = 0) : OneSite A k m l := by
    simp only [mem_insert,mem_singleton] at perm
    refine ⟨u,b,c,d,?_,bc,?_,?_,pay,?_,?_,?_,i,j,?_,?_,hi,hj,e⟩
    all_goals first | rw [← eq];apply ticketOfFour;assumption | grind
  by_cases a : A x y
  · exact build x y z rfl (by simp) (by grind) a 1 0 cy cz le_rfl (by decide) (.inr rfl)
  by_cases b : A x z
  · exact build x z y (by ext; simp [Z];tauto) (by simp) (by grind) b 0 1 cz cy
      (by decide) le_rfl (.inl rfl)
  have cx : fourCredit A Z k m x 1 := by
    apply smallLoss (D:=∅) (E:={u,y,z}) ori (ord.2 x hx)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_insert_of_notMem (by simp;grind),card_pair (by grind),card_empty]
  by_cases c : A y x
  · exact build y x z (by ext; simp [Z];tauto) (by simp) (by grind) c 1 0 cx cz
      le_rfl (by decide) (.inr rfl)
  by_cases d : A y z
  · exact build y z x (by ext; simp [Z];tauto) (by simp) (by grind) d 0 1 cz cx
      (by decide) le_rfl (.inl rfl)
  have cy' : fourCredit A Z k m y 0 := by
    apply smallLoss (D:=∅) (E:={u,z}) ori (ord.2 y hy)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_empty]
  by_cases e : A z x
  · exact build z x y (by ext; simp [Z];tauto) (by simp) (by grind) e 1 0 cx cy'
      le_rfl (by decide) (.inr rfl)
  exact build z y x (by ext; simp [Z];tauto) (by simp) (by grind) (by tauto) 0 1 cy' cx
    (by decide) le_rfl (.inl rfl)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {B : Finset V} {f : V → ℕ} {l : ℕ}

set_option maxHeartbeats 2500000 in
theorem permuteOne (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 m)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (arc : A x y) (vx : A u x) (vy : A u y) (vz : A u z)
    (pay : l = 0 ∨ l+4+m ≤ deg A u + 1) : OneSite A k m l := by
  have i : f x ≠ f y := fun e => xy (ord.1 hx hy e)
  have j : f x ≠ f z := fun e => xz (ord.1 hx hz e)
  have k' : f y ≠ f z := fun e => yz (ord.1 hy hz e)
  by_cases g : f x < f y ∧ f y < f z
  · exact placeOrdered ori ord hx hy hz g.1 g.2 (by grind only) vx vy vz pay
  by_cases g : f x < f z ∧ f z < f y
  · exact placeOrdered ori ord hx hz hy g.1 g.2 (by grind only) vx vz vy pay
  by_cases g : f y < f x ∧ f x < f z
  · exact placeOrdered ori ord hy hx hz g.1 g.2 (by grind only) vy vx vz pay
  by_cases g : f y < f z ∧ f z < f x
  · exact placeOrdered ori ord hy hz hx g.1 g.2 (by grind only) vy vz vx pay
  by_cases g : f z < f x ∧ f x < f y
  · exact placeOrdered ori ord hz hx hy g.1 g.2 (by grind only) vz vx vy pay
  exact placeOrdered ori ord hz hy hx (by omega) (by omega) (by grind only) vz vy vx pay

set_option maxHeartbeats 2500000 in
theorem laterList {a b p r : V} (high : k ≤ deg A r + 3) (pos : r=a ∨ r=p)
    (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 m)
    (room : l+4+2*m ≤ k) (hx : x ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (_hp : p ∈ B) (px : A p x) (eq : Z = {x,a,b,p})
    (turn : ∀ v, A v a → A v b → A v p → (l = 0 ∨ l+4+m ≤ deg A v + 1) → OneSite A k m l)
    (bad : ¬ OneSite A k m l) :
    TicketLoss A Z r k m l x
      ((if EarlyArc A f x a then 1 else 0)+(if EarlyArc A f x b then 1 else 0)) := by
  let D := (if EarlyArc A f x a then {a} else ∅ : Finset V) ∪
    (if EarlyArc A f x b then {b} else ∅ : Finset V)
  have bd : D.card ≤ (if EarlyArc A f x a then 1 else 0)+(if EarlyArc A f x b then 1 else 0) := by
    refine (card_union_le _ _).trans ?_
    split_ifs <;> simp
  have step (y) (hy : y ∈ B) (n : y ∉ beforeSet B f x) (e : A x y) : EarlyArc A f x y := by
    have ne : x ≠ y := by rintro rfl;exact ori _ _ e e
    have neq : f x ≠ f y := fun h => ne (ord.1 hx hy h)
    have nn : ¬ f y < f x := fun h => n (mem_filter.mpr ⟨hy,h⟩)
    exact ⟨e,by omega⟩
  refine (rootTransfer high pos ori room (ord.2 x hx) eq bd ?_).resolve_right ?_
  swap
  · rintro ⟨v,_,_,pay,_,_,_,va,vb,vp⟩
    exact bad (turn _ va vb vp pay)
  intro i hi n e
  rw [eq] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (ori _ _ e e).elim
  · exact mem_union_left _ (by rw [if_pos (step _ ha n e)];simp)
  · exact mem_union_right _ (by rw [if_pos (step _ hb n e)];simp)
  exact (ori _ _ px e).elim

set_option maxHeartbeats 2500000 in
theorem initialOne (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 2 ≤ m) (room : l+4+2*m ≤ k) : OneSite A k m l := by
  obtain ⟨B,f,ord,tall,a,ha,b,hb,c,hc,d,hd,ab,bc,ad,sep,nice⟩ :=
    forkStockOne ori chi (m:=m) (by omega) (by omega)
  by_contra bad
  let Z : Finset V := {a,b,c,d}
  have i := laterList (Z:=Z) (r:=a) (tall a ha) (.inl rfl) ori ord room hc ha hd hb bc
    (by ext; simp [Z];tauto) (fun v va vd vb pay =>
      permuteOne ori ord ha hb hd (by grind only) (by grind only) (by grind only) ab va vb vd pay) bad
  have j := laterList (Z:=Z) (r:=a) (tall a ha) (.inr rfl) ori ord room hd hb hc ha ad
    (by ext; simp [Z];tauto) (fun v vb vc va pay =>
      permuteOne ori ord ha hb hc (by grind only) (by grind only) (by grind only) ab va vb vc pay) bad
  have hi := tall a ha
  refine bad ⟨a,b,c,d,ab,bc,ad,sep,.inr (by omega),tall _ hb,tall _ hc,tall _ hd,_,_,i,j,?_⟩
  unfold NiceOne at nice
  split_ifs <;> grind only

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {J : Type} [Fintype J] {b c d : V} {l i j : ℕ}

omit [Fintype V] in
theorem twinCuts (F : J → Finset V) (cost : V → ℕ)
    (sz : Fintype.card J = m)
    (block : ∀ u q, q ≤ m → q ≤ ((F u).filter fun z => cost z < q).card + 1)
    (all : ∀ q ≤ m, q ≤ ((univ.biUnion F).filter fun z => cost z < q).card) :
    ∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + m := by
  intro S q hq
  by_cases e : S = univ
  · subst S
    rw [card_univ,sz,Nat.add_comm]
    exact Nat.add_le_add_right (all q hq) _
  by_cases ne : S.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have sm := card_lt_card (ssubset_univ_iff.mpr e)
    rw [card_univ,sz] at sm
    have sub : F u ⊆ S.biUnion F := fun _ h => mem_biUnion.mpr ⟨u,hu,h⟩
    have := card_le_card (filter_subset_filter (fun z => cost z < q) sub)
    have := block u q hq
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega

theorem rootPayment {a : V} (ori : ∀ x y, A x y → ¬ A y x)
    (h : a ∈ Z) (sz : Z.card = 4) (hm : 2 ≤ m) (room : l+4+2*m ≤ k)
    (da : l = 0 ∨ l+4+m ≤ deg A a + 1)
    (hi : ∀ v ∈ Z, v ≠ a → k ≤ deg A v + 3)
    (g : J → V) (num : Fintype.card J = m)
    (ticket : ∀ i, k > freeDeg A Z (g i) + 4 + m →
      k ≤ deg A a + 3 ∧ 0 < l ∧ l+4+2*m=k ∧ A (g i) a) :
    let I := Z ∪ univ.image g
    ((∀ v ∈ Z, v ≠ a → k-4-m ≤ freeDeg A I v + m) ∧
      l ≤ freeDeg A I a ∧ ∀ i, k ≤ freeDeg A Z (g i) + 4 + m) ∨
      (m + l = k-4-m ∧ k-4-m ≤ freeDeg A I a + (m-1)) := by
  intro I
  have bound : I.card ≤ 4+m := by
    have cu : (univ.image g).card ≤ m := card_image_le.trans (by rw [card_univ,num])
    exact (card_union_le _ _).trans (by omega)
  have degree (v) (hv : v ∈ Z) : deg A v + 1 ≤ freeDeg A I v + I.card :=
    outside ori I (mem_union_left _ hv) 1 (.inl rfl)
  have deg1 := degree _ h
  by_cases normal : ∀ i, k ≤ freeDeg A Z (g i) + 4 + m
  · left
    refine ⟨?_,by omega,normal⟩
    intro v hv ne
    have := degree _ hv
    have := hi _ hv ne
    omega
  obtain ⟨i,bad⟩ := not_forall.mp normal
  obtain ⟨high,_,eq,pa⟩ := ticket i (by omega)
  have e := outside ori I (mem_union_left _ h) 2
    (.inr ⟨rfl,g i,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),pa⟩)
  change deg A a + 2 ≤ freeDeg A I a + I.card at e
  right;omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
set_option maxHeartbeats 4000000 in
theorem expandFirst (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : SplitTips T r s t₀ d C false)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  change T.Adj r d at arm
  have sz := shape.size
  have core := shape.core
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 4+C.card := by
    have eq := card_sdiff_add_card_eq_card shape.sub
    rw [core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2] at eq
    exact eq.symm
  have lc : Fintype.card (Leaves T) = k-4-C.card := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,count];omega
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  have term : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := shape.cover _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have pick (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (term _ i.property j e)⟩,e⟩
  choose leaf edge using pick
  have inj : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (uniq _ _ _ h (edge j))
  have room : (wants T r).card + 4 + 2*C.card ≤ k := by
    have le := card_le_card_of_injOn leaf (s:=univ) (t:=(wants T r)ᶜ)
      (by intro i _;apply mem_compl.mpr;intro h
          exact (off i i.property).1 (uniq _ _ _ (edge i) (mem_filter.mp h).2)) inj.injOn
    rw [card_univ,Fintype.card_coe,card_compl,lc] at le
    omega
  obtain ⟨a,b,c,w,ab,bc,aw,n,da,db,dc,dw,i,j,cc,ww,ii,jj,zero⟩ :=
    initialOne ori chi sz room
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  let cost := rootPrice A Z a k C.card (wants T r).card
  let U v := (exits A Z v).filter fun z => cost z < C.card
  let F (i : ↥C) := U (if T.Adj d i.val then w else c)
  have clip (v) (q) (hq : q ≤ C.card) (δ)
      (h : TicketLoss A Z a k C.card (wants T r).card v δ) :
      q ≤ ((U v).filter fun z => cost z < q).card + δ := by
    refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro z hz
    obtain ⟨hh,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,le.trans_le hq⟩,le⟩
  refine turnExpands ori hk tree root C shape.sub term g ?_ ?_ (e:=r) (by rw [core];simp)
    F ?_ cost sz ?_ ?_ ?_
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc

    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp (mem_filter.mp hp).1
    refine ⟨out,?_⟩
    intro j ed
    have := shape.cover _ i.property
    change A (if T.Adj d i.val then w else c) p at e
    grind
  · refine twinCuts F cost (by simp) ?_ ?_
    · intro u q hq
      unfold F;split
      · exact (clip w q hq j ww).trans (Nat.add_le_add_left jj _)
      exact (clip c q hq i cc).trans (Nat.add_le_add_left ii _)
    intro q hq
    have subU : U c ∪ U w ⊆ univ.biUnion F := by
      obtain ⟨u,hu,eu⟩ := shape.first
      obtain ⟨v,hv,ev⟩ := shape.last
      have nu : ¬ T.Adj d u := fun e => sep.2.2.2.2.2 (uniq _ _ _ eu e)
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_biUnion.mpr ⟨⟨u,hu⟩,mem_univ _,by simpa [F,nu] using h⟩
      exact mem_biUnion.mpr ⟨⟨v,hv⟩,mem_univ _,by simpa [F,ev] using h⟩
    rcases zero with rfl|rfl
    · exact (clip c q hq 0 cc).trans (by
        rw [Nat.add_zero]
        exact card_le_card (filter_subset_filter _ (subset_union_left.trans subU)))
    exact (clip w q hq 0 ww).trans (by
      rw [Nat.add_zero]
      exact card_le_card (filter_subset_filter _ (subset_union_right.trans subU)))
  · intro u z _ j' hj le
    rw [im,show Z.card = 4 from H]
    unfold cost rootPrice at le
    split at le <;> omega
  intro p _ fp
  simp only [im,lc]
  have help := rootPayment (Z:=Z) ori (a:=a) (by simp [Z]) H sz room da
    (by intro v hv ne; simp only [Z,mem_insert,mem_singleton] at hv;grind) p
    (Fintype.card_coe C) (by
      intro y bad
      have e : cost (p y) < C.card := (mem_filter.mp (fp y)).2
      unfold cost rootPrice at e
      split at e
      · tauto
      omega)
  rcases help with ⟨hi,ex,real⟩|ex
  · left
    rw [gr,show Z.card = 4 from H]
    refine ⟨?_,ex,real⟩
    intro v hv ne
    apply hi
    · rw [← im];exact mem_image_of_mem _ hv
    rw [← gr]
    rw [core] at hv
    simp only [mem_insert,mem_singleton] at hv
    grind
  right
  rw [gr]
  exact ex
end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {B D P : Finset V} {f : V → ℕ} {l : ℕ}

noncomputable def forkFee (A : V → V → Prop) (Z : Finset V) (b : V) (k m l : ℕ) (v : V) :=
  if k ≤ deg A b + 3 ∧ 0 < l ∧ l+4+2*m=k ∧ m ≤ freeDeg A Z v then
    min (k - (5 + freeDeg A Z v)) (m-1) else k - (5 + freeDeg A Z v)

def SideLoss (A : V → V → Prop) (Z D : Finset V) (b : V) (k m l : ℕ) (x : V) (δ : ℕ) :=
  ∀ q ≤ m, q ≤ (((exits A Z x) \ D).filter fun v => forkFee A Z b k m l v < q).card + δ

def MiddlePay (A : V → V → Prop) (Z D : Finset V) (b : V) (m l : ℕ) :=
  l=0 ∨ l+4+m ≤ deg A b + 2 ∨ (l=1 ∧ ∃ v ∈ D, v ∉ Z ∧ A b v)

def TwoSite (A : V → V → Prop) (k m l : ℕ) :=
  ∃ a b c d D, A a b ∧ A b c ∧ A b d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    MiddlePay A {a,b,c,d} D b m l ∧
    k ≤ deg A a + 3 ∧ k ≤ deg A c + 3 ∧ k ≤ deg A d + 3 ∧
    SideLoss A {a,b,c,d} D b k m l c 0 ∧ SideLoss A {a,b,c,d} D b k m l d 2

theorem positionSide (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k 4 m)
    (h : x ∈ Z) (out : x ∉ P) (saved : D ⊆ P) {b : V} {δ : ℕ}
    (cap : 4 + (Z \ P).card - 6 + (ahead A Z P x).card ≤ δ) :
    SideLoss A Z D b k m l x δ := by
  intro q hq
  refine (retainedStock ori st h out saved q hq).trans (Nat.add_le_add (card_le_card ?_) cap)
  intro y hy
  obtain ⟨hh,cost⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hh,by unfold forkFee;split <;> omega⟩

set_option maxHeartbeats 2000000 in
theorem placeTwo (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 4 m) (hi : ∀ i ∈ B, k ≤ deg A i + 3)
    (hx : x ∈ B) (xv : A x u) (pool : D ⊆ B) (later : ∀ y ∈ D, f x < f y ∧ A u y)
    (size : 2 ≤ D.card) (pay : l=0 ∨ l+4+m ≤ deg A u + 2 ∨ (l=1 ∧ 3 ≤ D.card)) :
    TwoSite A k m l := by
  obtain ⟨c,hc,mc⟩ := exists_max_image D f (card_pos.mp (by omega))
  have ce := card_erase_of_mem hc
  obtain ⟨d,hd,md⟩ := exists_max_image (D.erase c) f (card_pos.mp (by omega))
  obtain ⟨dc,dd⟩ := mem_erase.mp hd
  have lt (y) (hy : y ∈ D.erase c) : f y < f c :=
    lt_of_le_of_ne (mc y (mem_erase.mp hy).2)
      (fun e => (mem_erase.mp hy).1 (ord.1 (pool (mem_erase.mp hy).2) (pool hc) e))
  let Z : Finset V := {x,u,c,d}
  let R := (D.erase c).erase d
  have sc : R ⊆ beforeSet B f c := fun _ h => mem_filter.mpr
    ⟨pool (mem_erase.mp (mem_erase.mp h).2).2,lt _ (mem_erase.mp h).2⟩
  have sd : R ⊆ beforeSet B f d := by
    intro v hv
    obtain ⟨n,j⟩ := mem_erase.mp hv
    have bv := pool (mem_erase.mp j).2
    exact mem_filter.mpr ⟨bv,lt_of_le_of_ne (md _ j) (fun e => n (ord.1 bv (pool dd) e))⟩
  obtain ⟨xc,uc⟩ := later c hc
  obtain ⟨xd,ud⟩ := later d dd
  have irr (i) : ¬ A i i := fun a => ori _ _ a a
  have cu := ori _ _ uc
  have du := ori _ _ ud
  have pc : x ∈ beforeSet B f c := mem_filter.mpr ⟨hx,xc⟩
  have pd : x ∈ beforeSet B f d := mem_filter.mpr ⟨hx,xd⟩
  have cd : d ∈ beforeSet B f c := mem_filter.mpr ⟨pool dd,lt d hd⟩
  refine ⟨x,u,c,d,R,xv,uc,ud,by grind,?_,hi x hx,hi _ (pool hc),hi _ (pool dd),?_,?_⟩
  · rcases pay with e|e|⟨e,n⟩
    · exact .inl e
    · exact .inr (.inl e)
    have hr : 0 < R.card := by unfold R;rw [card_erase_of_mem hd,ce];omega
    obtain ⟨v,hv⟩ := card_pos.mp hr
    obtain ⟨nd,h⟩ := mem_erase.mp hv
    obtain ⟨nc,j⟩ := mem_erase.mp h
    obtain ⟨xv',uv⟩ := later _ j
    exact .inr (.inr ⟨e,v,hv,by simp;grind,uv⟩)
  · apply positionSide ori (ord.2 _ (pool hc)) (by simp) (by simp [beforeSet]) sc
    have cut : Z \ beforeSet B f c ⊆ {u,c} := by
      intro v hv
      simp only [Z,mem_sdiff,mem_insert,mem_singleton] at hv ⊢
      grind
    have none : ahead A Z (beforeSet B f c) c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨g,o⟩ := mem_filter.mp hv
      have := cut g
      simp only [mem_insert,mem_singleton] at this
      grind
    change 4 + (Z \ _).card - 6 + (ahead A Z _ _).card ≤ 0
    rw [none,card_empty]
    have := card_le_card cut
    have := card_insert_le u ({c} : Finset V)
    rw [card_singleton] at this
    omega
  apply positionSide ori (ord.2 _ (pool dd)) (by simp) (by simp [beforeSet]) sd
  have cut : Z \ beforeSet B f d ⊆ {u,c,d} := by
    intro v hv
    simp only [Z,mem_sdiff,mem_insert,mem_singleton] at hv ⊢
    grind
  have one : ahead A Z (beforeSet B f d) d ⊆ {c} := by
    intro v hv
    obtain ⟨g,o⟩ := mem_filter.mp hv
    have := cut g
    simp only [mem_insert,mem_singleton] at this ⊢
    grind
  change 4 + (Z \ _).card - 6 + (ahead A Z _ _).card ≤ 2
  have := card_le_card cut
  have := card_le_card one
  rw [card_singleton] at this
  have := card_insert_le u ({c,d} : Finset V)
  have := card_insert_le c ({d} : Finset V)
  rw [card_singleton] at this
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {B D P : Finset V} {f : V → ℕ} {b : V} {l δ : ℕ}

set_option maxHeartbeats 2000000 in
theorem sideOrPlace (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 4 m) (hi : ∀ i ∈ B, k ≤ deg A i + 3)
    (room : l+4+2*m ≤ k) (sub : Z ⊆ B) (xz : x ∈ Z) (sz : Z.card = 4) (hx : x ∈ B) (hb : b ∈ B)
    (bound : (ahead A Z (beforeSet B f x) x).card ≤ δ)
    (bad : ¬ TwoSite A k m l) : SideLoss A Z ∅ b k m l x δ := by
  intro q hq
  by_contra! fail
  let P := beforeSet B f x
  let U := ((exits A Z x) \ ∅).filter fun v => forkFee A Z b k m l v < q
  have off := (ord.2 _ hx).2 (q-1) (by omega)
  have miss : ¬ offers A P x k 4 (q-1) ⊆ U ∪ ahead A Z P x := by
    intro s
    have := (card_le_card s).trans (card_union_le U _)
    unfold U P at *
    omega
  obtain ⟨v,hv,n⟩ := not_subset.mp miss
  obtain ⟨i,np,xv,pay⟩ := mem_filter.mp hv
  have out : v ∉ Z := fun e => n (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,np⟩,xv⟩))
  have le : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have cost : q ≤ forkFee A Z b k m l v := by
    by_contra! h
    exact n (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨i,out,xv⟩,notMem_empty _⟩,h⟩))
  let R := ahead A Z P v
  have spent := spentBound (Z:=P) (W:=Z) (v:=v) (A:=A) (D:=R)
    (fun _ h j e => mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,j⟩,e⟩)
  have lim : q ≤ k-(5+freeDeg A Z v) := by unfold forkFee at cost;split at cost <;> omega
  have inB : R ⊆ B := fun _ h => sub (mem_sdiff.mp (mem_filter.mp h).1).1
  apply bad
  refine placeTwo ori ord hi hx xv inB ?_ (by omega) ?_
  · intro y hy
    obtain ⟨h,vy⟩ := mem_filter.mp hy
    have ne : f y ≠ f x := fun e => ori _ _ xv (ord.1 (inB hy) hx e ▸ vy)
    have nn : ¬ f y < f x := fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨inB hy,h'⟩)
    exact ⟨by omega,vy⟩
  have high := hi b hb
  unfold forkFee at cost
  split at cost
  · omega
  next n =>
    by_cases t : l=0 ∨ l+4+m ≤ deg A v + 2
    · tauto
    have low : freeDeg A Z v < m := by
      by_contra! r
      exact n ⟨high,by omega,by omega,r⟩
    have cap : R.card ≤ 3 := by
      exact le_trans (card_le_card (show R ⊆ Z.erase x from by
        intro y hy
        obtain ⟨h,e⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xv e,(mem_sdiff.mp h).1⟩)) (by
          rw [card_erase_of_mem xz];omega)
    omega

set_option maxHeartbeats 1200000 in
theorem initialTwo (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 3 ≤ m) (room : l+4+2*m ≤ k) : TwoSite A k m l := by
  obtain ⟨B,f,ord,tall,a,ha,b,hb,c,hc,d,hd,ab,bc,bd,sep,nice⟩ :=
    forkStockTwo ori chi (m:=m) (by omega) (by omega)
  by_contra bad
  let Z : Finset V := {a,b,c,d}
  have s : Z ⊆ B := by
    intro v hv
    simp only [Z,mem_insert,mem_singleton] at hv
    grind
  have card : Z.card = 4 := by
    unfold Z
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have := tall _ hb
  refine bad ⟨a,b,c,d,∅,ab,bc,bd,sep,.inr (.inl (by omega)),tall _ ha,tall _ hc,
    tall _ hd,sideOrPlace ori ord tall room s (by simp) card hc hb ?_ bad,
    sideOrPlace ori ord tall room s (by simp) card hd hb ?_ bad⟩
  · suffices ahead A Z (beforeSet B f c) c = ∅ by rw [this];simp
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have m' := (mem_sdiff.mp h).1
    have lt : f c < f v := by
      have ne : f v ≠ f c := by
        intro he
        have eq := ord.1 (s m') hc he
        subst v
        exact ori _ _ e e
      have nn : ¬ f v < f c := fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨s m',h'⟩)
      omega
    simp only [Z,mem_insert,mem_singleton] at m'
    unfold NiceTwo EarlyArc at nice
    have := ori _ _ bc
    grind
  have one : ahead A Z (beforeSet B f d) d ⊆ {a,c} := by
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have m' := (mem_sdiff.mp h).1
    simp only [Z,mem_insert,mem_singleton] at m' ⊢
    grind
  exact (card_le_card one).trans (by rw [card_pair sep.2.1])

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {J : Type} [Fintype J] {l : ℕ}

theorem middlePayment {a : V} {D : Finset V} (ori : ∀ x y, A x y → ¬ A y x)
    (h : a ∈ Z) (sz : Z.card = 4) (hm : 3 ≤ m) (room : l+4+2*m ≤ k)
    (da : MiddlePay A Z D a m l) (pred : ∃ v ∈ Z, A v a)
    (hi : ∀ v ∈ Z, v ≠ a → k ≤ deg A v + 3)
    (g : J → V) (num : Fintype.card J = m)
    (no : ∀ i, g i ∉ D) (ticket : ∀ i, k > freeDeg A Z (g i) + 4 + m →
      k ≤ deg A a + 3 ∧ 0 < l ∧ l+4+2*m=k) :
    let I := Z ∪ univ.image g
    ((∀ v ∈ Z, v ≠ a → k-4-m ≤ freeDeg A I v + m) ∧
      l ≤ freeDeg A I a ∧ ∀ i, k ≤ freeDeg A Z (g i) + 4 + m) ∨
      (m + l = k-4-m ∧ k-4-m ≤ freeDeg A I a + (m-1)) := by
  intro I
  have bound : I.card ≤ 4+m := by
    have cu : (univ.image g).card ≤ m := card_image_le.trans (by rw [card_univ,num])
    exact (card_union_le _ _).trans (by omega)
  have degree (v) (hv : v ∈ Z) : deg A v + 1 ≤ freeDeg A I v + I.card :=
    outside ori I (mem_union_left _ hv) 1 (.inl rfl)
  have deg1 := degree _ h
  by_cases normal : ∀ i, k ≤ freeDeg A Z (g i) + 4 + m
  · left
    refine ⟨?_,?_,normal⟩
    · intro v hv ne
      have := degree _ hv
      have := hi _ hv ne
      omega
    rcases da with e|e|⟨e,v,hv,o,av⟩
    · omega
    · obtain ⟨v,hv,va⟩ := pred
      have p := outside ori I (mem_union_left _ h) 2
        (.inr ⟨rfl,v,mem_union_left _ hv,va⟩)
      change deg A a + 2 ≤ freeDeg A I a + I.card at p
      omega
    rw [e]
    refine card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_,av⟩⟩
    intro m'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_union.mp m').resolve_left o)
    exact no i hv
  obtain ⟨i,bad⟩ := not_forall.mp normal
  obtain ⟨high,_,eq⟩ := ticket i (by omega)
  right;omega


omit [Fintype V] in
theorem twoCuts (F : J → Finset V) (cost : V → ℕ) (sz : Fintype.card J = m)
    (block : ∀ u q, q ≤ m → q ≤ ((F u).filter fun z => cost z < q).card + 2)
    (a b : J) (ne : a ≠ b)
    (strong : ∀ i, i=a ∨ i=b → ∀ q ≤ m, q ≤ ((F i).filter fun z => cost z < q).card) :
    ∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + m := by
  intro S q hq
  have into (i) (hi : i ∈ S) := card_le_card (filter_subset_filter (fun z => cost z < q)
    (show F i ⊆ S.biUnion F from fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩))
  have := card_le_univ S
  by_cases e : ∃ i ∈ S, i=a ∨ i=b
  · obtain ⟨i,hi,ab⟩ := e
    have := (strong i ab q hq).trans (into i hi)
    omega
  by_cases n : S.Nonempty
  · obtain ⟨i,hi⟩ := n
    have nn : ({a,b} : Finset J) ⊆ Sᶜ := by
      intro v hv
      exact mem_compl.mpr (fun h => e ⟨v,h,by simpa using hv⟩)
    have count := card_le_card nn
    rw [card_pair ne,card_compl] at count
    have := into i hi
    have := block i q hq
    omega
  rw [not_nonempty_iff_eq_empty.mp n,card_empty];omega
end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
set_option maxHeartbeats 4000000 in
theorem expandSecondBig (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : SplitTips T r s t₀ d C true) (hm : 3 ≤ C.card)
    (big : ∃ y z : ↥C, y ≠ z ∧ T.Adj t₀ y.val ∧ T.Adj t₀ z.val)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  change T.Adj s d at arm
  have sz := shape.size
  have core := shape.core
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 4+C.card := by
    have eq := card_sdiff_add_card_eq_card shape.sub
    rw [core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2] at eq
    exact eq.symm
  have lc : Fintype.card (Leaves T) = k-4-C.card := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,count];omega
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  have term : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := shape.cover _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have pick (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (term _ i.property j e)⟩,e⟩
  choose leaf edge using pick
  have inj : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (uniq _ _ _ h (edge j))
  have room : (wants T s).card + 4 + 2*C.card ≤ k := by
    have le := card_le_card_of_injOn leaf (s:=univ) (t:=(wants T s)ᶜ)
      (by intro i _;apply mem_compl.mpr;intro h
          exact (off i i.property).2.1 (uniq _ _ _ (edge i) (mem_filter.mp h).2)) inj.injOn
    rw [card_univ,Fintype.card_coe,card_compl,lc] at le
    omega
  obtain ⟨a,b,c,w,D,ab,bc,bw,n,db,da,dc,dw,cc,ww⟩ :=
    initialTwo ori chi hm room
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  let cost := forkFee A Z b k C.card (wants T s).card
  let U v := ((exits A Z v) \ D).filter fun z => cost z < C.card
  let F (i : ↥C) := U (if T.Adj d i.val then w else c)
  have clip (v) (q) (hq : q ≤ C.card) (δ)
      (h : SideLoss A Z D b k C.card (wants T s).card v δ) :
      q ≤ ((U v).filter fun z => cost z < q).card + δ := by
    refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro z hz
    obtain ⟨hh,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,le.trans_le hq⟩,le⟩
  refine turnExpands ori hk tree root C shape.sub term g ?_ ?_ (e:=s) (by rw [core];simp)
    F ?_ cost sz ?_ ?_ ?_
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc

    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    refine ⟨out,?_⟩
    intro j ed
    have := shape.cover _ i.property
    change A (if T.Adj d i.val then w else c) p at e
    grind
  · obtain ⟨y,z,ne,ty,tz⟩ := big
    refine twoCuts F cost (by simp) ?_ y z ne ?_
    · intro u q hq
      unfold F;split
      · exact clip w q hq 2 ww
      have := clip c q hq 0 cc
      omega
    intro i e q hq
    have tt : T.Adj t₀ i.val := by rcases e with rfl|rfl <;> assumption
    have n' : ¬ T.Adj d i.val := fun a => sep.2.2.2.2.2 (uniq _ _ _ tt a)
    simpa only [F,if_neg n',Nat.add_zero] using clip c q hq 0 cc
  · intro u z _ j' hj le
    rw [im,show Z.card = 4 from H]
    unfold cost forkFee at le
    split at le <;> omega
  intro p _ fp
  simp only [im,lc]
  have help := middlePayment (Z:=Z) ori (a:=b) (by simp [Z]) H hm room db ⟨a,by simp [Z],ab⟩
    (by intro v hv ne; simp only [Z,mem_insert,mem_singleton] at hv;grind) p
    (Fintype.card_coe C) (fun i => (mem_sdiff.mp (mem_filter.mp (fp i)).1).2) (by
      intro y bad
      have e : cost (p y) < C.card := (mem_filter.mp (fp y)).2
      unfold cost forkFee at e
      split at e
      · tauto
      omega)
  rcases help with ⟨hi,ex,real⟩|ex
  · left
    rw [gs,show Z.card = 4 from H]
    refine ⟨?_,ex,real⟩
    intro v hv ne
    apply hi
    · rw [← im];exact mem_image_of_mem _ hv
    rw [← gs]
    rw [core] at hv
    simp only [mem_insert,mem_singleton] at hv
    grind
  right
  rw [gs]
  exact ex

theorem expandSecond (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : SplitTips T r s t₀ d C true) (hm : 3 ≤ C.card)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_cases big : ∃ y z : ↥C, y ≠ z ∧ T.Adj t₀ y.val ∧ T.Adj t₀ z.val
  · exact expandSecondBig ori hk tree root shape hm big chi
  have flip : SplitTips T r s d t₀ C true := by
    have := shape.sep
    exact ⟨shape.rs,shape.arm,shape.st,by grind,
      shape.sub,by rw [shape.core];ext;simp;tauto,
      fun i h => (shape.cover i h).symm,shape.last,shape.first,shape.size⟩
  refine expandSecondBig ori hk tree root flip hm ?_ chi
  obtain ⟨a,ha,ta⟩ := shape.first
  obtain ⟨b,hb,db⟩ := shape.last
  have miss : ¬ C ⊆ ({a,b} : Finset (Fin k)) := by
    intro h
    have := card_le_card h
    have := card_insert_le a ({b} : Finset (Fin k))
    rw [card_singleton] at this
    omega
  obtain ⟨c,hc,ne⟩ := not_subset.mp miss
  simp only [mem_insert,mem_singleton,not_or] at ne
  have dc := (shape.cover _ hc).resolve_left (fun t =>
    big ⟨⟨c,hc⟩,⟨a,ha⟩,fun e => ne.1 (congrArg Subtype.val e),t,ta⟩)
  exact ⟨⟨c,hc⟩,⟨b,hb⟩,fun e => ne.2 (congrArg Subtype.val e),dc,db⟩
end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {a b c d : V} {B : Finset V} {f : V → ℕ}

noncomputable def quick (A : V → V → Prop) (Z : Finset V) (k : ℕ) (x : V) :=
  ((exits A Z x).filter fun v => k-(5+freeDeg A Z v) < 2).card

theorem quickPair (x y : V) (one : 1 ≤ quick A Z k x) (two : 2 ≤ quick A Z k y) :
    PairCredit A Z k 2 x y := by
  unfold quick at *
  refine ⟨?_,?_,?_⟩
  · intro q h
    by_cases e : q = 2
    · subst q;omega
    omega
  · intro q h
    by_cases e : q = 2
    · subst q;omega
    omega
  intro q h g
  obtain rfl := le_antisymm h g
  exact two.trans (card_le_card (filter_subset_filter _ subset_union_right))

theorem quickLate (ori : ∀ i j, A i j → ¬ A j i)
    (ord : Ordered A B f k 4 2) (hx : x ∈ B) (hu : u ∈ B) (hw : w ∈ B)
    (ux : f u < f x) (wx : f w < f x) (eq : Z = {x,y,u,w}) :
    1 ≤ quick A Z k x ∧ (¬ A x y → 2 ≤ quick A Z k x) := by
  let P := beforeSet B f x
  have pu : u ∈ P := mem_filter.mpr ⟨hu,ux⟩
  have pw : w ∈ P := mem_filter.mpr ⟨hw,wx⟩
  have irr := fun h : A x x => ori _ _ h h
  have drop (v) (_ : v ∉ Z) (xv : A x v) : freeDeg A P v ≤ freeDeg A Z v + 1 := by
    rw [← card_singleton y]
    apply spentBound
    intro t ht n e
    rw [eq] at ht
    simp only [mem_insert,mem_singleton] at ht ⊢
    grind
  have one := positionStock (Z:=Z) (D:={y}) (ord.2 _ hx) (by
    intro v hv n e
    rw [eq] at hv
    simp only [mem_insert,mem_singleton] at hv ⊢
    grind) drop 2 le_rfl
  rw [card_singleton] at one
  unfold quick
  refine ⟨by omega,fun n => ?_⟩
  have two := positionStock (Z:=Z) (D:=∅) (ord.2 _ hx) (by
    intro v hv t e
    rw [eq] at hv
    simp only [mem_insert,mem_singleton] at hv
    grind) drop 2 le_rfl
  rw [card_empty] at two
  omega

set_option maxHeartbeats 3000000 in
theorem tinyFork (ori : ∀ i j, A i j → ¬ A j i) (ord : Ordered A B f k 4 2)
    (high : ∀ x ∈ B, k ≤ deg A x + 3)
    (rank : ∀ x ∈ B, ∀ y ∈ B, f x < f y → (highOut A k y).card ≤ (highOut A k x).card)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a b) (bc : A b c) (bd : A b d)
    (cd : f c < f d)
    (ra : 2 ≤ (highOut A k a).card)
    (big : 3 ≤ (highOut A k a).card ∨ (f a < f c ∧ f a < f d))
    (rb : 2 ≤ (highOut A k b).card) :
    SplitBase A k 2 true := by
  let Z : Finset V := {a,b,c,d}
  have irr (x) : ¬ A x x := fun e => ori _ _ e e
  have ac : a ≠ c := by rintro rfl;exact ori _ _ ab bc
  have ad : a ≠ d := by rintro rfl;exact ori _ _ ab bd
  have ca : f c ≠ f a := fun e => ac (ord.1 ha hc e.symm)
  have da : f d ≠ f a := fun e => ad (ord.1 ha hd e.symm)
  have cb : f c ≠ f b := fun e => irr _ (ord.1 hc hb e ▸ bc)
  have ba := ori _ _ ab
  have vc := ori _ _ bc
  have vd := ori _ _ bd
  have sz : Z.card = 4 := by
    unfold Z
    rw [card_insert_of_notMem (by simp;grind),card_insert_of_notMem (by simp;grind),
      card_pair (by grind)]
  have charge (x) (hx : x ∈ Z) (D : Finset V) (sub : ∀ i ∈ Z, A x i → i ∈ D) :
      (highOut A k x).card ≤ quick A Z k x + D.card := by
    refine (highPayment ori sz hx (q:=2) le_rfl).trans (Nat.add_le_add_left (card_le_card ?_) _)
    intro y hy
    exact sub _ (mem_filter.mp hy).1 (mem_filter.mp hy).2
  by_cases hard : f d < f a ∧ A d c
  · have r1 := rank d hd a ha hard.1
    have r2 := rank c hc d hd cd
    have cp := charge c (by simp [Z]) {a} (by
      intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
    have dp := charge d (by simp [Z]) {a,c} (by
      intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
    rw [card_singleton] at cp
    rw [card_pair ac] at dp
    have lt := hard.1
    refine ⟨a,b,d,c,ab,bd,bc,by grind,high _ ha,?_,?_,?_,?_⟩
    · have := high _ hb;omega
    · have := high _ hd;omega
    · have := high _ hc;omega
    rw [show ({a,b,d,c} : Finset V) = Z from by ext;simp [Z];tauto]
    exact quickPair _ _ (Z:=Z) (by omega) (by omega)
  have full : 2 ≤ quick A Z k d := by
    rcases lt_or_gt_of_ne da with e|e
    · have := rank d hd a ha e
      have n := charge d (by simp [Z]) {a} (by
        intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
      rw [card_singleton] at n
      omega
    exact (quickLate ori ord hd ha hc e cd (y:=b) (Z:=Z)
      (by ext;simp [Z];tauto)).2 vd
  have finish (p q s) (pq : A p q) (qs : A q s) (qd : A q d)
      (sep : p ≠ q ∧ p ≠ s ∧ p ≠ d ∧ q ≠ s ∧ q ≠ d ∧ s ≠ d)
      (ph : p ∈ B) (qh : q ∈ B) (sh : s ∈ B) (eq : Z = {p,q,s,d})
      (one : 1 ≤ quick A Z k s) : SplitBase A k 2 true := by
    refine ⟨p,q,s,d,pq,qs,qd,sep,high _ ph,?_,?_,?_,?_⟩
    · have := high _ qh;omega
    · have := high _ sh;omega
    · have := high _ hd;omega
    rw [← eq]
    exact quickPair _ _ one full
  by_cases ok : 1 ≤ quick A Z k c
  · exact finish a b c ab bc bd (by grind) ha hb hc rfl ok
  have pc : f a < f c := by
    by_contra! n
    have := rank c hc a ha (by omega)
    have cap := charge c (by simp [Z]) {a,d} (by
      intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
    rw [card_pair ad] at cap
    omega
  have e : f c < f b := by
    by_contra! e
    exact ok (quickLate ori ord hc ha hb pc (by omega) (y:=d) (Z:=Z)
      (by ext;simp [Z];tauto)).1
  have := rank c hc b hb e
  have u : A c a := by
    by_contra n
    have cap := charge c (by simp [Z]) {d} (by
      intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
    rw [card_singleton] at cap;omega
  have v : A c d := by
    by_contra n
    have cap := charge c (by simp [Z]) {a} (by
      intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
    rw [card_singleton] at cap;omega
  by_cases aw : A a d
  · exact finish c a b u ab aw (by grind) hc ha hb (by ext;simp [Z];tauto)
      (quickLate ori ord hb ha hc (pc.trans e) e (y:=d) (Z:=Z)
        (by ext;simp [Z];tauto)).1
  apply finish b c a bc u v (by grind) hb hc ha (by ext;simp [Z];tauto)
  have cap := charge a (by simp [Z]) {b} (by
    intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
  rw [card_singleton] at cap
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

theorem minimalFork (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (room : 6 ≤ k) : SplitBase A k 2 true := by
  obtain ⟨B,f,ord,hard,tall,rank⟩ := rankedTall (fun i => (highOut A k i).card)
    ori chi (t:=4) (m:=2) (by decide) (by decide) room
  have high (x) (hx : x ∈ B) : k ≤ deg A x + 3 := by
    have le : freeDeg A (beforeSet B f x) x ≤ deg A x :=
      card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
    have := tall _ hx
    omega
  have size (U : Finset V) (sub : U ⊆ B) (a) : (U.filter (A a)).card ≤ (highOut A k a).card := by
    apply card_le_card
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,e,high i (sub h)⟩
  have run (U : Finset V) (sub : U ⊆ B) (a b) (ha : a ∈ B) (hb : b ∈ B) (ab : A a b)
      (ra : 2 ≤ (highOut A k a).card)
      (rb : 2 ≤ (U.filter (A b)).card)
      (early : 3 ≤ (highOut A k a).card ∨ ∀ i ∈ U, f a ≤ f i) : SplitBase A k 2 true := by
    obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp rb
    obtain ⟨cm,bc⟩ := mem_filter.mp hc
    obtain ⟨dm,bd⟩ := mem_filter.mp hd
    have cb := sub cm
    have db := sub dm
    have e : f c ≠ f d := fun h => ne (ord.1 cb db h)
    have side (i) (hi : i ∈ U) (bi : A b i) : f a ≠ f i := by
      intro eq
      have ai := ord.1 ha (sub hi) eq
      exact ori _ _ ab (ai.symm ▸ bi)
    have big : 3 ≤ (highOut A k a).card ∨ (f a < f c ∧ f a < f d) :=
      early.imp_right (fun h => ⟨lt_of_le_of_ne (h c cm) (side c cm bc),
        lt_of_le_of_ne (h d dm) (side d dm bd)⟩)
    rcases lt_or_gt_of_ne e with h|h
    · exact tinyFork ori ord high rank ha hb cb db ab bc bd h ra big (rb.trans (size U sub b))
    exact tinyFork ori ord high rank ha hb db cb ab bd bc h ra (by tauto) (rb.trans (size U sub b))
  rcases forkDensity ori hard with ⟨a,ha,b,hb,ab,ra,rb⟩|⟨U,sub,ne,rich⟩
  · have h := ra.trans (size B Subset.rfl a)
    exact run B Subset.rfl a b ha hb ab (by omega) rb (.inl h)
  obtain ⟨a,ha,mn⟩ := exists_min_image U f ne
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (rich a ha))
  obtain ⟨h,ab⟩ := mem_filter.mp hb
  exact run U sub a b (sub ha) (sub h) ab ((rich a ha).trans (size U sub a)) (rich b h) (.inr mn)

theorem expandForks (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {mid : Bool} {d : Fin k} (shape : SplitTips T r s t₀ d C mid)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  cases mid
  · exact expandFirst ori hk tree root shape chi
  by_cases hm : 3 ≤ C.card
  · exact expandSecond ori hk tree root shape hm chi
  have sz := shape.size
  have sep := shape.sep
  have eq := card_sdiff_add_card_eq_card shape.sub
  rw [shape.core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
    card_pair sep.2.2.2.2.2] at eq
  have cap := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at cap
  apply expandSplitTips ori hk tree root shape
  rw [show C.card = 2 by omega]
  exact minimalFork ori chi (by omega)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}
def ForkResidual : Prop :=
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
      4 ≤ (centres T).card → (¬ ∃ s t d C mid, SplitTips T r s t d C mid) →
        OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

theorem fork_iff : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ ForkResidual := by
  rw [four_iff]
  constructor
  · intro h n hn W _ E ori chi tree good base reach no unp br div many four _
    exact h n hn W E ori chi tree good base reach no unp br div many four
  intro h n hn W _ E ori chi tree good base reach no unp br div many four
  by_cases e : ∃ s t d C mid, SplitTips tree base s t d C mid
  · obtain ⟨s,t,d,D,mid,shape⟩ := e
    exact expandForks ori hn good reach shape chi
  exact h n hn W E ori chi tree good base reach no unp br div many four e

end OutwardFan

/- DQ · Rafael Jerônimo de Lima e Silva with Codex. Intermediate Hall cuts. -/
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {J : Type} [Fintype J] {F : J → Finset V} {cost : V → ℕ}

def RebateCuts (F : J → Finset V) (cost : V → ℕ) (m : ℕ) :=
  ∀ S : Finset J, ∀ q ≤ m, 2 ≤ q → S.card + q ≤
    ((S.biUnion F).filter fun z => cost z < q).card + m + (if q < m then 1 else 0)

theorem rebateSelect (hm : 2 ≤ m) (sz : Fintype.card J = m) (cuts : RebateCuts F cost m) :
    ∃ f : J → V, ∃ idx : J ≃ Fin m, Function.Injective f ∧
      ∀ i, f i ∈ F i ∧ cost (f i) ≤ (idx i).val + 1 ∧ cost (f i) < m := by
  let price (z : V) := if cost z < m then cost z - 1 else m
  have h : ∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => price z < q).card + m := by
    intro S q hq
    by_cases z : q = 0
    · have := card_le_univ S;omega
    have eq : ((S.biUnion F).filter fun z => price z < q) =
        ((S.biUnion F).filter fun z => cost z < min m (q+1)) := by
      apply filter_congr; intro v _; unfold price; split <;> omega
    rw [eq]
    have le := cuts S (min m (q+1)) (by omega) (by omega)
    split at le <;> omega
  obtain ⟨f,p,fi,pi,ok⟩ := (jointHall F price m).mp h
  let r (i : J) : Fin m := ⟨p i,(ok i).2.2⟩
  have inj : Function.Injective r := fun _ _ b => pi (congrArg Fin.val b)
  refine ⟨f,Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [sz]⟩),fi,fun i => ⟨(ok i).1,?_⟩⟩
  change cost (f i) ≤ p i + 1 ∧ cost (f i) < m
  have h1 := (ok i).2.1
  have h2 := (ok i).2.2
  unfold price at h1; split at h1 <;> omega

omit [Fintype V] in
theorem rerank (E : Fin m → ℕ) (low : ∀ i, k ≤ E i + i.val + 1)
    (escape : ∀ i : Fin m, ∃ j : Fin m, i ≤ j ∧ k ≤ E j + i.val) :
    ∃ p : Fin m ≃ Fin m, ∀ i, k ≤ E i + (p i).val := by
  let cost (i : Fin m) := k - E i
  let rows (i : Fin m) : Finset (Fin m) := {i}
  have h : ∀ S : Finset (Fin m), ∀ q ≤ m, S.card + q ≤
      ((S.biUnion rows).filter fun z => cost z < q).card + m := by
    intro S q hq
    have eq : S.biUnion rows = S := by ext j; simp [rows]
    rw [eq]
    let B := S.filter fun z => ¬ cost z < q
    have add : (S.filter fun z => cost z < q).card + B.card = S.card :=
      card_filter_add_card_filter_not _
    by_contra! bad
    have bc : B.card ≤ m := by simpa using card_le_univ B
    have live : B.Nonempty := card_pos.mp (by omega)
    have high (i) (b : i ∈ B) : q ≤ k - E i := le_of_not_gt (mem_filter.mp b).2
    obtain ⟨i,eqi,_,all⟩ := cutPoint (F:=m-q) (L:=m) live (by omega) (by
      intro j hj; have := high j hj; have := low j; omega)
    obtain ⟨j,hij,good⟩ := escape i
    have := high j ((all _).mpr hij)
    omega
  obtain ⟨f,p,_,pi,ok⟩ := (jointHall rows cost m).mp (by
    rw [Subsingleton.elim (fun a b : Fin m => Classical.propDecidable (a = b)) (instDecidableEqFin m)]
    exact h)
  let r (i : Fin m) : Fin m := ⟨p i,(ok i).2.2⟩
  have inj : Function.Injective r := fun _ _ b => pi (congrArg Fin.val b)
  refine ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj),fun i => ?_⟩
  have le := (ok i).2.1
  rw [show f i = i from mem_singleton.mp (ok i).1] at le
  change k ≤ E i + p i
  unfold cost at le
  omega

set_option maxHeartbeats 2400000 in
theorem escapeTail (ori : ∀ x y, A x y → ¬ A y x)
    (weak : ∀ j, k ≤ freeDeg A Z (v j) + Z.card + j.val + 2)
    (last : ∀ j, k ≤ freeDeg A Z (v j) + Z.card + m) (i : Fin m) :
    ∃ j, i ≤ j ∧ k ≤ freeDeg A (Z ∪ univ.image v) (v j) + (Z.card+m) + i.val := by
  by_contra! bad
  have force (j : Fin m) (ge : i ≤ j) :
      (∀ l, l < i ∨ j < l → A (v j) (v l)) ∧ j.val+1 < m := by
    induction j using WellFounded.induction (measure (fun l : Fin m => l.val)).wf with
    | h j ih =>
      let T := univ.filter fun l : Fin m => l.val < i.val ∨ j.val < l.val
      let D := T.filter fun l => A (v j) (v l)
      have pay := spentBound (A:=A) (Z:=Z) (W:=Z ∪ univ.image v) (v:=v j) (D:=D.image v) (by
        intro t ht n e
        obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left n)
        refine mem_image_of_mem _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩)
        by_contra! fail
        rcases fail.2.eq_or_lt with eq|lt
        · have := Fin.ext eq; subst l; exact ori _ _ e e
        exact ori _ _ e ((ih l lt fail.1).1 j (.inr lt)))
      have count : T.card + j.val + 1 = i.val + m := by
        let P := univ.filter fun l : Fin m => l.val < i.val
        let Q := univ.filter fun l : Fin m => l.val < j.val
        have eq : T = P ∪ (insert j Q)ᶜ := by
          ext l; simp [T,P,Q,Fin.ext_iff]; omega
        have dis : Disjoint P (insert j Q)ᶜ := by
          apply Finset.disjoint_left.mpr; intro a ha hb; exact mem_compl.mp hb (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ha).2 ge⟩))
        rw [eq,card_union_of_disjoint dis,card_compl,card_insert_of_notMem (by simp [Q]),
          prefixSize,prefixSize,Fintype.card_fin]
        omega
      have lim : (D.image v).card ≤ D.card := card_image_le
      have bj := bad j ge
      have wj := weak j
      have lj := last j
      have dt : D ⊆ T := filter_subset _ _
      have := card_le_card dt
      have eq : D = T := eq_of_subset_of_card_le dt (by omega)
      refine ⟨fun l hl => ?_,by omega⟩
      have h : l ∈ D := eq.symm ▸ (show l ∈ T from mem_filter.mpr ⟨mem_univ _,hl⟩)
      exact (mem_filter.mp h).2
  have ip := i.isLt
  have := (force ⟨m-1,by omega⟩ (by change i.val ≤ m-1; omega)).2
  simp only at this
  omega

theorem rebateFloor (ori : ∀ x y, A x y → ¬ A y x) (hm : 2 ≤ m)
    (sz : Fintype.card J = m) (cuts : RebateCuts F cost m)
    (pay : ∀ i z, z ∈ F i → k ≤ freeDeg A Z z + Z.card + 1 + cost z) :
    ∃ f : J → V, ∃ idx : J ≃ Fin m, Function.Injective f ∧
      ∀ i, f i ∈ F i ∧ k ≤ freeDeg A (Z ∪ univ.image f) (f i) + (Z.card+m) + (idx i).val := by
  obtain ⟨f,p,inj,ok⟩ := rebateSelect hm sz cuts
  let v (j : Fin m) := f (p.symm j)
  have eq : univ.image v = univ.image f := by
    ext z; simp [v]; exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩, fun ⟨i,hi⟩ => ⟨p i,by simpa using hi⟩⟩
  have weak (j : Fin m) : k ≤ freeDeg A Z (v j) + Z.card + j.val + 2 := by
    have h := (ok (p.symm j)).2.1
    rw [p.apply_symm_apply] at h
    have := pay _ _ (ok (p.symm j)).1
    unfold v;omega
  have last (j : Fin m) : k ≤ freeDeg A Z (v j) + Z.card + m := by
    have := pay _ _ (ok (p.symm j)).1
    have := (ok (p.symm j)).2.2
    unfold v;omega
  let E (j : Fin m) := freeDeg A (Z ∪ univ.image v) (v j) + (Z.card+m)
  have low (j : Fin m) : k ≤ E j + j.val + 1 := by
    have h := spentBound (A:=A) (Z:=Z) (W:=Z ∪ univ.image v) (v:=v j)
      (D:=(univ.erase j).image v) (by
        intro t ht n e
        obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left n)
        exact mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl; exact ori _ _ e e,mem_univ _⟩))
    have c : ((univ.erase j).image v).card ≤ (univ.erase j).card := card_image_le
    rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin] at c
    have := weak j
    unfold E;omega
  obtain ⟨r,hr⟩ := rerank E low (escapeTail ori weak last)
  refine ⟨f,p.trans r,inj,fun i => ⟨(ok i).1,?_⟩⟩
  simpa only [E,eq,v,p.symm_apply_apply,Equiv.trans_apply] using hr (p i)
set_option maxHeartbeats 4000000 in
theorem cutsRebate (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + C.card))
    (F : ↥C → Finset V)
    (allowed : ∀ i z, z ∈ F i → z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ p, T.Adj p i.val → A (g p) z)
    (cost : V → ℕ)
    (pay : ∀ i z, z ∈ F i → k ≤ freeDeg A ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) z +
      ((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g).card + 1 + cost z)
    (hm : 2 ≤ C.card) (cuts : RebateCuts F cost C.card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let Z := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g
  obtain ⟨f,idx,fi,good⟩ := rebateFloor ori hm (Fintype.card_coe C) cuts pay
  let I := Z ∪ univ.image f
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
    have inside (b) (hb : b ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : G b ∈ I := by
      by_cases h : b ∈ C
      · exact mem_union_right _ (mem_image.mpr ⟨⟨b,h⟩,mem_univ _,(gf ⟨b,h⟩).symm⟩)
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,h⟩,by simp [G,h]⟩)
    have eq : Z.card + C.card = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card := by
      unfold Z
      rw [card_image_of_injOn inj,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
    have h : k ≤ freeDeg A I (G i.val) + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card + (idx i).val := by
      rw [gf,← eq];exact (good i).2
    have le : freeDeg A I (G i.val) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G j).card := by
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
  exact ⟨G,ok.1,ok.2,hall⟩
end OutwardFan
open Finset
namespace OutwardFan
open scoped Classical
variable {J V : Type} [Fintype J] {m j h g : ℕ} {F : J → Finset V}
  {X Y W : Finset V} {cost : V → ℕ}

def countBelow (cost : V → ℕ) (q : ℕ) (X : Finset V) :=
  (X.filter fun z => cost z < q).card

structure ThreeBlocks (F : J → Finset V) (X Y W : Finset V) (j h g : ℕ) : Prop where
  decomp : ∀ S : Finset J, ∃ i r s : ℕ,
    S.card ≤ i+r+s ∧ (i = 0 ∨ i = j) ∧ (r = 0 ∨ r = h) ∧ (s = 0 ∨ s = g) ∧
    (0 < i → X ⊆ S.biUnion F) ∧ (0 < r → Y ⊆ S.biUnion F) ∧ (0 < s → W ⊆ S.biUnion F)

theorem mkBlocks (p : J → Fin 3) (L : Fin 3 → Finset V)
    (lists : ∀ i, F i = L (p i))
    (sizes : ∀ t, (univ.filter fun i => p i = t).card ≤ (if t = 0 then j else if t = 1 then h else g)) :
    ThreeBlocks F (L 0) (L 1) (L 2) j h g := by
  constructor
  intro S
  let B (t : Fin 3) := S.filter fun i => p i = t
  let n (t : Fin 3) := if (B t).Nonempty then (if t = 0 then j else if t = 1 then h else g) else 0
  have le (t) : (B t).card ≤ n t := by
    unfold n
    split
    · exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (sizes t)
    next e => simp [not_nonempty_iff_eq_empty.mp e]
  have into (t) (pos : 0 < n t) : L t ⊆ S.biUnion F := by
    unfold n at pos
    split at pos
    next yes =>
      obtain ⟨i,hi⟩ := yes
      obtain ⟨si,pi⟩ := mem_filter.mp hi
      intro v hv
      exact mem_biUnion.mpr ⟨i,si,by rwa [lists,pi]⟩
    omega
  refine ⟨n 0,n 1,n 2,?_,?_,?_,?_,into 0,into 1,into 2⟩
  · have sub : S ⊆ B 0 ∪ B 1 ∪ B 2 := by
      intro i hi
      have z : p i = 0 ∨ p i = 1 ∨ p i = 2 := by omega
      simp only [B,mem_union,mem_filter,hi,true_and];tauto
    have := card_le_card sub
    have := card_union_le (B 0 ∪ B 1) (B 2)
    have := card_union_le (B 0) (B 1)
    have := le 0; have := le 1; have := le 2; omega
  all_goals unfold n; split <;> simp

theorem belowMono (q : ℕ) (sub : X ⊆ Y) :
    countBelow cost q X ≤ countBelow cost q Y :=
  card_le_card (filter_subset_filter _ sub)

omit [Fintype J] in
set_option maxHeartbeats 1800000 in
theorem reduceLast (blocks : ThreeBlocks F X Y W j h g) (sz : m = j+h+g)
    (pc : 1 ≤ h) (pd : 1 ≤ g)
    (strong : ∀ q ≤ m, 2 ≤ q → q ≤ countBelow cost q W)
    (middle : ∀ q ≤ m, 2 ≤ q → q ≤ countBelow cost q Y + min 2 (j+g))
    (weak : ∀ q ≤ m, 2 ≤ q → q ≤ countBelow cost q X + (h+g+1))
    (finalX : j ≤ countBelow cost m X)
    (pair : g = 1 → j+h ≤ countBelow cost m (X ∪ Y)) :
    RebateCuts F cost m := by
  intro S q qm lo
  obtain ⟨i,r,s,cap,ij,rh,sg,ix,ry,sw⟩ := blocks.decomp S
  change S.card + q ≤ countBelow cost q (S.biUnion F) + m + _
  by_cases w : 0 < s
  · have := (strong q qm lo).trans (belowMono q (sw w));omega
  by_cases y : 0 < r
  · have := middle q qm lo
    have := belowMono (cost:=cost) q (ry y)
    by_cases x : 0 < i
    · by_cases a : g = 1 ∧ q = m
      · have eq := a.2; subst q
        have := (pair a.1).trans (belowMono m (union_subset (ix x) (ry y)));omega
      split <;> omega
    split <;> omega
  by_cases x : 0 < i
  · have := belowMono (cost:=cost) q (ix x)
    have := weak q qm lo
    by_cases e : q = m
    · subst q;omega
    split <;> omega
  omega

omit [Fintype J] in
theorem scoreCuts (blocks : ThreeBlocks F X Y W j h g) (sz : m = j+h+g)
    (score : Finset V → ℕ)
    (floor : ∀ U ∈ ({X,Y,W} : Finset (Finset V)), ∀ q ≤ m, 2 ≤ q →
      score U + q ≤ countBelow cost q U + m)
    (scores : ∀ i r s, (i = 0 ∨ i = j) → (r = 0 ∨ r = h) → (s = 0 ∨ s = g) →
      0 < i+r+s → (0 < i ∧ i+r+s ≤ score X) ∨ (0 < r ∧ i+r+s ≤ score Y) ∨
      (0 < s ∧ i+r+s ≤ score W)) : LateCuts F cost m := by
  intro S q qm lo
  obtain ⟨i,r,s,cap,ij,rh,sg,ix,ry,sw⟩ := blocks.decomp S
  change S.card + q ≤ countBelow cost q (S.biUnion F) + m
  by_cases e : 0 < i+r+s
  · rcases scores i r s ij rh sg e with a|a|a
    · have := floor X (by simp) q qm lo; have := belowMono (cost:=cost) q (ix a.1);omega
    · have := floor Y (by simp) q qm lo; have := belowMono (cost:=cost) q (ry a.1);omega
    · have := floor W (by simp) q qm lo; have := belowMono (cost:=cost) q (sw a.1);omega
  omega
end OutwardFan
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
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}


variable {Z P : Finset V}

noncomputable def bill (A : V → V → Prop) (Z : Finset V) (k : ℕ) (v : V) :=
  k - (5 + freeDeg A Z v)

noncomputable def rankScore (A : V → V → Prop) (Z P : Finset V) (x : V) (m R : ℕ) :=
  max (m - (4+((Z \ P).erase x).card-5+((Z \ P).filter (A x)).card))
    (R - (Z.filter (A x)).card)

theorem rankFloor (ori : ∀ x y, A x y → ¬ A y x)
    (size : Z.card = 4) (st : Stock A P x k 4 m)
    (inside : x ∈ Z) (out : x ∉ P) {R : ℕ} (prio : R ≤ (highOut A k x).card)
    (q : ℕ) (qm : q ≤ m) (lo : 2 ≤ q) :
    rankScore A Z P x m R + q ≤ countBelow (bill A Z k) q (exits A Z x) + m := by
  have a := fromPosition ori st inside out q qm
  have b := highPayment (k:=k) ori size inside lo
  unfold rankScore countBelow bill
  omega

theorem orderedFloor {B : Finset V} {f : V → ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (size : Z.card = 4)
    (ord : Ordered A B f k 4 m) (tall : ∀ y ∈ B, k ≤ deg A y + 3)
    (prio : ∀ x ∈ B, ∀ y ∈ B, f x < f y → (highOut A k y).card ≤ (highOut A k x).card)
    (hx : x ∈ B) (inside : x ∈ Z) (hy : y ∈ B) (later : f x ≤ f y)
    (q : ℕ) (qm : q ≤ m) (lo : 2 ≤ q) :
    rankScore A Z (beforeSet B f x) x m (B.filter (A y)).card + q ≤
      countBelow (bill A Z k) q (exits A Z x) + m := by
  apply rankFloor ori size (ord.2 _ hx) inside _ _ q qm lo
  · simp [beforeSet]
  · have sub : B.filter (A y) ⊆ highOut A k y := by
      intro v h
      obtain ⟨hv,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,e,tall _ hv⟩
    refine (card_le_card sub).trans ?_
    rcases later.eq_or_lt with eq|lt
    · have e := ord.1 hx hy eq
      rw [e]
    exact prio _ hx _ hy lt

theorem expandScores (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + C.card))
    (Z : Finset V) (defZ : Z = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) (size : Z.card = 4)
    (p : ↥C → Fin 3) (u : Fin 3 → V)
    (parents : ∀ i : ↥C, ∀ b, T.Adj b i.val → g b = u (p i))
    {j a b : ℕ} (sz : C.card = j+a+b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sizes : ∀ t, (univ.filter fun i => p i = t).card ≤ (if t = 0 then j else if t = 1 then a else b))
    (score : Finset V → ℕ)
    (floor : ∀ t, ∀ q ≤ C.card, 2 ≤ q →
      score (exits A Z (u t)) + q ≤ countBelow (bill A Z k) q (exits A Z (u t)) + C.card)
    (scores : ∀ i r s, (i = 0 ∨ i = j) → (r = 0 ∨ r = a) → (s = 0 ∨ s = b) →
      0 < i+r+s → (0 < i ∧ i+r+s ≤ score (exits A Z (u 0))) ∨
      (0 < r ∧ i+r+s ≤ score (exits A Z (u 1))) ∨ (0 < s ∧ i+r+s ≤ score (exits A Z (u 2)))) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let F := fun i => exits A Z (u (p i))
  have blocks := mkBlocks (F:=F) p (fun t => exits A Z (u t)) (fun _ => rfl) sizes
  refine cutsRebate ori hk tree root C sub terminal g inj arcs base F ?_ (bill A Z k) ?_ (by omega) ?_
  · intro i z hz
    rw [← defZ]
    obtain ⟨_,n,e⟩ := mem_filter.mp hz
    exact ⟨n,fun b a => by rw [parents _ _ a];exact e⟩
  · intro i z _
    rw [← defZ,size]
    unfold bill
    omega
  · have c : LateCuts F (bill A Z k) C.card := by
      refine scoreCuts blocks sz score ?_ scores
      intro U hU
      simp only [mem_insert, mem_singleton] at hU
      rcases hU with rfl|rfl|rfl
      · exact floor 0
      · exact floor 1
      · exact floor 2
    intro S q qm lo
    have := c S q qm lo
    omega

theorem expandLast (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + C.card))
    (Z : Finset V) (defZ : Z = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) (size : Z.card = 4)
    (p : ↥C → Fin 3) (u : Fin 3 → V)
    (parents : ∀ i : ↥C, ∀ b, T.Adj b i.val → g b = u (p i))
    {j a b : ℕ} (sz : C.card = j+a+b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sizes : ∀ t, (univ.filter fun i => p i = t).card ≤ (if t = 0 then j else if t = 1 then a else b))
    (hj : 1 ≤ j)
    (strong : fourCredit A Z k C.card (u 2) 0)
    (middle : fourCredit A Z k C.card (u 1) 2)
    (weak : fourCredit A Z k C.card (u 0) (a+b+1))
    (finalX : j ≤ countBelow (bill A Z k) C.card (exits A Z (u 0)))
    (pair : b = 1 → j+a ≤ countBelow (bill A Z k) C.card (exits A Z (u 0) ∪ exits A Z (u 1))) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let F := fun i => exits A Z (u (p i))
  have blocks := mkBlocks (F:=F) p (fun t => exits A Z (u t)) (fun _ => rfl) sizes
  refine cutsRebate ori hk tree root C sub terminal g inj arcs base F ?_ (bill A Z k) ?_ (by omega) ?_
  · intro i z hz
    rw [← defZ]
    obtain ⟨_,n,e⟩ := mem_filter.mp hz
    exact ⟨n,fun b a => by rw [parents _ _ a];exact e⟩
  · intro i z _
    rw [← defZ,size]
    unfold bill
    omega
  · refine reduceLast blocks sz ha hb ?_ ?_ ?_ finalX pair
    · intro q qm _
      have a := strong q qm; rw [Nat.add_zero] at a; exact a
    · intro q qm _
      rw [min_eq_left (by omega : 2 ≤ j+b)]
      exact middle q qm
    · exact fun q qm _ => weak q qm

end OutwardFan
open Finset
namespace OutwardFan
open scoped Classical
variable {J V : Type} {m j h g : ℕ} {F : J → Finset V}
  {X Y W : Finset V} {cost : V → ℕ}

theorem sevenCuts (blocks : ThreeBlocks F X Y W j h g) (sz : m = j+h+g)
    (many : 3 ≤ m) (first : 1 ≤ countBelow cost 2 X ∨ 1 ≤ countBelow cost 2 Y ∨ 1 ≤ countBelow cost 2 W)
    (hj : 1 ≤ j) (hh : 1 ≤ h) (hg : 1 ≤ g)
    (score : Finset V → ℕ)
    (floor : ∀ U ∈ ({X,Y,W} : Finset (Finset V)), ∀ q ≤ m, 3 ≤ q →
      score U + q ≤ countBelow cost q U + m)
    (scores : ∀ i r s, (i = 0 ∨ i = j) → (r = 0 ∨ r = h) → (s = 0 ∨ s = g) →
      0 < i+r+s → (0 < i ∧ i+r+s ≤ score X) ∨ (0 < r ∧ i+r+s ≤ score Y) ∨
      (0 < s ∧ i+r+s ≤ score W)) : RebateCuts F cost m := by
  intro S q qm lo
  obtain ⟨i,r,s,cap,ij,rh,sg,ix,ry,sw⟩ := blocks.decomp S
  change S.card + q ≤ countBelow cost q (S.biUnion F) + m + _
  by_cases two : q = 2
  · subst q
    rw [if_pos (by omega : 2 < m)]
    by_cases full : m ≤ S.card
    · rcases first with a|a|a
      · have := a.trans (belowMono 2 (ix (by omega)));omega
      · have := a.trans (belowMono 2 (ry (by omega)));omega
      · have := a.trans (belowMono 2 (sw (by omega)));omega
    omega
  have big : 3 ≤ q := by omega
  by_cases e : 0 < i+r+s
  · rcases scores i r s ij rh sg e with a|a|a
    · have := floor X (by simp) q qm big; have := belowMono (cost:=cost) q (ix a.1);omega
    · have := floor Y (by simp) q qm big; have := belowMono (cost:=cost) q (ry a.1);omega
    · have := floor W (by simp) q qm big; have := belowMono (cost:=cost) q (sw a.1);omega
  omega
end OutwardFan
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
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}


variable {Z P : Finset V}


noncomputable def tallOut (A : V → V → Prop) (k t : ℕ) (x : V) :=
  univ.filter fun y => A x y ∧ k ≤ deg A y + (t-1)

noncomputable def tallDebit (A : V → V → Prop) (Z P : Finset V) (x : V) (t : ℕ) :=
  t + ((Z \ P).erase x).card - 5 + ((Z \ P).filter (A x)).card

theorem tallFloor {t : ℕ} {B : Finset V} {f : V → ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (size : Z.card = 4)
    (ord : Ordered A B f k t m) (tall : ∀ y ∈ B, k ≤ deg A y + (t-1))
    (prio : ∀ x ∈ B, ∀ y ∈ B, f x < f y → (tallOut A k t y).card ≤ (tallOut A k t x).card)
    (hx : x ∈ B) (inside : x ∈ Z) (hy : y ∈ B) (later : f x ≤ f y)
    (q : ℕ) (qm : q ≤ m) (lo : t ≤ q + 2) (pos : 0 < q) :
    max (m - tallDebit A Z (beforeSet B f x) x t)
      ((B.filter (A y)).card - (Z.filter (A x)).card) + q ≤
      countBelow (bill A Z k) q (exits A Z x) + m := by
  have credit := fromPosition ori (ord.2 _ hx) inside (by simp [beforeSet]) q qm
  have sub : B.filter (A y) ⊆ tallOut A k t y := by
    intro v h
    obtain ⟨hv,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,e,tall _ hv⟩
  have bound : (B.filter (A y)).card ≤ (tallOut A k t x).card := by
    refine (card_le_card sub).trans ?_
    rcases later.eq_or_lt with eq|lt
    · have e := ord.1 hx hy eq
      rw [e]
    exact prio _ hx _ hy lt
  have b : (tallOut A k t x).card ≤ countBelow (bill A Z k) q (exits A Z x) +
      (Z.filter (A x)).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro v hv
    obtain ⟨_,e,a⟩ := mem_filter.mp hv
    by_cases z : v ∈ Z
    · exact mem_union_right _ (mem_filter.mpr ⟨z,e⟩)
    have l := spentBound (A:=A) (Z:=∅) (W:=Z) (D:=Z.erase x) (v:=v)
      (fun y hy _ e' => mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e',hy⟩)
    rw [card_erase_of_mem inside,size] at l
    have low : deg A v ≤ freeDeg A Z v + (4-1) := by simpa [freeDeg,deg] using l
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,z,e⟩,by unfold bill;omega⟩)
  unfold tallDebit countBelow bill at *
  omega

theorem expandSeven (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (C : Finset (Fin k)) (sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (terminal : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (g : Fin k → V)
    (inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C → A (g i) (g j))
    (base : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C, ∀ j : Leaves T, T.Adj i j.val →
      k ≤ deg A (g i) + 1 + C.card ∨ ((∃ p, T.Adj p i) ∧ k ≤ deg A (g i) + 2 + C.card))
    (Z : Finset V) (defZ : Z = (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g) (size : Z.card = 4)
    (p : ↥C → Fin 3) (u : Fin 3 → V)
    (parents : ∀ i : ↥C, ∀ b, T.Adj b i.val → g b = u (p i))
    {j a b : ℕ} (sz : C.card = j+a+b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sizes : ∀ t, (univ.filter fun i => p i = t).card ≤ (if t = 0 then j else if t = 1 then a else b))
    (hj : 1 ≤ j) (first : ∃ t, ∃ P, Stock A P (u t) k 5 C.card ∧
      u t ∈ Z ∧ u t ∉ P ∧ tallDebit A Z P (u t) 5 ≤ 1)
    (score : Finset V → ℕ)
    (floor : ∀ t, ∀ q ≤ C.card, 3 ≤ q →
      score (exits A Z (u t)) + q ≤ countBelow (bill A Z k) q (exits A Z (u t)) + C.card)
    (scores : ∀ i r s, (i = 0 ∨ i = j) → (r = 0 ∨ r = a) → (s = 0 ∨ s = b) →
      0 < i+r+s → (0 < i ∧ i+r+s ≤ score (exits A Z (u 0))) ∨
      (0 < r ∧ i+r+s ≤ score (exits A Z (u 1))) ∨ (0 < s ∧ i+r+s ≤ score (exits A Z (u 2)))) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let F := fun i => exits A Z (u (p i))
  have blocks := mkBlocks (F:=F) p (fun t => exits A Z (u t)) (fun _ => rfl) sizes
  refine cutsRebate ori hk tree root C sub terminal g inj arcs base F ?_ (bill A Z k) ?_ (by omega) ?_
  · intro i z hz
    rw [← defZ]
    obtain ⟨_,n,e⟩ := mem_filter.mp hz
    exact ⟨n,fun b a => by rw [parents _ _ a];exact e⟩
  · intro i z _
    rw [← defZ,size]
    unfold bill
    omega
  · refine sevenCuts blocks sz (by omega) ?_ hj ha hb score ?_ scores
    · obtain ⟨t,P,st,inside,out,d⟩ := first
      have c := fromPosition ori st inside out 2 (by omega)
      unfold tallDebit at d
      have good : 1 ≤ countBelow (bill A Z k) 2 (exits A Z (u t)) := by
        unfold countBelow bill;omega
      have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases cases with rfl|rfl|rfl
      · exact .inl good
      · exact .inr (.inl good)
      · exact .inr (.inr good)
    · intro U hU
      simp only [mem_insert, mem_singleton] at hU
      rcases hU with rfl|rfl|rfl
      · exact floor 0
      · exact floor 1
      · exact floor 2
end OutwardFan

/- Burr P6 DR • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Partial progress on H2 of reduction #290001. See dr_iff. -/

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}

set_option maxHeartbeats 4000000 in
theorem fiveOrTurn (ori : ∀ x y, A x y → ¬ A y x)
    (hm : 2 ≤ m) (big : m ≤ M) (ord : Ordered A B f k 3 M)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (bc : A b c) (cd : A c d) (ad : f a < f d)
    (db : A d b → f b < f d) (dv : ¬ A d v) :
    Launch A k m S R false ∨ ∃ p : Fin m → V, Function.Injective p ∧
      ∀ j, p j ∉ ({a,b,c,d,v} : Finset V) ∧ A d (p j) ∧
        k ≤ freeDeg A {a,b,c,d,v} (p j) + 5 + j.val := by
  have st := ord.2 _ hd
  have nn (x) : ¬ A x x := fun e => ori _ _ e e
  have ne {x y} (e : A x y) : x ≠ y := by rintro rfl; exact nn _ e
  let P := beforeSet B f d
  let Y : Finset V := {a,b,c,d,v}
  have ap : a ∈ P := mem_filter.mpr ⟨ha,ad⟩
  have loss (t : V) (n : t ∉ P) (e : A d t) : t ∉ Y := by
    have bp (h : A d b) : b ∈ P := mem_filter.mpr ⟨hb, db h⟩
    have := ori _ _ cd
    simp only [Y,mem_insert,mem_singleton];grind
  let F (i : Fin m) := offers A P d k 3 i.val
  have hall (U : Finset (Fin m)) : U.card ≤ (U.biUnion F).card := by
    by_cases live : U.Nonempty
    · obtain ⟨i,hi,top⟩ := U.exists_max_image Fin.val live
      have sz : U.card ≤ i.val + 1 := by
        have ht := card_le_card_of_injOn (s := U) (t := range (i.val+1)) Fin.val
          (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (top j hj))) Fin.val_injective.injOn
        rwa [card_range] at ht
      have sub : F i ⊆ U.biUnion F := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      have num : i.val+1 ≤ (F i).card := st.2 i.val (by omega)
      exact sz.trans (num.trans (card_le_card sub))
    · rw [not_nonempty_iff_eq_empty.mp live,card_empty];exact Nat.zero_le _
  obtain ⟨p,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  by_cases paid : ∀ j, k ≤ freeDeg A Y (p j) + 5 + j.val
  · refine .inr ⟨p,inj,fun j => ?_⟩
    obtain ⟨_,np,e,_⟩ := mem_filter.mp (mem j)
    exact ⟨loss _ np e,e,paid j⟩
  left
  push Not at paid
  obtain ⟨j,bad⟩ := paid
  obtain ⟨_,np,dp,fp⟩ := mem_filter.mp (mem j)
  have force (s t : V) : ¬∀ u ∈ Y, u ∉ P → A (p j) u → u ∈ ({s,t} : Finset V) := by
    intro r
    have := spentBound r
    have h := card_insert_le s ({t} : Finset V)
    rw [card_singleton] at h
    change k ≤ freeDeg A P (p j) + 3+j.val at fp
    omega
  have get : c ∉ P ∧ A (p j) b ∧ A (p j) c := by
    have := ori _ _ dp
    have fc := force b v
    have fb := force c v
    simp only [Y,mem_insert,mem_singleton] at fb fc
    grind
  obtain ⟨nc,pb,pc⟩ := get
  have lo := earlier ord hd hc (ne cd).symm nc
  have credit (l : V) (lc : A l c) : fourCredit A {d,l,b,c} k m c 0 := by
    apply finalStock ori (ord.2 _ hc) big (a₁:=d) (b:=l) (c:=b)
      (by ext;simp only [mem_insert,mem_singleton];tauto) lo
    have := ori _ _ bc
    have := ori _ _ lc
    simp only [mem_insert,mem_singleton];grind
  have dd := totalDegree st
  have bh := totalDegree (ord.2 _ hb)
  have ch := totalDegree (ord.2 _ hc)
  have dh : k ≤ deg A (p j) + m + 2 := by
    have h : freeDeg A P (p j) ≤ deg A (p j) :=
      card_le_card fun _ e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.2⟩
    change k ≤ freeDeg A P (p j) + 3+j.val at fp
    omega
  obtain ⟨s,ns,ds,gs,fs⟩ := stockOut (Z:={d,p j,b,c}) st (by omega : 1 < M)
    (D:={p j}) (by simp) (by
      intro t ht nt e
      have := loss _ nt e
      simp only [Y,mem_insert,mem_singleton] at ht this ⊢;grind)
  by_cases pay : k ≤ freeDeg A {d,p j,b,c} s + 4+m
  · exact quickLaunch ori hm dp pb bc (ne cd).symm dd dh (by omega) (by omega)
      rfl (credit _ pc) ns ds pay
  obtain ⟨_,_,_,sp,sb,sc⟩ := (charge (b:=p j) (c:=b) (d:=c) ori rfl ds fs).resolve_left (by omega)
  have t := spentBound (A:=A) (Z:=∅) (W:={d,s,b,c}) (v:=p j) (D:={b,c}) (by
    have := ori _ _ dp
    have := ori _ _ sp
    simp only [mem_insert,mem_singleton];grind)
  rw [card_pair (ne bc)] at t
  have h : deg A (p j) ≤ freeDeg A {d,s,b,c} (p j) + 2 := by simpa [freeDeg,deg] using t
  exact quickLaunch ori hm ds sb bc (ne cd).symm dd (by omega) (by omega) (by omega)
    rfl (credit _ sc) (q:=p j) (by
      simp only [mem_insert,mem_singleton];have := ne sp;have := ne pb;have := ne pc;have := ne dp;grind)
    dp (by omega)
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
structure ExtraTips (T : Digraph (Fin k)) (r s t d : Fin k) (C : Finset (Fin k)) (mid : Bool) (j h g : ℕ) : Prop where
  rs : T.Adj r s
  st : T.Adj s t
  arm : T.Adj (if mid then s else r) d
  sep : r ≠ s ∧ r ≠ t ∧ r ≠ d ∧ s ≠ t ∧ s ≠ d ∧ t ≠ d
  sub : C ⊆ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  core : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C = {r,s,t,d}

  cover : ∀ i ∈ C, T.Adj (if mid then r else s) i ∨ T.Adj t i ∨ T.Adj d i
  total : C.card = j+h+g
  sizes : ∀ u : Fin 3, (univ.filter fun i : ↥C =>
    (if T.Adj d i.val then (2 : Fin 3) else if T.Adj t i.val then 1 else 0) = u).card =
    (if u = 0 then j else if u = 1 then h else g)

omit [Fintype V] in
theorem threePayCuts {J : Type} [Fintype J] {X Y W : Finset V} {j h g p r t : ℕ}
    (F : J → Finset V) (cost : V → ℕ)
    (blocks : ThreeBlocks F X Y W j h g) (sz : m = j+h+g)
    (px : p ≤ h+g) (pr : (r ≤ g ∧ t = 0) ∨ (t ≤ h ∧ r = 0))
    (xx : ∀ q ≤ m, q ≤ countBelow cost q X + p)
    (yy : ∀ q ≤ m, q ≤ countBelow cost q Y + r)
    (ww : ∀ q ≤ m, q ≤ countBelow cost q W + t) :
    ∀ S : Finset J, ∀ q ≤ m, S.card + q ≤
      ((S.biUnion F).filter fun z => cost z < q).card + m := by
  intro S q qm
  obtain ⟨i,u,w,cap,ij,rh,sg,ix,ry,sw⟩ := blocks.decomp S
  change S.card + q ≤ countBelow cost q (S.biUnion F) + m
  by_cases hw : 0 < w
  · have := belowMono (cost:=cost) q (sw hw)
    have := ww q qm
    by_cases hu : 0 < u
    · have := belowMono (cost:=cost) q (ry hu)
      have := yy q qm
      omega
    omega
  by_cases hu : 0 < u
  · have := belowMono (cost:=cost) q (ry hu)
    have := yy q qm
    omega
  by_cases hi : 0 < i
  · have := belowMono (cost:=cost) q (ix hi)
    have := xx q qm
    omega
  omega

variable {z u : V} {l : ℕ}

theorem middleThree {P : Finset V}
    (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P b k 3 m) (ab : A a b) :
    TicketLoss A {a,b,c,d} a k m l b 3 := by
  apply ticketOfFour
  apply smallLoss (D:={c,d}) (E:={a,c,d}) ori st
  · intro i hi
    have := ori _ _ ab
    have irr : ¬ A b b := fun e => ori _ _ e e
    simp only [mem_insert,mem_singleton] at hi ⊢
    grind
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi ⊢
    grind
  have := card_insert_le a ({c,d} : Finset V)
  have := card_insert_le c ({d} : Finset V)
  rw [card_singleton] at this
  omega

def OneSitePlus (A : V → V → Prop) (k m l : ℕ) :=
  ∃ a b c d, A a b ∧ A b c ∧ A a d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (l = 0 ∨ l+4+m ≤ deg A a + 1) ∧
    k ≤ deg A b + 3 ∧ k ≤ deg A c + 3 ∧ k ≤ deg A d + 3 ∧
    TicketLoss A {a,b,c,d} a k m l b 3 ∧
    ∃ i j, TicketLoss A {a,b,c,d} a k m l c i ∧ TicketLoss A {a,b,c,d} a k m l d j ∧
      i ≤ 1 ∧ j ≤ 1 ∧ (i = 0 ∨ j = 0)

set_option maxHeartbeats 2500000 in
theorem placeOrderedPlus (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : f x < f y) (yz : f y < f z)
    (arc : A x y ∨ A x z ∨ A y x ∨ A y z ∨ A z x ∨ A z y)
    (vx : A u x) (vy : A u y) (vz : A u z)
    (pay : l = 0 ∨ l+4+m ≤ deg A u + 1) : OneSitePlus A k m l := by
  let Z : Finset V := {u,x,y,z}
  have nx := ori _ _ vx
  have ny := ori _ _ vy
  have nz := ori _ _ vz
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have pm : x ∈ beforeSet B f y := mem_filter.mpr ⟨hx,xy⟩
  have pn : x ∈ beforeSet B f z := mem_filter.mpr ⟨hx,xy.trans yz⟩
  have po : y ∈ beforeSet B f z := mem_filter.mpr ⟨hy,yz⟩
  have cz : fourCredit A Z k m z 0 := by
    apply smallLoss (D:=∅) (E:={u}) ori (ord.2 z hz)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    simp
  have cy : fourCredit A Z k m y 1 := by
    apply smallLoss (D:={z}) (E:={u,z}) ori (ord.2 y hy)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_singleton]
  have mx := totalDegree (ord.2 _ hx)
  have my := totalDegree (ord.2 _ hy)
  have mz := totalDegree (ord.2 _ hz)
  have build (b c d : V) (eq : Z = {u,b,c,d})
      (perm : b ∈ ({x,y,z} : Finset V) ∧ c ∈ ({x,y,z} : Finset V) ∧ d ∈ ({x,y,z} : Finset V))
      (sep : b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (bc : A b c) (i j : ℕ) (p : fourCredit A Z k m c i) (q : fourCredit A Z k m d j)
      (hi : i ≤ 1) (hj : j ≤ 1) (e : i = 0 ∨ j = 0) : OneSitePlus A k m l := by
    simp only [mem_insert,mem_singleton] at perm
    refine ⟨u,b,c,d,?_,bc,?_,?_,pay,?_,?_,?_,middleThree ori (ord.2 b (by grind)) (by grind),i,j,?_,?_,hi,hj,e⟩
    all_goals first | rw [← eq];apply ticketOfFour;assumption | grind
  by_cases a : A x y
  · exact build x y z rfl (by simp) (by grind) a 1 0 cy cz le_rfl (by decide) (.inr rfl)
  by_cases b : A x z
  · exact build x z y (by ext; simp [Z];tauto) (by simp) (by grind) b 0 1 cz cy
      (by decide) le_rfl (.inl rfl)
  have cx : fourCredit A Z k m x 1 := by
    apply smallLoss (D:=∅) (E:={u,y,z}) ori (ord.2 x hx)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_insert_of_notMem (by simp;grind),card_pair (by grind),card_empty]
  by_cases c : A y x
  · exact build y x z (by ext; simp [Z];tauto) (by simp) (by grind) c 1 0 cx cz
      le_rfl (by decide) (.inr rfl)
  by_cases d : A y z
  · exact build y z x (by ext; simp [Z];tauto) (by simp) (by grind) d 0 1 cz cx
      (by decide) le_rfl (.inl rfl)
  have cy' : fourCredit A Z k m y 0 := by
    apply smallLoss (D:=∅) (E:={u,z}) ori (ord.2 y hy)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_empty]
  by_cases e : A z x
  · exact build z x y (by ext; simp [Z];tauto) (by simp) (by grind) e 1 0 cx cy'
      le_rfl (by decide) (.inr rfl)
  exact build z y x (by ext; simp [Z];tauto) (by simp) (by grind) (by tauto) 0 1 cy' cx
    (by decide) le_rfl (.inl rfl)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {B : Finset V} {f : V → ℕ} {l : ℕ}

set_option maxHeartbeats 2500000 in
theorem permuteOnePlus (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 m)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (arc : A x y) (vx : A u x) (vy : A u y) (vz : A u z)
    (pay : l = 0 ∨ l+4+m ≤ deg A u + 1) : OneSitePlus A k m l := by
  have i : f x ≠ f y := fun e => xy (ord.1 hx hy e)
  have j : f x ≠ f z := fun e => xz (ord.1 hx hz e)
  have k' : f y ≠ f z := fun e => yz (ord.1 hy hz e)
  by_cases g : f x < f y ∧ f y < f z
  · exact placeOrderedPlus ori ord hx hy hz g.1 g.2 (by grind only) vx vy vz pay
  by_cases g : f x < f z ∧ f z < f y
  · exact placeOrderedPlus ori ord hx hz hy g.1 g.2 (by grind only) vx vz vy pay
  by_cases g : f y < f x ∧ f x < f z
  · exact placeOrderedPlus ori ord hy hx hz g.1 g.2 (by grind only) vy vx vz pay
  by_cases g : f y < f z ∧ f z < f x
  · exact placeOrderedPlus ori ord hy hz hx g.1 g.2 (by grind only) vy vz vx pay
  by_cases g : f z < f x ∧ f x < f y
  · exact placeOrderedPlus ori ord hz hx hy g.1 g.2 (by grind only) vz vx vy pay
  exact placeOrderedPlus ori ord hz hy hx (by omega) (by omega) (by grind only) vz vy vx pay

set_option maxHeartbeats 2500000 in
theorem laterListPlus {a b p r : V} (high : k ≤ deg A r + 3) (pos : r=a ∨ r=p)
    (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 m)
    (room : l+4+2*m ≤ k) (hx : x ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (_hp : p ∈ B) (px : A p x) (eq : Z = {x,a,b,p})
    (turn : ∀ v, A v a → A v b → A v p → (l = 0 ∨ l+4+m ≤ deg A v + 1) → OneSitePlus A k m l)
    (bad : ¬ OneSitePlus A k m l) :
    TicketLoss A Z r k m l x
      ((if EarlyArc A f x a then 1 else 0)+(if EarlyArc A f x b then 1 else 0)) := by
  let D := (if EarlyArc A f x a then {a} else ∅ : Finset V) ∪
    (if EarlyArc A f x b then {b} else ∅ : Finset V)
  have bd : D.card ≤ (if EarlyArc A f x a then 1 else 0)+(if EarlyArc A f x b then 1 else 0) := by
    refine (card_union_le _ _).trans ?_
    split_ifs <;> simp
  have step (y) (hy : y ∈ B) (n : y ∉ beforeSet B f x) (e : A x y) : EarlyArc A f x y := by
    have ne : x ≠ y := by rintro rfl;exact ori _ _ e e
    have neq : f x ≠ f y := fun h => ne (ord.1 hx hy h)
    have nn : ¬ f y < f x := fun h => n (mem_filter.mpr ⟨hy,h⟩)
    exact ⟨e,by omega⟩
  refine (rootTransfer high pos ori room (ord.2 x hx) eq bd ?_).resolve_right ?_
  swap
  · rintro ⟨v,_,_,pay,_,_,_,va,vb,vp⟩
    exact bad (turn _ va vb vp pay)
  intro i hi n e
  rw [eq] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (ori _ _ e e).elim
  · exact mem_union_left _ (by rw [if_pos (step _ ha n e)];simp)
  · exact mem_union_right _ (by rw [if_pos (step _ hb n e)];simp)
  exact (ori _ _ px e).elim

set_option maxHeartbeats 2500000 in
theorem initialOnePlus (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 2 ≤ m) (room : l+4+2*m ≤ k) : OneSitePlus A k m l := by
  obtain ⟨B,f,ord,tall,a,ha,b,hb,c,hc,d,hd,ab,bc,ad,sep,nice⟩ :=
    forkStockOne ori chi (m:=m) (by omega) (by omega)
  by_contra bad
  let Z : Finset V := {a,b,c,d}
  have i := laterListPlus (Z:=Z) (r:=a) (tall a ha) (.inl rfl) ori ord room hc ha hd hb bc
    (by ext; simp [Z];tauto) (fun v va vd vb pay =>
      permuteOnePlus ori ord ha hb hd (by grind only) (by grind only) (by grind only) ab va vb vd pay) bad
  have j := laterListPlus (Z:=Z) (r:=a) (tall a ha) (.inr rfl) ori ord room hd hb hc ha ad
    (by ext; simp [Z];tauto) (fun v vb vc va pay =>
      permuteOnePlus ori ord ha hb hc (by grind only) (by grind only) (by grind only) ab va vb vc pay) bad
  have hi := tall a ha
  refine bad ⟨a,b,c,d,ab,bc,ad,sep,.inr (by omega),tall _ hb,tall _ hc,tall _ hd,middleThree ori (ord.2 b hb) ab,_,_,i,j,?_⟩
  unfold NiceOne at nice
  split_ifs <;> grind only


end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
set_option maxHeartbeats 4000000 in
theorem expandFirstExtra (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} {J Hx G : ℕ} (shape : ExtraTips T r s t₀ d C false J Hx G)
    (jp : 0 < J) (hp : 0 < Hx) (gp : 0 < G) (roomy : 3 ≤ Hx+G)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  change T.Adj r d at arm
  have sz : 2 ≤ C.card := by rw [shape.total];omega
  have cov : ∀ i ∈ C, T.Adj s i ∨ T.Adj t₀ i ∨ T.Adj d i := shape.cover
  have core := shape.core
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 4+C.card := by
    have eq := card_sdiff_add_card_eq_card shape.sub
    rw [core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2] at eq
    exact eq.symm
  have lc : Fintype.card (Leaves T) = k-4-C.card := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,count];omega
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  have term : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := cov _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have pick (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (term _ i.property j e)⟩,e⟩
  choose leaf edge using pick
  have inj : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (uniq _ _ _ h (edge j))
  have room : (wants T r).card + 4 + 2*C.card ≤ k := by
    have le := card_le_card_of_injOn leaf (s:=univ) (t:=(wants T r)ᶜ)
      (by intro i _;apply mem_compl.mpr;intro h
          exact (off i i.property).1 (uniq _ _ _ (edge i) (mem_filter.mp h).2)) inj.injOn
    rw [card_univ,Fintype.card_coe,card_compl,lc] at le
    omega
  obtain ⟨a,b,c,w,ab,bc,aw,n,da,db,dc,dw,bb,i,j,cc,ww,ii,jj,zero⟩ :=
    initialOnePlus ori chi sz room
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  let cost := rootPrice A Z a k C.card (wants T r).card
  let U v := (exits A Z v).filter fun z => cost z < C.card
  let F (i : ↥C) := U (if T.Adj d i.val then w else if T.Adj t₀ i.val then c else b)
  have clip (v) (q) (hq : q ≤ C.card) (δ)
      (h : TicketLoss A Z a k C.card (wants T r).card v δ) :
      q ≤ ((U v).filter fun z => cost z < q).card + δ := by
    refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro z hz
    obtain ⟨hh,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,le.trans_le hq⟩,le⟩
  refine turnExpands ori hk tree root C shape.sub term g ?_ ?_ (e:=r) (by rw [core];simp)
    F ?_ cost sz ?_ ?_ ?_
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc

    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp (mem_filter.mp hp).1
    refine ⟨out,?_⟩
    intro j ed
    have := cov _ i.property
    change A (if T.Adj d i.val then w else if T.Adj t₀ i.val then c else b) p at e
    grind (splits := 32)
  · let p (u : ↥C) := if T.Adj d u.val then (2 : Fin 3) else if T.Adj t₀ u.val then 1 else 0
    let L (t : Fin 3) := U (if t=0 then b else if t=1 then c else w)
    have lists (u) : F u = L (p u) := by unfold F L p;split_ifs <;> first | rfl | omega
    have blocks : ThreeBlocks F (U b) (U c) (U w) J Hx G :=
      mkBlocks p L lists (fun t => le_of_eq (shape.sizes t))
    exact threePayCuts F cost blocks shape.total roomy
      (r:=i) (t:=j) (by omega) (fun q hq => clip b q hq 3 bb)
      (fun q hq => clip c q hq i cc) (fun q hq => clip w q hq j ww)
  · intro u z _ j' hj le
    rw [im,show Z.card = 4 from H]
    unfold cost rootPrice at le
    split at le <;> omega
  intro p _ fp
  simp only [im,lc]
  have help := rootPayment (Z:=Z) ori (a:=a) (by simp [Z]) H sz room da
    (by intro v hv ne; simp only [Z,mem_insert,mem_singleton] at hv;grind) p
    (Fintype.card_coe C) (by
      intro y bad
      have e : cost (p y) < C.card := (mem_filter.mp (fp y)).2
      unfold cost rootPrice at e
      split at e
      · tauto
      omega)
  rcases help with ⟨hi,ex,real⟩|ex
  · left
    rw [gr,show Z.card = 4 from H]
    refine ⟨?_,ex,real⟩
    intro v hv ne
    apply hi
    · rw [← im];exact mem_image_of_mem _ hv
    rw [← gr]
    rw [core] at hv
    simp only [mem_insert,mem_singleton] at hv
    grind
  right
  rw [gr]
  exact ex

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {P D : Finset V} {l : ℕ} {u : V}

theorem minMiddle (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k 4 m)
    (room : l+4+2*m ≤ k) (xu : A x u) (uc : A u c) (ud : A u d)
    (pay : l=0 ∨ l+4+m ≤ deg A u + 2) :
    ∃ b, A x b ∧ A b c ∧ A b d ∧ MiddlePay A {x,b,c,d} ∅ b m l ∧
      SideLoss A {x,b,c,d} ∅ b k m l x 4 := by
  let M := univ.filter fun y => A x y ∧ A y c ∧ A y d ∧ (l=0 ∨ l+4+m ≤ deg A y + 2)
  have ok : u ∈ M := mem_filter.mpr ⟨mem_univ _,xu,uc,ud,pay⟩
  obtain ⟨b,hb,lo⟩ := exists_min_image M (deg A) ⟨u,ok⟩
  obtain ⟨_,xb,bc,bd,mid⟩ := mem_filter.mp hb
  refine ⟨b,xb,bc,bd,by unfold MiddlePay;tauto,?_⟩
  have payX := pivotFour (b:=b) (c:=c) (d:=d) ori st (by
    intro y _ xy yc yd dy
    exact lo y (mem_filter.mpr ⟨mem_univ _,xy,yc,yd,by omega⟩))
  intro q hq
  refine (payX q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro y hy
  obtain ⟨yy,pr⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨yy,notMem_empty _⟩,by unfold forkFee;split <;> omega⟩

theorem saveMiddle {R : Finset V}
    (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k 4 m)
    (low : deg A u + m + 1 < k)
    (small : (D.filter (A x)).card ≤ 2) (hc : c ∈ D) (hd : d ∈ D) (sub : R ⊆ D) :
    SideLoss A {x,u,c,d} R u k m l x 4 := by
  let Z : Finset V := {x,u,c,d}
  intro q hq
  by_cases sm : q ≤ 4
  · omega
  let U := ((exits A Z x) \ R).filter fun v => forkFee A Z u k m l v < q
  have off := st.2 (q-3) (by omega)
  have subU : offers A P x k 4 (q-3) ⊆ U ∪ D.filter (A x) := by
    intro y hy
    obtain ⟨i,_,xy,pay⟩ := mem_filter.mp hy
    have le : freeDeg A P y ≤ deg A y :=
      card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
    have nb : y ≠ u := by rintro rfl;omega
    have nx : y ≠ x := by rintro rfl;exact ori _ _ xy xy
    by_cases e : y ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨e,xy⟩)
    have n : y ∉ Z := by simp only [Z,mem_insert,mem_singleton];grind
    have spent := spentBound (Z:=P) (W:=Z) (D:={u,c,d}) (v:=y) (A:=A) (by
      intro z hz _ yz
      exact (mem_insert.mp hz).resolve_left (by rintro rfl;exact ori _ _ xy yz))
    have := card_insert_le u ({c,d} : Finset V)
    have := card_insert_le c ({d} : Finset V)
    rw [card_singleton] at this
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨i,n,xy⟩,
      fun h => e (sub h)⟩,by unfold forkFee;split <;> omega⟩)
  exact show q ≤ U.card + 4 from by
    have := (card_le_card subU).trans (card_union_le U _)
    omega

theorem lastMiddle {q : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (st : Stock A P x k 4 m)
    (h : x ∈ Z) (sz : Z.card = 4) (high : k ≤ deg A b + 3)
    (hl : 0 < l) (eq : l+4+2*m=k) (qm : q=m) :
    q ≤ (((exits A Z x) \ ∅).filter fun v => forkFee A Z b k m l v < q).card + 4 := by
  by_cases sm : q ≤ 4
  · omega
  let U := ((exits A Z x) \ ∅).filter fun v => forkFee A Z b k m l v < q
  have off := st.2 (q-2) (by omega)
  have sub : offers A P x k 4 (q-2) ⊆ U ∪ Z.erase x := by
    intro y hy
    obtain ⟨i,_,xy,pay⟩ := mem_filter.mp hy
    have nx : y ≠ x := by rintro rfl;exact ori _ _ xy xy
    by_cases e : y ∈ Z
    · exact mem_union_right _ (mem_erase.mpr ⟨nx,e⟩)
    have spent := spentBound (Z:=P) (W:=Z) (D:=Z.erase x) (v:=y) (A:=A) (by
      intro z hz _ yz
      exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xy yz,hz⟩)
    rw [card_erase_of_mem h] at spent
    refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨i,e,xy⟩,
      notMem_empty _⟩,?_⟩)
    rw [forkFee,if_pos ⟨high,hl,eq,by omega⟩]
    omega
  exact show q ≤ U.card + 4 from by
    have e := (card_le_card sub).trans (card_union_le U _)
    rw [card_erase_of_mem h] at e
    omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {D : Finset V} {l : ℕ} {u : V}
def TwoSitePlus (A : V → V → Prop) (k m l : ℕ) :=
  ∃ a b c d D, A a b ∧ A b c ∧ A b d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    MiddlePay A {a,b,c,d} D b m l ∧
    k ≤ deg A a + 3 ∧ k ≤ deg A c + 3 ∧ k ≤ deg A d + 3 ∧
    SideLoss A {a,b,c,d} D b k m l a 4 ∧
    SideLoss A {a,b,c,d} D b k m l c 0 ∧ SideLoss A {a,b,c,d} D b k m l d 2

set_option maxHeartbeats 2000000 in
theorem placeTwoPlus (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 4 m) (hi : ∀ i ∈ B, k ≤ deg A i + 3)
    (hx : x ∈ B) (xv : A x u) (pool : D ⊆ B) (later : ∀ y ∈ D, f x < f y ∧ A u y)
    (size : 2 ≤ D.card) (room : l+4+2*m ≤ k)
    (pay : l=0 ∨ l+4+m ≤ deg A u + 2 ∨ (l=1 ∧ 3 ≤ D.card ∧ (D.filter (A x)).card ≤ 2)) :
    TwoSitePlus A k m l := by
  obtain ⟨c,hc,mc⟩ := exists_max_image D f (card_pos.mp (by omega))
  have ce := card_erase_of_mem hc
  obtain ⟨d,hd,md⟩ := exists_max_image (D.erase c) f (card_pos.mp (by omega))
  obtain ⟨dc,dd⟩ := mem_erase.mp hd
  have lt (y) (hy : y ∈ D.erase c) : f y < f c :=
    lt_of_le_of_ne (mc y (mem_erase.mp hy).2)
      (fun e => (mem_erase.mp hy).1 (ord.1 (pool (mem_erase.mp hy).2) (pool hc) e))
  let R := (D.erase c).erase d
  have sc : R ⊆ beforeSet B f c := fun _ h => mem_filter.mpr
    ⟨pool (mem_erase.mp (mem_erase.mp h).2).2,lt _ (mem_erase.mp h).2⟩
  have sd : R ⊆ beforeSet B f d := by
    intro v hv
    obtain ⟨n,j⟩ := mem_erase.mp hv
    have bv := pool (mem_erase.mp j).2
    exact mem_filter.mpr ⟨bv,lt_of_le_of_ne (md _ j) (fun e => n (ord.1 bv (pool dd) e))⟩
  obtain ⟨xc,uc⟩ := later c hc
  obtain ⟨xd,ud⟩ := later d dd
  have irr (i) : ¬ A i i := fun a => ori _ _ a a
  obtain ⟨v,W,xv',vc,vd,mid,rt,sc',sd'⟩ :
      ∃ v W, A x v ∧ A v c ∧ A v d ∧ MiddlePay A {x,v,c,d} W v m l ∧
        SideLoss A {x,v,c,d} W v k m l x 4 ∧ W ⊆ beforeSet B f c ∧ W ⊆ beforeSet B f d := by
    by_cases can : l=0 ∨ l+4+m ≤ deg A u + 2
    · obtain ⟨v,xv',vc,vd,mid,rt⟩ := minMiddle ori (ord.2 x hx) room xv uc ud can
      exact ⟨v,∅,xv',vc,vd,mid,rt,empty_subset _,empty_subset _⟩
    obtain ⟨e,n,small⟩ := (pay.resolve_left (by tauto)).resolve_left (by tauto)
    have hr : 0 < R.card := by unfold R;rw [card_erase_of_mem hd,ce];omega
    obtain ⟨v,hv⟩ := card_pos.mp hr
    obtain ⟨nd,h⟩ := mem_erase.mp hv
    obtain ⟨nc,j⟩ := mem_erase.mp h
    obtain ⟨xv'',uv⟩ := later _ j
    refine ⟨u,R,xv,uc,ud,.inr (.inr ⟨e,v,hv,by simp;grind,uv⟩),
      saveMiddle ori (ord.2 x hx) (by omega) small hc dd ?_,sc,sd⟩
    exact fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  clear sc sd
  let L : Finset V := {x,v,c,d}
  have cu := ori _ _ vc
  have du := ori _ _ vd
  have pc : x ∈ beforeSet B f c := mem_filter.mpr ⟨hx,xc⟩
  have pd : x ∈ beforeSet B f d := mem_filter.mpr ⟨hx,xd⟩
  have cd : d ∈ beforeSet B f c := mem_filter.mpr ⟨pool dd,lt d hd⟩
  refine ⟨x,v,c,d,W,xv',vc,vd,by grind,mid,hi x hx,hi _ (pool hc),hi _ (pool dd),rt,?_,?_⟩
  · apply positionSide ori (ord.2 _ (pool hc)) (by simp) (by simp [beforeSet]) sc'
    have cut : L \ beforeSet B f c ⊆ {v,c} := by
      intro w hw
      simp only [L,mem_sdiff,mem_insert,mem_singleton] at hw ⊢
      grind
    have none : ahead A L (beforeSet B f c) c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨g,o⟩ := mem_filter.mp hw
      have := cut g
      simp only [mem_insert,mem_singleton] at this
      grind
    change 4 + (L \ _).card - 6 + (ahead A L _ _).card ≤ 0
    rw [none,card_empty]
    have := card_le_card cut
    have := card_insert_le v ({c} : Finset V)
    rw [card_singleton] at this
    omega
  apply positionSide ori (ord.2 _ (pool dd)) (by simp) (by simp [beforeSet]) sd'
  have cut : L \ beforeSet B f d ⊆ {v,c,d} := by
    intro w hw
    simp only [L,mem_sdiff,mem_insert,mem_singleton] at hw ⊢
    grind
  have one : ahead A L (beforeSet B f d) d ⊆ {c} := by
    intro w hw
    obtain ⟨g,o⟩ := mem_filter.mp hw
    have := cut g
    simp only [mem_insert,mem_singleton] at this ⊢
    grind
  change 4 + (L \ _).card - 6 + (ahead A L _ _).card ≤ 2
  have := card_le_card cut
  have := card_le_card one
  rw [card_singleton] at this
  have := card_insert_le v ({c,d} : Finset V)
  have := card_insert_le c ({d} : Finset V)
  rw [card_singleton] at this
  omega

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {B D P : Finset V} {f : V → ℕ} {b : V} {l δ : ℕ}

set_option maxHeartbeats 2000000 in
theorem sideOrPlacePlus (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 4 m) (hi : ∀ i ∈ B, k ≤ deg A i + 3)
    (room : l+4+2*m ≤ k) (sub : Z ⊆ B) (xz : x ∈ Z) (sz : Z.card = 4) (hx : x ∈ B) (hb : b ∈ B)
    (prior : δ = 4 ∨ ∃ y ∈ Z, A y x)
    (bound : (ahead A Z (beforeSet B f x) x).card ≤ δ)
    (bad : ¬ TwoSitePlus A k m l) : SideLoss A Z ∅ b k m l x δ := by
  intro q hq
  by_contra! fail
  let P := beforeSet B f x
  let U := ((exits A Z x) \ ∅).filter fun v => forkFee A Z b k m l v < q
  have off := (ord.2 _ hx).2 (q-1) (by omega)
  have miss : ¬ offers A P x k 4 (q-1) ⊆ U ∪ ahead A Z P x := by
    intro s
    have := (card_le_card s).trans (card_union_le U _)
    unfold U P at *
    omega
  obtain ⟨v,hv,n⟩ := not_subset.mp miss
  obtain ⟨i,np,xv,pay⟩ := mem_filter.mp hv
  have out : v ∉ Z := fun e => n (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,np⟩,xv⟩))
  have le : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have cost : q ≤ forkFee A Z b k m l v := by
    by_contra! h
    exact n (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨i,out,xv⟩,notMem_empty _⟩,h⟩))
  let R := ahead A Z P v
  have spent := spentBound (Z:=P) (W:=Z) (v:=v) (A:=A) (D:=R)
    (fun _ h j e => mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,j⟩,e⟩)
  have lim : q ≤ k-(5+freeDeg A Z v) := by unfold forkFee at cost;split at cost <;> omega
  have inB : R ⊆ B := fun _ h => sub (mem_sdiff.mp (mem_filter.mp h).1).1
  apply bad
  refine placeTwoPlus ori ord hi hx xv inB ?_ (by omega) room ?_
  · intro y hy
    obtain ⟨h,vy⟩ := mem_filter.mp hy
    have ne : f y ≠ f x := fun e => ori _ _ xv (ord.1 (inB hy) hx e ▸ vy)
    have nn : ¬ f y < f x := fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨inB hy,h'⟩)
    exact ⟨by omega,vy⟩
  have high := hi b hb
  unfold forkFee at cost
  split at cost
  · omega
  next n =>
    by_cases t : l=0 ∨ l+4+m ≤ deg A v + 2
    · tauto
    have low : freeDeg A Z v < m := by
      by_contra! r
      exact n ⟨high,by omega,by omega,r⟩
    have cap : R.card ≤ 3 := by
      exact le_trans (card_le_card (show R ⊆ Z.erase x from by
        intro y hy
        obtain ⟨h,e⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xv e,(mem_sdiff.mp h).1⟩)) (by
          rw [card_erase_of_mem xz];omega)
    right
    right
    refine ⟨by omega,by omega,?_⟩
    rcases prior with e|⟨y,hy,yx⟩
    · have endq := lastMiddle ori (ord.2 _ hx) xz sz high (l:=l) (by omega) (by omega)
        (q:=q) (by omega)
      omega
    have ne : y ≠ x := by rintro rfl;exact ori _ _ yx yx
    have small : R.filter (A x) ⊆ (Z.erase x).erase y := by
      intro z hz
      obtain ⟨zr,xz'⟩ := mem_filter.mp hz
      obtain ⟨zh,vz⟩ := mem_filter.mp zr
      exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ yx xz',
        mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xv vz,(mem_sdiff.mp zh).1⟩⟩
    refine (card_le_card small).trans ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hy⟩),card_erase_of_mem xz,sz]

set_option maxHeartbeats 1200000 in
theorem initialTwoPlus (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hm : 3 ≤ m) (room : l+4+2*m ≤ k) : TwoSitePlus A k m l := by
  obtain ⟨B,f,ord,tall,a,ha,b,hb,c,hc,d,hd,ab,bc,bd,sep,nice⟩ :=
    forkStockTwo ori chi (m:=m) (by omega) (by omega)
  by_contra bad
  let Z : Finset V := {a,b,c,d}
  have s : Z ⊆ B := by
    intro v hv
    simp only [Z,mem_insert,mem_singleton] at hv
    grind
  have card : Z.card = 4 := by
    unfold Z
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have := tall _ hb
  refine bad ⟨a,b,c,d,∅,ab,bc,bd,sep,.inr (.inl (by omega)),tall _ ha,tall _ hc,
    tall _ hd,sideOrPlacePlus ori ord tall room s (by simp) card ha hb (.inl rfl)
      ((card_le_card (show ahead A Z (beforeSet B f a) a ⊆ Z from
        fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1)).trans card.le) bad,
    sideOrPlacePlus ori ord tall room s (by simp) card hc hb (.inr ⟨b,by simp,bc⟩) ?_ bad,
    sideOrPlacePlus ori ord tall room s (by simp) card hd hb (.inr ⟨b,by simp,bd⟩) ?_ bad⟩
  · suffices ahead A Z (beforeSet B f c) c = ∅ by rw [this];simp
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have m' := (mem_sdiff.mp h).1
    have lt : f c < f v := by
      have ne : f v ≠ f c := by
        intro he
        have eq := ord.1 (s m') hc he
        subst v
        exact ori _ _ e e
      have nn : ¬ f v < f c := fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨s m',h'⟩)
      omega
    simp only [Z,mem_insert,mem_singleton] at m'
    unfold NiceTwo EarlyArc at nice
    have := ori _ _ bc
    grind
  have one : ahead A Z (beforeSet B f d) d ⊆ {a,c} := by
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have m' := (mem_sdiff.mp h).1
    simp only [Z,mem_insert,mem_singleton] at m' ⊢
    grind
  exact (card_le_card one).trans (by rw [card_pair sep.2.1])

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
set_option maxHeartbeats 4000000 in
theorem expandSecondExtra (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} {J Hx G : ℕ} (shape : ExtraTips T r s t₀ d C true J Hx G)
    (jp : 0 < J) (hp : 2 ≤ Hx) (_gp : 0 < G) (roomy : 4 ≤ Hx+G)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  change T.Adj s d at arm
  have hm : 3 ≤ C.card := by rw [shape.total];omega
  have sz : 2 ≤ C.card := by omega
  have cov : ∀ i ∈ C, T.Adj r i ∨ T.Adj t₀ i ∨ T.Adj d i := shape.cover
  have core := shape.core
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 4+C.card := by
    have eq := card_sdiff_add_card_eq_card shape.sub
    rw [core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2] at eq
    exact eq.symm
  have lc : Fintype.card (Leaves T) = k-4-C.card := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,count];omega
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  have term : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := cov _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have pick (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (term _ i.property j e)⟩,e⟩
  choose leaf edge using pick
  have inj : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (uniq _ _ _ h (edge j))
  have room : (wants T s).card + 4 + 2*C.card ≤ k := by
    have le := card_le_card_of_injOn leaf (s:=univ) (t:=(wants T s)ᶜ)
      (by intro i _;apply mem_compl.mpr;intro h
          exact (off i i.property).2.1 (uniq _ _ _ (edge i) (mem_filter.mp h).2)) inj.injOn
    rw [card_univ,Fintype.card_coe,card_compl,lc] at le
    omega
  obtain ⟨a,b,c,w,D,ab,bc,bw,n,db,da,dc,dw,aa,cc,ww⟩ :=
    initialTwoPlus ori chi hm room
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  let cost := forkFee A Z b k C.card (wants T s).card
  let U v := ((exits A Z v) \ D).filter fun z => cost z < C.card
  let F (i : ↥C) := U (if T.Adj d i.val then w else if T.Adj t₀ i.val then c else a)
  have clip (v) (q) (hq : q ≤ C.card) (δ)
      (h : SideLoss A Z D b k C.card (wants T s).card v δ) :
      q ≤ ((U v).filter fun z => cost z < q).card + δ := by
    refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro z hz
    obtain ⟨hh,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,le.trans_le hq⟩,le⟩
  refine turnExpands ori hk tree root C shape.sub term g ?_ ?_ (e:=s) (by rw [core];simp)
    F ?_ cost sz ?_ ?_ ?_
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc

    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    refine ⟨out,?_⟩
    intro j ed
    have := cov _ i.property
    change A (if T.Adj d i.val then w else if T.Adj t₀ i.val then c else a) p at e
    grind
  · let p (u : ↥C) := if T.Adj d u.val then (2 : Fin 3) else if T.Adj t₀ u.val then 1 else 0
    let L (t : Fin 3) := U (if t=0 then a else if t=1 then c else w)
    have lists (u) : F u = L (p u) := by unfold F L p;split_ifs <;> first | rfl | omega
    have blocks : ThreeBlocks F (U a) (U c) (U w) J Hx G :=
      mkBlocks p L lists (fun t => le_of_eq (shape.sizes t))
    exact threePayCuts F cost blocks shape.total roomy
      (r:=0) (t:=2) (by omega) (fun q hq => clip a q hq 4 aa)
      (fun q hq => clip c q hq 0 cc) (fun q hq => clip w q hq 2 ww)
  · intro u z _ j' hj le
    rw [im,show Z.card = 4 from H]
    unfold cost forkFee at le
    split at le <;> omega
  intro p _ fp
  simp only [im,lc]
  have help := middlePayment (Z:=Z) ori (a:=b) (by simp [Z]) H hm room db ⟨a,by simp [Z],ab⟩
    (by intro v hv ne; simp only [Z,mem_insert,mem_singleton] at hv;grind) p
    (Fintype.card_coe C) (fun i => (mem_sdiff.mp (mem_filter.mp (fp i)).1).2) (by
      intro y bad
      have e : cost (p y) < C.card := (mem_filter.mp (fp y)).2
      unfold cost forkFee at e
      split at e
      · tauto
      omega)
  rcases help with ⟨hi,ex,real⟩|ex
  · left
    rw [gs,show Z.card = 4 from H]
    refine ⟨?_,ex,real⟩
    intro v hv ne
    apply hi
    · rw [← im];exact mem_image_of_mem _ hv
    rw [← gs]
    rw [core] at hv
    simp only [mem_insert,mem_singleton] at hv
    grind
  right
  rw [gs]
  exact ex

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
def Weighted (u : Fin 3 → ℕ) (j h g : ℕ) :=
  ∀ i r s, (i = 0 ∨ i = j) → (r = 0 ∨ r = h) → (s = 0 ∨ s = g) →
    0 < i+r+s → (0 < i ∧ i+r+s ≤ u 0) ∨ (0 < r ∧ i+r+s ≤ u 1) ∨
      (0 < s ∧ i+r+s ≤ u 2)

def OrderFork (A : V → V → Prop) (B : Finset V) (f : V → ℕ) (t j h g : ℕ) :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, A a b ∧ A b c ∧ A b d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    let Z : Finset V := {a,b,c,d}
    let u (i : Fin 3) := if i=0 then a else if i=1 then c else d
    let debit (i : Fin 3) := tallDebit A Z (beforeSet B f (u i)) (u i) t
    (t = 5 → ∃ i, debit i ≤ 1) ∧ ∃ r : Fin 3 → ℕ, Weighted r j h g ∧
      ∀ i, ∃ y ∈ B, f (u i) ≤ f y ∧ r i ≤ max (j+h+g-debit i)
        ((B.filter (A y)).card - (Z.filter (A (u i))).card)

def Structural (t j h g : ℕ) :=
  ∀ {W : Type} [Fintype W] (E : W → W → Prop) (B : Finset W) (f : W → ℕ),
    (∀ x y, E x y → ¬ E y x) → Set.InjOn f (B : Set W) →
    ¬ Paint E B (2*t-4) → OrderFork E B f t j h g

abbrev GThree (g : ℕ) := Structural 4 1 1 g
abbrev GSeven (j g : ℕ) := Structural 5 j 1 g

omit [Fintype V] in
theorem coincide {j h g : ℕ} {u : Fin 3 → ℕ} (win : Weighted u j h g)
    (L : Fin 3 → Finset V) (cost : V → ℕ) (n m : ℕ)
    (le : ∀ i, ∀ q ≤ m, n ≤ q → u i + q ≤ countBelow cost q (L i) + m) :
    ∃ score : Finset V → ℕ, Weighted (fun i => score (L i)) j h g ∧
      ∀ i, ∀ q ≤ m, n ≤ q → score (L i) + q ≤ countBelow cost q (L i) + m := by
  let score (X : Finset V) := (univ.filter fun i => L i = X).sup u
  have inc (i) : u i ≤ score (L i) := le_sup (f:=u) (mem_filter.mpr ⟨mem_univ i,rfl⟩)
  refine ⟨score,?_,?_⟩
  · intro i r s ij rh sg pos
    have := inc 0
    have := inc 1
    have := inc 2
    have := win i r s ij rh sg pos
    dsimp only
    omega
  intro i q qm lo
  have b : score (L i) ≤ countBelow cost q (L i) + m - q := by
    apply Finset.sup_le
    intro t ht
    have h := le t q qm lo
    rw [(mem_filter.mp ht).2] at h
    omega
  omega
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
set_option maxHeartbeats 4000000 in
theorem expandCertified (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} {J Hx G : ℕ} (shape : ExtraTips T r s t₀ d C true J Hx G)
    (jp : 0 < J) (hp : 1 ≤ Hx) (gp : 1 ≤ G)
    {t : ℕ} (mode : t=4 ∨ t=5) (cert : Structural t J Hx G)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  change T.Adj s d at arm
  have hm : 3 ≤ C.card := by rw [shape.total];omega
  have sz : 2 ≤ C.card := by omega
  have cov : ∀ i ∈ C, T.Adj r i ∨ T.Adj t₀ i ∨ T.Adj d i := shape.cover
  have core := shape.core
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 4+C.card := by
    have eq := card_sdiff_add_card_eq_card shape.sub
    rw [core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2] at eq
    exact eq.symm
  have lc : Fintype.card (Leaves T) = k-4-C.card := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,count];omega
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  have term : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := cov _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have pick (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (term _ i.property j e)⟩,e⟩
  choose leaf edge using pick
  have inj : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (uniq _ _ _ h (edge j))
  have room : (wants T s).card + 4 + 2*C.card ≤ k := by
    have le := card_le_card_of_injOn leaf (s:=univ) (t:=(wants T s)ᶜ)
      (by intro i _;apply mem_compl.mpr;intro h
          exact (off i i.property).2.1 (uniq _ _ _ (edge i) (mem_filter.mp h).2)) inj.injOn
    rw [card_univ,Fintype.card_coe,card_compl,lc] at le
    omega
  obtain ⟨B,f,ord,bad,rich,prio⟩ := rankedTall (t:=t) (m:=C.card)
    (fun v => (tallOut A k t v).card) ori chi (by omega) (by omega) (by omega)
  have tall (x) (hx : x ∈ B) : k ≤ deg A x + (t-1) :=
    (rich x hx).trans (Nat.add_le_add_right (card_le_card
      (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩)) _)
  obtain ⟨a,ha,b,hb,c,hc,w,hw,ab,bc,bw,n,init,rk,win,lower⟩ := cert A B f ori ord.1 bad
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  let p (i : ↥C) := if T.Adj d i.val then (2 : Fin 3) else if T.Adj t₀ i.val then 1 else 0
  let u (i : Fin 3) := if i=0 then a else if i=1 then c else w
  have live (i : Fin 3) : u i ∈ B := by unfold u;split_ifs <;> assumption
  have inside (i : Fin 3) : u i ∈ Z := by unfold u;split_ifs <;> simp [Z]
  have le (i) (q) (qm : q ≤ C.card) (lo : t-2 ≤ q) :
      rk i + q ≤ countBelow (bill A Z k) q (exits A Z (u i)) + C.card := by
    have lo1 : t ≤ q+2 := by omega
    have lo2 : 0 < q := lt_of_lt_of_le (show 0 < t-2 by rcases mode with rfl|rfl <;> decide) lo
    obtain ⟨y,hy,lt,bd⟩ := lower i
    rw [← shape.total] at bd
    exact (Nat.add_le_add_right bd _).trans (tallFloor ori H ord tall prio
      (live i) (inside i) hy lt q qm lo1 lo2)
  obtain ⟨score,wins,prices⟩ := coincide win (fun i => exits A Z (u i)) (bill A Z k) _ _ le
  have base : ∀ i ∈ ({r,s,t₀,d} : Finset (Fin k)), k ≤ deg A (g i) + 1 + C.card := by
    intro i hi
    have h : g i ∈ B := by unfold g;split_ifs <;> assumption
    have := tall _ h
    omega
  have parents' (i : ↥C) (b') (e : T.Adj b' i.val) : g b' = u (p i) := by
    have := cov _ i.property
    unfold p
    split
    next hd => rw [uniq _ _ _ e hd,gd];rfl
    split
    next ht => rw [uniq _ _ _ e ht,gt];rfl
    have hr : T.Adj r i.val := by tauto
    rw [uniq _ _ _ e hr,gr];rfl
  have injG : Set.InjOn g (↑({r,s,t₀,d} : Finset (Fin k)) : Set (Fin k)) := by
    intro i hi j hj e
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  have arcs (i j) (e : T.Adj i j) (hj : j ∈ ({r,s,t₀,d} : Finset (Fin k))) :
      A (g i) (g j) := by
    simp only [mem_insert,mem_singleton] at hj
    grind
  rw [← core] at injG arcs base
  rcases mode with rfl|rfl
  · exact expandScores ori hk tree root C shape.sub term g injG arcs
      (fun i hi _ _ => .inl (base i hi)) Z im.symm H p u parents' shape.total hp gp
      (fun i => (shape.sizes i).le) score prices wins
  refine expandSeven ori hk tree root C shape.sub term g injG arcs
    (fun i hi _ _ => .inl (base i hi)) Z im.symm H p u parents' shape.total hp gp
    (fun i => (shape.sizes i).le) jp ?_ score prices wins
  obtain ⟨i,hi⟩ := init rfl
  exact ⟨i,_,ord.2 _ (live i),inside i,by simp [beforeSet],hi⟩

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
noncomputable def rootPriceTiny (A : V → V → Prop) (Z : Finset V) (a : V) (k m l : ℕ) (v : V) :=
  if k ≤ deg A a + 4 ∧ 0 < l ∧ l+4+2*m=k ∧ A v a ∧ m ≤ freeDeg A Z v then
    min (k - (5 + freeDeg A Z v)) (m-1) else k - (5 + freeDeg A Z v)

def TicketLossTiny (A : V → V → Prop) (Z : Finset V) (a : V) (k m l : ℕ) (x : V) (δ : ℕ) :=
  ∀ q ≤ m, q ≤ ((exits A Z x).filter fun v => rootPriceTiny A Z a k m l v < q).card + δ

theorem priceLETiny {a v : V} {l : ℕ} :
    rootPriceTiny A Z a k m l v ≤ k - (5 + freeDeg A Z v) := by
  unfold rootPriceTiny;split <;> omega

theorem ticketOfFourTiny {a : V} {l δ : ℕ} (h : fourCredit A Z k m x δ) :
    TicketLossTiny A Z a k m l x δ := by
  intro q hq
  refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,priceLETiny.trans_lt (mem_filter.mp hy).2⟩

set_option maxHeartbeats 2000000 in
theorem rootTransferTiny {l : ℕ} (three : m=3) {P D : Finset V} {p a b c r : V} (high : 0 < l → l+4+2*m=k → k ≤ deg A r + 4) (pos : r = a ∨ r = c) {δ : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (room : l+4+2*m ≤ k) (st : Stock A P p k 3 m) (eq : Z = {p,a,b,c}) (cap : D.card ≤ δ)
    (loss : ∀ t ∈ Z, t ∉ P → A p t → t ∈ D) :
    TicketLossTiny A Z r k m l p δ ∨
    ∃ v ∉ Z, A p v ∧ ((l = 0 ∨ l+4+m ≤ deg A v + 1) ∧ k ≤ deg A v + 5 ∧
      (0 < l → l+4+2*m=k → k ≤ deg A v + 4)) ∧
      a ∉ P ∧ b ∉ P ∧ c ∉ P ∧ A v a ∧ A v b ∧ A v c := by
  by_cases ok : TicketLossTiny A Z r k m l p δ
  · exact .inl ok
  right
  unfold TicketLossTiny at ok
  push Not at ok
  obtain ⟨q,hq,bad⟩ := ok
  have hi := st.2 (q-1) (by omega)
  let U := (exits A Z p).filter fun v => rootPriceTiny A Z r k m l v < q
  have miss : ¬ offers A P p k 3 (q-1) ⊆ U ∪ D := by
    intro t
    have := (card_le_card t).trans (card_union_le U D)
    unfold U at this;omega
  obtain ⟨v,hv,n⟩ := not_subset.mp miss
  obtain ⟨_,np,pv,pay⟩ := mem_filter.mp hv
  have out : v ∉ Z := fun e => n (mem_union_right _ (loss v e np pv))
  have le : freeDeg A P v ≤ deg A v :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have misscost : q ≤ rootPriceTiny A Z r k m l v := by
    by_contra! h
    exact n (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,out,pv⟩,h⟩))
  have lim := priceLETiny (A:=A) (Z:=Z) (a:=r) (l:=l) (k:=k) (m:=m) (v:=v)
  have large (i j : V) (cover : ∀ t ∈ Z, t ∉ P → A v t → t ∈ ({i,j} : Finset V)) :
      False := by
    have spent := spentBound cover
    have cc := card_insert_le i ({j} : Finset V)
    rw [card_singleton] at cc
    omega
  have := ori _ _ pv
  have aa := large b c
  have bb := large a c
  have cc := large a b
  rw [eq] at aa bb cc
  simp only [mem_insert,mem_singleton] at aa bb cc
  have all : (a ∉ P ∧ A v a) ∧ (b ∉ P ∧ A v b) ∧ (c ∉ P ∧ A v c) := by
    refine ⟨?_,?_,?_⟩
    · by_contra g;apply aa;grind
    · by_contra g;apply bb;grind
    by_contra g;apply cc;grind
  refine ⟨v,out,pv,?_,by tauto⟩
  have spent := spentBound (Z:=P) (W:=Z) (D:={a,b,c}) (v:=v) (A:=A) (by
    intro i hi _ vi
    rw [eq] at hi
    exact (mem_insert.mp hi).resolve_left (by rintro rfl;exact ori _ _ pv vi))
  have cc := card_insert_le a ({b,c} : Finset V)
  have dd := card_insert_le b ({c} : Finset V)
  rw [card_singleton] at dd
  have hvr : A v r := by rcases pos with rfl|rfl <;> tauto
  have aux : 0 < l → l+4+2*m=k → k ≤ deg A v + 4 := by
    intro hl eq'
    by_contra! fail
    unfold rootPriceTiny at misscost
    rw [if_pos (show k ≤ deg A r + 4 ∧ 0 < l ∧ l+4+2*m=k ∧ A v r ∧ m ≤ freeDeg A Z v from ⟨high hl eq',hl,eq',hvr,by omega⟩)] at misscost
    omega
  omega
variable {J : Type} [Fintype J] {l : ℕ}
theorem rootPaymentTiny {a : V} (three : m=3) (ori : ∀ x y, A x y → ¬ A y x)
    (h : a ∈ Z) (sz : Z.card = 4) (_hm : 2 ≤ m) (_room : l+4+2*m ≤ k)
    (da : l = 0 ∨ l+4+m ≤ deg A a + 1)
    (hi : ∀ v ∈ Z, v ≠ a → k ≤ deg A v + 4 ∨ (A a v ∧ k ≤ deg A v + 5))
    (g : J → V) (num : Fintype.card J = m)
    (ticket : ∀ i, k > freeDeg A Z (g i) + 4 + m →
      k ≤ deg A a + 4 ∧ 0 < l ∧ l+4+2*m=k ∧ A (g i) a) :
    let I := Z ∪ univ.image g
    ((∀ v ∈ Z, v ≠ a → k-4-m ≤ freeDeg A I v + m) ∧
      l ≤ freeDeg A I a ∧ ∀ i, k ≤ freeDeg A Z (g i) + 4 + m) ∨
      (m + l = k-4-m ∧ k-4-m ≤ freeDeg A I a + (m-1)) := by
  intro I
  have bound : I.card ≤ 4+m := by
    have cu : (univ.image g).card ≤ m := card_image_le.trans (by rw [card_univ,num])
    exact (card_union_le _ _).trans (by omega)
  have degree (v) (hv : v ∈ Z) : deg A v + 1 ≤ freeDeg A I v + I.card :=
    outside ori I (mem_union_left _ hv) 1 (.inl rfl)
  have deg1 := degree _ h
  by_cases normal : ∀ i, k ≤ freeDeg A Z (g i) + 4 + m
  · left
    refine ⟨?_,by omega,normal⟩
    intro v hv ne
    have := degree _ hv
    rcases hi _ hv ne with ok|⟨av,ok⟩
    · omega
    have more := outside ori I (mem_union_left _ hv) 2
      (.inr ⟨rfl,a,mem_union_left _ h,av⟩)
    change deg A v + 2 ≤ freeDeg A I v + I.card at more
    omega
  obtain ⟨i,bad⟩ := not_forall.mp normal
  obtain ⟨high,_,eq,pa⟩ := ticket i (by omega)
  have e := outside ori I (mem_union_left _ h) 2
    (.inr ⟨rfl,g i,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),pa⟩)
  change deg A a + 2 ≤ freeDeg A I a + I.card at e
  right;omega
def OneSitePlusTiny (A : V → V → Prop) (k m l : ℕ) :=
  ∃ a b c d, A a b ∧ A b c ∧ A a d ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (l = 0 ∨ l+4+m ≤ deg A a + 1) ∧
    k ≤ deg A b + 5 ∧ k ≤ deg A c + 3 ∧ k ≤ deg A d + 3 ∧
    TicketLossTiny A {a,b,c,d} a k m l b 2 ∧
    ∃ i j, TicketLossTiny A {a,b,c,d} a k m l c i ∧ TicketLossTiny A {a,b,c,d} a k m l d j ∧
      ((i ≤ 1 ∧ j ≤ 1 ∧ (i = 0 ∨ j = 0)) ∨
      (i=2 ∧ j=0 ∧ ∃ x y, x ≠ y ∧ x ∈ exits A {a,b,c,d} b ∧ y ∈ exits A {a,b,c,d} c ∧
        rootPriceTiny A {a,b,c,d} a k m l x < 2 ∧ rootPriceTiny A {a,b,c,d} a k m l y < 3))


end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {l : ℕ} {z u : V}
set_option maxHeartbeats 3000000 in
theorem rescueMiddle (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m) (three : m=3)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : f x < f y) (yz : f y < f z)
    (ux : A u x) (uy : A u y) (uz : A u z) (du : k ≤ deg A u + 5)
    (vout : v ∉ ({u,x,y,z} : Finset V)) (xv : A x v) (vu : A v u) (vy : A v y) (vz : A v z)
    (pay : l=0 ∨ l+4+m ≤ deg A v + 1) : OneSitePlusTiny A k m l := by
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have mx := totalDegree (ord.2 _ hx)
  have my := totalDegree (ord.2 _ hy)
  have mz := totalDegree (ord.2 _ hz)
  simp only [mem_insert,mem_singleton] at vout
  let Z : Finset V := {v,u,y,z}
  have xf : x ∈ exits A Z u := mem_filter.mpr ⟨mem_univ _,by simp [Z];grind,ux⟩
  have px : rootPriceTiny A Z v k m l x < 2 := by
    have e := consume (W:=Z) (D:={v,y,z}) (A:=A) (x:=x) (by
      intro w hw ew
      have := ori _ _ ux
      simp only [Z,mem_insert,mem_singleton] at hw ⊢;grind)
    have := card_insert_le v ({y,z} : Finset V)
    have := card_insert_le y ({z} : Finset V)
    rw [card_singleton] at this
    exact priceLETiny.trans_lt (by omega)
  have zy : y ∈ beforeSet B f z := mem_filter.mpr ⟨hy,yz⟩
  have yx : x ∈ beforeSet B f y := mem_filter.mpr ⟨hx,xy⟩
  have cz : fourCredit A Z k m z 0 := by
    apply smallLoss (D:=∅) (E:={v,u}) ori (ord.2 z hz)
    · intro i hi
      have := ori _ _ uz
      have := ori _ _ vz
      simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_empty]
  let P := beforeSet B f y
  have good : ∃ w, x ≠ w ∧ w ∈ exits A Z y ∧ rootPriceTiny A Z v k m l w < 3 := by
    have off := (ord.2 y hy).2 1 (by omega)
    have miss : ¬ offers A P y k 3 1 ⊆ {z} := by
      intro h
      have := card_le_card h
      rw [card_singleton] at this
      unfold P at *;omega
    obtain ⟨w,hw,nw⟩ := not_subset.mp miss
    obtain ⟨i,np,yw,pr⟩ := mem_filter.mp hw
    have out : w ∉ Z := by
      have := ori _ _ uy
      have := ori _ _ vy
      simp only [Z,mem_insert,mem_singleton] at nw ⊢
      grind
    have spent := spentBound (Z:=P) (W:=Z) (D:={v,u,z}) (v:=w) (A:=A) (by
      intro i hi _ wi
      have := ori _ _ yw
      simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind)
    have := card_insert_le v ({u,z} : Finset V)
    have := card_insert_le u ({z} : Finset V)
    rw [card_singleton] at this
    exact ⟨w,by rintro rfl;exact np yx,mem_filter.mpr ⟨i,out,yw⟩,priceLETiny.trans_lt (by omega)⟩
  obtain ⟨w,ne,wf,pw⟩ := good
  have one (a b : V) (ha : b ∈ exits A Z a) (cost : rootPriceTiny A Z v k m l b < 3) :
      TicketLossTiny A Z v k m l a 2 := by
    intro q hq
    by_cases sm : q ≤ 2
    · omega
    have pos := card_pos.mpr (show ((exits A Z a).filter
      (fun i => rootPriceTiny A Z v k m l i < q)).Nonempty from
        ⟨b,mem_filter.mpr ⟨ha,by omega⟩⟩)
    omega
  exact ⟨v,u,y,z,vu,uy,vz,by grind,pay,du,by omega,by omega,one u x xf (by omega),
    2,0,one y w wf pw,ticketOfFourTiny cz,.inr ⟨rfl,rfl,x,w,ne,xf,wf,px,pw⟩⟩

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {z u : V} {l : ℕ}
set_option maxHeartbeats 2500000 in
theorem placeOrderedPlusTiny (three : m=3) (room : l+4+2*m ≤ k) (ori : ∀ x y, A x y → ¬ A y x)
    (ord : Ordered A B f k 3 m)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : f x < f y) (yz : f y < f z)
    (arc : A x y ∨ A x z ∨ A y x ∨ A y z ∨ A z x ∨ A z y)
    (vx : A u x) (vy : A u y) (vz : A u z)
    (pay : (l = 0 ∨ l+4+m ≤ deg A u + 1) ∧ k ≤ deg A u + 5 ∧
      (0 < l → l+4+2*m=k → k ≤ deg A u + 4)) : OneSitePlusTiny A k m l := by
  let Z : Finset V := {u,x,y,z}
  have nx := ori _ _ vx
  have ny := ori _ _ vy
  have nz := ori _ _ vz
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have pm : x ∈ beforeSet B f y := mem_filter.mpr ⟨hx,xy⟩
  have pn : x ∈ beforeSet B f z := mem_filter.mpr ⟨hx,xy.trans yz⟩
  have po : y ∈ beforeSet B f z := mem_filter.mpr ⟨hy,yz⟩
  have cz : fourCredit A Z k m z 0 := by
    apply smallLoss (D:=∅) (E:={u}) ori (ord.2 z hz)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    simp
  have cy : fourCredit A Z k m y 1 := by
    apply smallLoss (D:={z}) (E:={u,z}) ori (ord.2 y hy)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_singleton]
  have mx := totalDegree (ord.2 _ hx)
  have my := totalDegree (ord.2 _ hy)
  have mz := totalDegree (ord.2 _ hz)
  have build (b c d : V) (eq : Z = {u,b,c,d})
      (perm : b ∈ ({x,y,z} : Finset V) ∧ c ∈ ({x,y,z} : Finset V) ∧ d ∈ ({x,y,z} : Finset V))
      (sep : b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (bc : A b c) (i j : ℕ) (p : fourCredit A Z k m c i) (q : fourCredit A Z k m d j)
      (hi : i ≤ 1) (hj : j ≤ 1) (e : i = 0 ∨ j = 0) : OneSitePlusTiny A k m l := by
    simp only [mem_insert,mem_singleton] at perm
    have bu : A u b := by grind
    have hb : b ∈ B := by grind
    have nd : c ≠ d := sep.2.2
    have step := rootTransferTiny three (D:={c,d}) (δ:=2) (p:=b) (r:=u)
      (a:=c) (b:=d) (c:=u) (Z:=Z) pay.2.2 (.inr rfl) ori room (ord.2 b hb)
      (by rw [eq];ext;simp;grind only) (by rw [card_pair nd]) (by
        intro j hj _ bj
        rw [eq] at hj
        have := ori _ _ bu
        simp only [mem_insert,mem_singleton] at hj ⊢;grind)
    rcases step with ok|⟨v,vout,bv,pv,nc,nd',_,vc,vd,vu⟩
    · rw [eq] at ok
      refine ⟨u,b,c,d,bu,bc,?_,?_,pay.1,?_,?_,?_,ok,i,j,?_,?_,.inl ⟨hi,hj,e⟩⟩
      all_goals first | rw [← eq];apply ticketOfFourTiny;assumption | grind
    have earlier : x ∉ beforeSet B f b := by
      by_cases h : b=x
      · rw [h]; simp [beforeSet]
      have mem : x ∈ Z := by simp [Z]
      rw [eq] at mem
      simp only [mem_insert,mem_singleton] at mem
      grind
    have bx : b = x := by grind
    subst b
    have vy' : A v y := by grind
    have vz' : A v z := by grind
    exact rescueMiddle ori ord three hx hy hz xy yz vx vy vz pay.2.1 vout bv vu vy' vz' pv.1
  by_cases a : A x y
  · exact build x y z rfl (by simp) (by grind) a 1 0 cy cz le_rfl (by decide) (.inr rfl)
  by_cases b : A x z
  · exact build x z y (by ext; simp [Z];grind only) (by simp) (by grind) b 0 1 cz cy
      (by decide) le_rfl (.inl rfl)
  have cx : fourCredit A Z k m x 1 := by
    apply smallLoss (D:=∅) (E:={u,y,z}) ori (ord.2 x hx)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_insert_of_notMem (by simp;grind),card_pair (by grind),card_empty]
  by_cases c : A y x
  · exact build y x z (by ext; simp [Z];grind only) (by simp) (by grind) c 1 0 cx cz
      le_rfl (by decide) (.inr rfl)
  by_cases d : A y z
  · exact build y z x (by ext; simp [Z];grind only) (by simp) (by grind) d 0 1 cz cx
      (by decide) le_rfl (.inl rfl)
  have cy' : fourCredit A Z k m y 0 := by
    apply smallLoss (D:=∅) (E:={u,z}) ori (ord.2 y hy)
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi;grind
    · intro i hi; simp only [Z,mem_insert,mem_singleton] at hi ⊢;grind
    rw [card_pair (by grind),card_empty]
  by_cases e : A z x
  · exact build z x y (by ext; simp [Z];grind only) (by simp) (by grind) e 1 0 cx cy'
      le_rfl (by decide) (.inr rfl)
  exact build z y x (by ext; simp [Z];grind only) (by simp) (by grind) (by tauto) 0 1 cy' cx
    (by decide) le_rfl (.inl rfl)

end OutwardFan
namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m a : ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

variable {I Z : Finset V} {L : ℕ} {u w : V} {v : Fin m → V} {h : Fin m}

variable {B : Finset V} {f : V → ℕ} {l : ℕ}

set_option maxHeartbeats 2500000 in
theorem permuteOnePlusTiny (three : m=3) (room : l+4+2*m ≤ k) (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 m)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (arc : A x y) (vx : A u x) (vy : A u y) (vz : A u z)
    (pay : (l = 0 ∨ l+4+m ≤ deg A u + 1) ∧ k ≤ deg A u + 5 ∧
      (0 < l → l+4+2*m=k → k ≤ deg A u + 4)) : OneSitePlusTiny A k m l := by
  have i : f x ≠ f y := fun e => xy (ord.1 hx hy e)
  have j : f x ≠ f z := fun e => xz (ord.1 hx hz e)
  have k' : f y ≠ f z := fun e => yz (ord.1 hy hz e)
  by_cases g : f x < f y ∧ f y < f z
  · exact placeOrderedPlusTiny three room ori ord hx hy hz g.1 g.2 (by grind only) vx vy vz pay
  by_cases g : f x < f z ∧ f z < f y
  · exact placeOrderedPlusTiny three room ori ord hx hz hy g.1 g.2 (by grind only) vx vz vy pay
  by_cases g : f y < f x ∧ f x < f z
  · exact placeOrderedPlusTiny three room ori ord hy hx hz g.1 g.2 (by grind only) vy vx vz pay
  by_cases g : f y < f z ∧ f z < f x
  · exact placeOrderedPlusTiny three room ori ord hy hz hx g.1 g.2 (by grind only) vy vz vx pay
  by_cases g : f z < f x ∧ f x < f y
  · exact placeOrderedPlusTiny three room ori ord hz hx hy g.1 g.2 (by grind only) vz vx vy pay
  exact placeOrderedPlusTiny three room ori ord hz hy hx (by omega) (by omega) (by grind only) vz vy vx pay

set_option maxHeartbeats 2500000 in
theorem laterListPlusTiny (three : m=3) {a b p r : V} (high : k ≤ deg A r + 3) (pos : r=a ∨ r=p)
    (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 m)
    (room : l+4+2*m ≤ k) (hx : x ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (_hp : p ∈ B) (px : A p x) (eq : Z = {x,a,b,p})
    (turn : ∀ v, A v a → A v b → A v p → ((l = 0 ∨ l+4+m ≤ deg A v + 1) ∧ k ≤ deg A v + 5 ∧
      (0 < l → l+4+2*m=k → k ≤ deg A v + 4)) → OneSitePlusTiny A k m l)
    (bad : ¬ OneSitePlusTiny A k m l) :
    TicketLossTiny A Z r k m l x
      ((if EarlyArc A f x a then 1 else 0)+(if EarlyArc A f x b then 1 else 0)) := by
  let D := (if EarlyArc A f x a then {a} else ∅ : Finset V) ∪
    (if EarlyArc A f x b then {b} else ∅ : Finset V)
  have bd : D.card ≤ (if EarlyArc A f x a then 1 else 0)+(if EarlyArc A f x b then 1 else 0) := by
    refine (card_union_le _ _).trans ?_
    split_ifs <;> simp
  have step (y) (hy : y ∈ B) (n : y ∉ beforeSet B f x) (e : A x y) : EarlyArc A f x y := by
    have ne : x ≠ y := by rintro rfl;exact ori _ _ e e
    have neq : f x ≠ f y := fun h => ne (ord.1 hx hy h)
    have nn : ¬ f y < f x := fun h => n (mem_filter.mpr ⟨hy,h⟩)
    exact ⟨e,by omega⟩
  refine (rootTransferTiny three (fun _ _ => by omega) pos ori room (ord.2 x hx) eq bd ?_).resolve_right ?_
  swap
  · rintro ⟨v,_,_,pay,_,_,_,va,vb,vp⟩
    exact bad (turn _ va vb vp pay)
  intro i hi n e
  rw [eq] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (ori _ _ e e).elim
  · exact mem_union_left _ (by rw [if_pos (step _ ha n e)];simp)
  · exact mem_union_right _ (by rw [if_pos (step _ hb n e)];simp)
  exact (ori _ _ px e).elim

set_option maxHeartbeats 2500000 in
theorem initialOnePlusTiny (three : m=3) (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (_hm : 2 ≤ m) (room : l+4+2*m ≤ k) : OneSitePlusTiny A k m l := by
  obtain ⟨B,f,ord,tall,a,ha,b,hb,c,hc,d,hd,ab,bc,ad,sep,nice⟩ :=
    forkStockOne ori chi (m:=m) (by omega) (by omega)
  by_contra bad
  let Z : Finset V := {a,b,c,d}
  have i := laterListPlusTiny three (Z:=Z) (r:=a) (tall a ha) (.inl rfl) ori ord room hc ha hd hb bc
    (by ext; simp [Z];grind only) (fun v va vd vb pay =>
      permuteOnePlusTiny three room ori ord ha hb hd (by grind only) (by grind only) (by grind only) ab va vb vd pay) bad
  have j := laterListPlusTiny three (Z:=Z) (r:=a) (tall a ha) (.inr rfl) ori ord room hd hb hc ha ad
    (by ext; simp [Z];grind only) (fun v vb vc va pay =>
      permuteOnePlusTiny three room ori ord ha hb hc (by grind only) (by grind only) (by grind only) ab va vb vc pay) bad
  have t := laterListPlusTiny three (Z:=Z) (r:=a) (tall a ha) (.inr rfl) ori ord room hb hc hd ha ab
    (by ext; simp [Z];grind only) (fun v vc vd va pay =>
      permuteOnePlusTiny three room ori ord ha hd hc (by grind only) (by grind only) (by grind only)
        ad va vd vc pay) bad
  have bb : TicketLossTiny A Z a k m l b 2 := by
    intro q hq
    have bound := t q hq
    split_ifs at bound <;> omega
  have hi := tall a ha
  have hh := tall b hb
  refine bad ⟨a,b,c,d,ab,bc,ad,sep,.inr (by omega),by omega,tall _ hc,tall _ hd,bb,_,_,i,j,.inl ?_⟩
  unfold NiceOne at nice
  split_ifs <;> grind only


end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
set_option maxHeartbeats 4000000 in
theorem expandFirstTiny (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : ExtraTips T r s t₀ d C false 1 1 1)

    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have arm := shape.arm
  have sep := shape.sep
  change T.Adj r d at arm
  have three : C.card = 3 := shape.total
  have sz : 2 ≤ C.card := by rw [shape.total];omega
  have cov : ∀ i ∈ C, T.Adj s i ∨ T.Adj t₀ i ∨ T.Adj d i := shape.cover
  have core := shape.core
  have count : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card = 4+C.card := by
    have eq := card_sdiff_add_card_eq_card shape.sub
    rw [core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2] at eq
    exact eq.symm
  have lc : Fintype.card (Leaves T) = k-4-C.card := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,count];omega
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e
  have term : ∀ i ∈ C, ∀ j, T.Adj i j → j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro i hi j e hj
    have := off _ hi
    by_cases jc : j ∈ C
    · have := cov _ jc
      grind
    have mem := mem_sdiff.mpr ⟨hj,jc⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have pick (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (shape.sub i.property)
    exact ⟨⟨j,mem_compl.mpr (term _ i.property j e)⟩,e⟩
  choose leaf edge using pick
  have inj : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (uniq _ _ _ h (edge j))
  have room : (wants T r).card + 4 + 2*C.card ≤ k := by
    have le := card_le_card_of_injOn leaf (s:=univ) (t:=(wants T r)ᶜ)
      (by intro i _;apply mem_compl.mpr;intro h
          exact (off i i.property).1 (uniq _ _ _ (edge i) (mem_filter.mp h).2)) inj.injOn
    rw [card_univ,Fintype.card_coe,card_compl,lc] at le
    omega
  obtain ⟨a,b,c,w,ab,bc,aw,n,da,db,dc,dw,bb,i,j,cc,ww,flag⟩ :=
    initialOnePlusTiny three ori chi sz room
  have H : ({a,b,c,w} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair n.2.2.2.2.2]
  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  let cost := rootPriceTiny A Z a k C.card (wants T r).card
  let U v := (exits A Z v).filter fun z => cost z < C.card
  let F (i : ↥C) := U (if T.Adj d i.val then w else if T.Adj t₀ i.val then c else b)
  have clip (v) (q) (hq : q ≤ C.card) (δ)
      (h : TicketLossTiny A Z a k C.card (wants T r).card v δ) :
      q ≤ ((U v).filter fun z => cost z < q).card + δ := by
    refine (h q hq).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro z hz
    obtain ⟨hh,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,le.trans_le hq⟩,le⟩
  refine turnExpands ori hk tree root C shape.sub term g ?_ ?_ (e:=r) (by rw [core];simp)
    F ?_ cost sz ?_ ?_ ?_
  · rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc

    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  · intro i j e hj
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind
  · intro i p hp
    rw [im]
    obtain ⟨_,out,e⟩ := mem_filter.mp (mem_filter.mp hp).1
    refine ⟨out,?_⟩
    intro j ed
    have := cov _ i.property
    change A (if T.Adj d i.val then w else if T.Adj t₀ i.val then c else b) p at e
    grind (splits := 32)
  · let p (u : ↥C) := if T.Adj d u.val then (2 : Fin 3) else if T.Adj t₀ u.val then 1 else 0
    let L (t : Fin 3) := U (if t=0 then b else if t=1 then c else w)
    have lists (u) : F u = L (p u) := by unfold F L p;split_ifs <;> first | rfl | omega
    have blocks : ThreeBlocks F (U b) (U c) (U w) 1 1 1 :=
      mkBlocks p L lists (fun t => le_of_eq (shape.sizes t))
    rcases flag with ⟨ii,jj,zero⟩|⟨rfl,rfl,x,y,ne,xb,yc,px,py⟩
    · exact threePayCuts F cost blocks shape.total (p:=2) (by decide)
        (r:=i) (t:=j) (by omega) (fun q hq => clip b q hq 2 bb)
        (fun q hq => clip c q hq i cc) (fun q hq => clip w q hq j ww)
    change cost x < 2 at px
    change cost y < 3 at py
    intro S q hq
    obtain ⟨i,r,s',cap,ij,rh,sg,ix,ry,sw⟩ := blocks.decomp S
    change S.card + q ≤ countBelow cost q (S.biUnion F) + C.card
    by_cases hw : 0 < s'
    · have := belowMono (cost:=cost) q (sw hw)
      have aw := clip w q hq 0 ww
      unfold countBelow at *
      omega
    by_cases hi : 0 < i
    · by_cases hr : 0 < r
      · by_cases low : q ≤ 1
        · omega
        have xx : x ∈ (S.biUnion F).filter fun z => cost z < q :=
          mem_filter.mpr ⟨ix hi (mem_filter.mpr ⟨xb,by omega⟩),by omega⟩
        by_cases mid : q ≤ 2
        · have := card_pos.mpr (show ((S.biUnion F).filter (fun z => cost z < q)).Nonempty from ⟨x,xx⟩)
          unfold countBelow
          omega
        have yy : y ∈ (S.biUnion F).filter fun z => cost z < q :=
          mem_filter.mpr ⟨ry hr (mem_filter.mpr ⟨yc,by omega⟩),by omega⟩
        have z := card_le_card (show ({x,y} : Finset V) ⊆ (S.biUnion F).filter (fun z => cost z < q) from insert_subset xx (singleton_subset_iff.mpr yy))
        rw [card_pair ne] at z
        unfold countBelow
        omega
      have := belowMono (cost:=cost) q (ix hi)
      have ax := clip b q hq 2 bb
      unfold countBelow at *
      omega
    by_cases hr : 0 < r
    · have := belowMono (cost:=cost) q (ry hr)
      have cy := clip c q hq 2 cc
      unfold countBelow at *
      omega
    omega
  · intro u z _ j' hj le
    rw [im,show Z.card = 4 from H]
    unfold cost rootPriceTiny at le
    split at le <;> omega
  intro p _ fp
  simp only [im,lc]
  have help := rootPaymentTiny three (Z:=Z) ori (a:=a) (by simp [Z]) H sz room da
    (by intro v hv ne; simp only [Z,mem_insert,mem_singleton] at hv;grind) p
    (Fintype.card_coe C) (by
      intro y bad
      have e : cost (p y) < C.card := (mem_filter.mp (fp y)).2
      unfold cost rootPriceTiny at e
      split at e
      · tauto
      omega)
  rcases help with ⟨hi,ex,real⟩|ex
  · left
    rw [gr,show Z.card = 4 from H]
    refine ⟨?_,ex,real⟩
    intro v hv ne
    apply hi
    · rw [← im];exact mem_image_of_mem _ hv
    rw [← gr]
    rw [core] at hv
    simp only [mem_insert,mem_singleton] at hv
    grind
  right
  rw [gr]
  exact ex

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
variable {d : Fin k} {J H G : ℕ}

theorem flipExtra (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ExtraTips T r s t₀ d C true J H G) :
    ExtraTips T r s d t₀ C true J G H := by
  have sep := shape.sep
  refine ⟨shape.rs,shape.arm,shape.st,by grind,
    shape.sub,by rw [shape.core];ext;simp;grind only,
    fun i h => (shape.cover i h).imp_right Or.symm,by rw [shape.total];omega,?_⟩
  obtain ⟨_,uniq⟩ := parents tree root
  intro u
  let v : Fin 3 := if u=0 then 0 else if u=1 then 2 else 1
  have step : ∀ i : ↥C,
      ((if T.Adj t₀ i.val then (2 : Fin 3) else if T.Adj d i.val then 1 else 0) = u) ↔
      ((if T.Adj d i.val then (2 : Fin 3) else if T.Adj t₀ i.val then 1 else 0) = v) := by
    intro i
    have no : T.Adj t₀ i.val → ¬ T.Adj d i.val := fun a b => sep.2.2.2.2.2 (uniq _ _ _ a b)
    unfold v
    split_ifs <;> first | omega | tauto
  rw [filter_congr (fun i _ => step i),shape.sizes]
  unfold v
  split_ifs <;> omega

theorem familyFirst (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ExtraTips T r s t₀ d C false J H G)
    (jp : 0 < J) (hp : 0 < H) (gp : 0 < G) (ok : 3 ≤ H+G ∨ J=1)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_cases e : 3 ≤ H+G
  · exact expandFirstExtra ori hk tree root shape jp hp gp e chi
  have eq : J=1 := by omega
  have eq' : H=1 := by omega
  have eq'' : G=1 := by omega
  subst J H G
  exact expandFirstTiny ori hk tree root shape chi

theorem familySecond (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ExtraTips T r s t₀ d C true J H G)
    (jp : 0 < J) (hp : 0 < H) (gp : 0 < G) (ok : 4 ≤ H+G)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_cases h : 2 ≤ H
  · exact expandSecondExtra ori hk tree root shape jp h gp ok chi
  exact expandSecondExtra ori hk tree root (flipExtra tree root shape) jp (by omega) hp (by omega) chi

theorem familyOneIf (g1 : GThree 1) (g2 : GThree 2)
    (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ExtraTips T r s t₀ d C true 1 H G)
    (hp : 0 < H) (gp : 0 < G)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_cases h : 4 ≤ H+G
  · exact familySecond ori hk tree root shape (by decide) hp gp h chi
  have small : H=1 ∧ G=1 ∨ H=1 ∧ G=2 ∨ H=2 ∧ G=1 := by omega
  rcases small with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact expandCertified ori hk tree root shape (by decide) hp gp (.inl rfl) g1 chi
  · exact expandCertified ori hk tree root shape (by decide) hp gp (.inl rfl) g2 chi
  exact expandCertified ori hk tree root (flipExtra tree root shape) (by decide) gp hp (.inl rfl) g2 chi

theorem familySevenIf (cert : GSeven J G)
    (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (shape : ExtraTips T r s t₀ d C true J 1 G)
    (jp : 0 < J) (gp : 0 < G)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T :=
  expandCertified ori hk tree root shape jp (by decide) gp (.inr rfl) cert chi

def ExtraCovered (T : Digraph (Fin k)) (r : Fin k) : Prop :=
  ∃ s t d C j h g, 0 < j ∧ 0 < h ∧ 0 < g ∧
    ((ExtraTips T r s t d C false j h g ∧ (3 ≤ h+g ∨ j=1)) ∨
      (ExtraTips T r s t d C true j h g ∧ 4 ≤ h+g))

def ExtraResidual : Prop :=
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
      4 ≤ (centres T).card → (¬ ∃ s t d C mid, SplitTips T r s t d C mid) →
      ¬ ExtraCovered T r →
        OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

theorem extra_iff : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ ExtraResidual := by

  rw [fork_iff]
  constructor
  · intro h n hn W _ E ori chi tree good base reach no unp br div many four old _
    exact h n hn W E ori chi tree good base reach no unp br div many four old
  intro h n hn W _ E ori chi tree good base reach no unp br div many four old
  by_cases e : ExtraCovered tree base
  · obtain ⟨s,t,d,D,j,u,v,jp,hp,gp,⟨shape,ok⟩|⟨shape,ok⟩⟩ := e
    · exact familyFirst ori hn good reach shape jp hp gp ok chi
    exact familySecond ori hn good reach shape jp hp gp ok chi
  exact h n hn W E ori chi tree good base reach no unp br div many four old e

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}

omit [Fintype V] in
theorem demandPrefix {J : Type} [Fintype J] (s D : J → ℕ) (r : ℕ) :
    (∀ q < r, q+1 ≤ ∑ i ∈ univ.filter (fun i => s i ≤ q), D i) ↔
    ∃ E : J → ℕ, (∀ i, E i ≤ D i) ∧ (∑ i, E i) = r ∧
      ∀ q < r, q+1 ≤ ∑ i ∈ univ.filter (fun i => s i ≤ q), E i := by
  constructor
  · induction r with
    | zero => exact fun _ => ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp,by simp⟩
    | succ r ih =>
      intro h
      obtain ⟨E,le,sz,old⟩ := ih (fun q sm => h q (by omega))
      let U := univ.filter (fun i => s i ≤ r)
      have ok : ∃ i ∈ U, E i < D i := by
        by_contra! no
        have cut : (∑ i ∈ U, D i) ≤ r := calc
          _ ≤ ∑ i ∈ U, E i := sum_le_sum no
          _ ≤ ∑ i, E i := sum_le_sum_of_subset (subset_univ U)
          _ = r := sz
        exact (Nat.not_succ_le_self _) ((h r (by omega)).trans cut)
      obtain ⟨i,hi,room⟩ := ok
      let F j := E j + if j = i then 1 else 0
      have inc : ∀ j, F j ≤ D j := by
        intro j
        unfold F
        split
        · subst j;omega
        simpa using le j
      refine ⟨F,inc,by simp [F,sum_add_distrib,sz],?_⟩
      intro q hq
      by_cases eq : q=r
      · subst q
        have all : (∑ j ∈ U, E j) = r := by
          apply le_antisymm
          · exact (sum_le_sum_of_subset (subset_univ U)).trans sz.le
          by_cases pos : r=0
          · omega
          have sub : univ.filter (fun j => s j ≤ r-1) ⊆ U := fun j hj =>
            mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hj).2 (by omega)⟩
          simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using
            (old (r-1) (by omega)).trans (sum_le_sum_of_subset sub)
        change r+1 ≤ ∑ j ∈ U, F j
        simp [F,sum_add_distrib,all,hi]
      exact (old q (by omega)).trans (sum_le_sum fun j _ => Nat.le_add_right _ _)
  rintro ⟨E,le,_,ok⟩ q hq
  exact (ok q hq).trans (sum_le_sum fun j _ => le j)

omit [Fintype V] in
theorem demandSmall {J : Type} [Fintype J] (s D : J → ℕ) (bound : ∀ i, s i ≤ 4) :
    (∀ q < (∑ i, D i), q+1 ≤ ∑ i ∈ univ.filter (fun i => s i ≤ q), D i) ↔
    ∃ E : J → ℕ, (∀ i, E i ≤ D i) ∧ (∑ i, E i) = min (∑ i, D i) 4 ∧
      ∀ q < min (∑ i, D i) 4, q+1 ≤ ∑ i ∈ univ.filter (fun i => s i ≤ q), E i := by
  rw [← demandPrefix]
  constructor
  · exact fun a q h => a q (by omega)
  intro a q h
  by_cases small : q < 4
  · exact a q (by omega)
  rw [filter_true_of_mem (by intro i _; exact (bound i).trans (by omega))]
  exact h
end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}

def FixedPlan (A : V → V → Prop) (k m N S R U : ℕ) :=
  ∃ (a b c d q : V) (I : Finset V) (p : Fin m → V), A a b ∧ A b c ∧ A c d ∧ a ≠ d ∧ A a q ∧
    {a,b,c,d} ⊆ I ∧ Function.Injective p ∧ (∃ t, p t = q) ∧
    (∀ t, p t ∈ I ∧ p t ∉ ({a,b,c,d} : Finset V) ∧ (p t ≠ q → A d (p t)) ∧
      k ≤ freeDeg A I (p t) + t.val + m + 4) ∧
    let H x := k ≤ freeDeg A I x + m + 4 + m
    (((H a ∨ N ≤ freeDeg A I a) ∧ H b ∧ H c ∧ H d) ∨
      (H a ∧ (H b ∨ S ≤ freeDeg A I b) ∧ H c ∧ H d) ∨
      (H a ∧ H b ∧ (H c ∨ R ≤ freeDeg A I c) ∧ H d) ∨
      (H a ∧ H b ∧ H c ∧ (H d ∨ U ≤ freeDeg A I d)))

set_option maxHeartbeats 5000000 in
theorem payFixed (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : Spur T r s t₀ d C false)
    (base : FixedPlan A k C.card (wants T r).card (wants T s).card (wants T t₀).card (wants T d).card) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨a,b,c,w,q,I,p,ab,bc,cw,n,xq,subI,ip,⟨t,pt⟩,price,cap⟩ := base
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have td := shape.td
  have oriT := tree.1
  have sep : r ≠ s ∧ r ≠ t₀ ∧ r ≠ d ∧ s ≠ t₀ ∧ s ≠ d ∧ t₀ ≠ d := by
    have := no r
    have := no s
    have := no t₀
    have := oriT _ _ st
    have := oriT _ _ td
    grind
  have H : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 4 := by
    rw [shape.core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have eq := card_sdiff_add_card_eq_card shape.sub
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  have sz := shape.size

  let g (i : Fin k) := if i=r then a else if i=s then b else if i=t₀ then c else w
  have gr : g r = a := by simp [g]
  have gs : g s = b := by simp [g,sep.1.symm]
  have gt : g t₀ = c := by unfold g;grind
  have gd : g d = w := by unfold g;grind
  let Z : Finset V := {a,b,c,w}
  have im : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g = Z := by
    rw [shape.core,image_insert,image_insert,image_insert,image_singleton,gr,gs,gt,gd]
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e

  have sub := shape.sub
  obtain ⟨j,aj,dj⟩ := shape.extra
  have cover (i : ↥C) : T.Adj (r) i.val ∨ T.Adj d i.val := by
    by_cases e : i=j
    · exact .inl (e.symm ▸ aj)
    exact .inr (dj i e)
  have terminal (i) (hi : i ∈ C) (l) (e : T.Adj i l) (hl : l ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : False := by
    have := off _ hi
    by_cases cl : l ∈ C
    · have g := cover ⟨l,cl⟩
      grind
    have mem := mem_sdiff.mpr ⟨hl,cl⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have inj : Set.InjOn g (↑(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : Set (Fin k)) := by
    rw [shape.core]
    intro i hi j hj e
    have := ori _ _ ab
    have := ori _ _ bc
    have := ori _ _ cw
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind (splits := 20)
  have arcs (i l) (e : T.Adj i l) (hj : l ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : A (g i) (g l) := by
    rw [shape.core] at hj
    simp only [mem_insert,mem_singleton] at hj
    grind

  let eqv := Fintype.equivFinOfCardEq (show Fintype.card (↥C) = C.card by simp)
  let idx := eqv.trans (Equiv.swap (eqv j) t)
  let f := p ∘ idx
  have fi : Function.Injective f := ip.comp idx.injective
  have fj : f j = q := by simp [f,idx,pt]
  have out (i) : f i ∉ Z := (price (idx i)).2.1
  have ed (i) (ne : i ≠ j) : A w (f i) :=
    (price (idx i)).2.2.1 (fun h => ne (fi (h.trans fj.symm)))
  have tip (i) : k ≤ freeDeg A I (f i) + (idx i).val + C.card + 4 := (price (idx i)).2.2.2
  have allowed (i : ↥C) : f i ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).image g ∧
      ∀ l, T.Adj l i.val → A (g l) (f i) := by
    rw [im]
    refine ⟨out i,?_⟩
    intro l e
    by_cases eq : i=j
    · subst i;rw [uniq _ _ _ e aj,fj];change A (g r) q;rw [gr];exact xq
    rw [uniq _ _ _ e (dj _ eq),gd];exact ed _ eq
  let G (i : Fin k) := if h : i ∈ C then f ⟨i,h⟩ else g i
  have gf (i : ↥C) : G i.val = f i := by simp [G,i.property]
  have sep (i : ↥C) (j) (hj : j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C) : f i ≠ g j :=
    fun e => (allowed i).1 (mem_image.mpr ⟨j,hj,e.symm⟩)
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
    · simpa [G,a,b] using (allowed ⟨j,b⟩).2 i e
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

  have safe : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image G ⊆ I := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    by_cases e : i ∈ C
    · rw [gf ⟨i,e⟩];exact (price (idx ⟨i,e⟩)).1
    apply subI
    change G i ∈ Z
    rw [← im]
    simp only [G,dif_neg e]
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,e⟩)
  have room (i) (l : Leaves T) (e : T.Adj i l.val) :
      freeDeg A (I) (G i) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G l).card := by
    apply card_le_card
    intro p h
    obtain ⟨_,ext,vp⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _,fun d => ext (safe d),fun a ha => ?_⟩
    rw [uniq _ _ _ ha e];exact vp
  have lc : Fintype.card (Leaves T) = k-C.card-4 := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin];omega
  have top (i : ↥C) (l : Leaves T) (e : T.Adj i.val l.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T G l).card + (idx i).val := by
    have h := room _ l e
    rw [gf] at h
    have p : k ≤ freeDeg A (I) (f i) + (idx i).val + C.card + 4 := tip i
    omega
  let H' (i) := k ≤ freeDeg A I (g i) + C.card + 4 + C.card
  have ex : ∃ x : Fin k, x ∈ ({r,s,t₀,d} : Finset (Fin k)) ∧
      (H' x ∨ (wants T x).card ≤ freeDeg A I (g x)) ∧
      ∀ i ∈ ({r,s,t₀,d} : Finset (Fin k)), i ≠ x → H' i := by
    dsimp only at cap
    rcases cap with g1|g2|g3|g4
    · refine ⟨r,by simp,?_,?_⟩
      · unfold H';rw [gr];exact g1.1
      intro i hi n;unfold H';simp only [mem_insert,mem_singleton] at hi;grind
    · refine ⟨s,by simp,?_,?_⟩
      · unfold H';rw [gs];exact g2.2.1
      intro i hi n;unfold H';simp only [mem_insert,mem_singleton] at hi;grind
    · refine ⟨t₀,by simp,?_,?_⟩
      · unfold H';rw [gt];exact g3.2.2.1
      intro i hi n;unfold H';simp only [mem_insert,mem_singleton] at hi;grind
    refine ⟨d,by simp,?_,?_⟩
    · unfold H';rw [gd];exact g4.2.2.2
    intro i hi n;unfold H';simp only [mem_insert,mem_singleton] at hi;grind
  rw [← shape.core] at ex
  obtain ⟨x,xst,flex,rest⟩ := ex
  let D := if H' x then ∅ else wants T x
  refine ⟨G,ok.1,ok.2,oneWeakHall _ (fun i => leaf (idx.symm i))
    (ileaf.comp idx.symm.injective) ?_ D ?_ ?_⟩
  · intro i
    simpa only [Equiv.apply_symm_apply] using top _ _ (edge (idx.symm i))
  · intro l nl
    have jr : l.val ≠ r := fun h => mem_compl.mp l.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root l.val).cases_tail.resolve_left jr
    by_cases ci : i ∈ C
    · exact (top ⟨i,ci⟩ l e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    have se : H' i := by
      by_cases ix : i=x
      · subst i;by_contra nn;exact nl (by simp [D,nn,wants,e])
      exact rest i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,e⟩,ci⟩) ix
    unfold H' at se
    have p := room i l e
    have gi : G i = g i := by simp [G,ci]
    rw [gi] at p
    change Fintype.card (Leaves T) ≤ _
    rw [lc]
    omega
  intro l hl
  unfold D at hl ⊢
  split at hl
  · simp at hl
  next noSeat =>
    rw [if_neg noSeat]
    have e := room x l (mem_filter.mp hl).2
    have nx : x ∉ C := (mem_sdiff.mp xst).2
    simp only [G,dif_neg nx] at e
    exact (flex.resolve_left noSeat).trans e

variable {mid : Bool}
set_option maxHeartbeats 2000000 in
theorem spurRootSize (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {d : Fin k} (shape : Spur T r s t₀ d C mid) :
    (wants T s).card + (wants T r).card + 2*C.card + 4 ≤ k := by
  obtain ⟨no,uniq⟩ := parents tree root
  have rs := shape.rs
  have st := shape.st
  have td := shape.td
  have oriT := tree.1
  have sep : r ≠ s ∧ r ≠ t₀ ∧ r ≠ d ∧ s ≠ t₀ ∧ s ≠ d ∧ t₀ ≠ d := by
    have := no r
    have := no s
    have := no t₀
    have := oriT _ _ st
    have := oriT _ _ td
    grind
  have H : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C).card = 4 := by
    rw [shape.core,card_insert_of_notMem (by simp;tauto),card_insert_of_notMem (by simp;tauto),
      card_pair sep.2.2.2.2.2]
  have eq := card_sdiff_add_card_eq_card shape.sub
  have le := card_le_univ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
  rw [Fintype.card_fin] at le
  have sz := shape.size
  have off (i) (h : i ∈ C) : i ≠ r ∧ i ≠ s ∧ i ≠ t₀ ∧ i ≠ d := by
    have e : i ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T \ C := fun t => (mem_sdiff.mp t).2 h
    rw [shape.core] at e
    simpa using e

  have sub := shape.sub
  obtain ⟨j,aj,dj⟩ := shape.extra
  have cover (i : ↥C) : T.Adj (if mid then s else r) i.val ∨ T.Adj d i.val := by
    by_cases e : i=j
    · exact .inl (e.symm ▸ aj)
    exact .inr (dj i e)
  have terminal (i) (hi : i ∈ C) (l) (e : T.Adj i l) (hl : l ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : False := by
    have := off _ hi
    by_cases cl : l ∈ C
    · have g := cover ⟨l,cl⟩
      split at g <;> grind
    have mem := mem_sdiff.mpr ⟨hl,cl⟩
    rw [shape.core] at mem
    simp only [mem_insert,mem_singleton] at mem
    grind
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (sub i.property)
    exact ⟨⟨j,mem_compl.mpr (terminal _ i.property j e)⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext ((parents tree root).2 _ _ _ h (edge j))

  have diff : Disjoint (wants T s) (wants T r) := disjoint_left.mpr fun i a b =>
    sep.1.symm (uniq _ _ _ (mem_filter.mp a).2 (mem_filter.mp b).2)
  have rest : wants T s ∪ wants T r ⊆ (univ.image leaf)ᶜ := by
    intro l hl
    apply mem_compl.mpr
    intro n
    obtain ⟨i,_,rfl⟩ := mem_image.mp n
    have p := off _ i.property
    rcases mem_union.mp hl with a|a
    · exact p.2.1 (uniq _ _ _ (edge i) (mem_filter.mp a).2)
    exact p.1 (uniq _ _ _ (edge i) (mem_filter.mp a).2)
  have h := card_le_card rest
  rw [card_union_of_disjoint diff,card_compl,card_image_of_injective _ ileaf,
    card_univ,Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin] at h
  have g := Fintype.card_le_of_injective leaf ileaf
  rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin] at g
  omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {z q : V} {I : Finset V} {N U : ℕ}

theorem triplePin (ab : A a b) (bc : A b c) (cd : A c d) (ne : a ≠ d) (aq : A a q)
    (sub : ({a,b,c,d} : Finset V) ⊆ I)
    (sep : x ≠ y ∧ x ≠ z ∧ y ≠ z) (one : q=x ∨ q=y ∨ q=z)
    (ok : ∀ u ∈ ({x,y,z} : Finset V), u ∈ I ∧ u ∉ ({a,b,c,d} : Finset V) ∧ (u ≠ q → A d u))
    (dx : k ≤ freeDeg A I x + 7) (dy : k ≤ freeDeg A I y + 8) (dz : k ≤ freeDeg A I z + 9)
    (cap :
      let H u := k ≤ freeDeg A I u + 10
      (((H a ∨ N ≤ freeDeg A I a) ∧ H b ∧ H c ∧ H d) ∨
        (H a ∧ (H b ∨ S ≤ freeDeg A I b) ∧ H c ∧ H d) ∨
        (H a ∧ H b ∧ (H c ∨ R ≤ freeDeg A I c) ∧ H d) ∨
        (H a ∧ H b ∧ H c ∧ (H d ∨ U ≤ freeDeg A I d)))) :
    FixedPlan A k 3 N S R U := by
  let p (t : Fin 3) := if t=0 then x else if t=1 then y else z
  refine ⟨a,b,c,d,q,I,p,ab,bc,cd,ne,aq,sub,?_,?_,?_,?_⟩
  · intro i j e
    unfold p at e
    split_ifs at e <;> first | omega | grind only
  · rcases one with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  · intro t
    have h := ok (p t) (by unfold p;split_ifs <;> simp)
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    unfold p;split_ifs <;> omega
  exact cap

theorem leaveSeven (ori : ∀ x y, A x y → ¬ A y x) (n : I.card ≤ 7)
    (hx : x ∈ I) (dx : k ≤ deg A x + 3) : k ≤ freeDeg A I x + 9 := by
  have e := outside ori I hx 1 (.inl rfl)
  unfold freeDeg;omega

theorem leaveTwo (ori : ∀ x y, A x y → ¬ A y x) (n : I.card ≤ 7)
    (hx : x ∈ I) (ha : a ∈ I) (hb : b ∈ I) (ne : a ≠ b)
    (ax : A a x) (bx : A b x) (dx : k ≤ deg A x + 3) : k ≤ freeDeg A I x + 7 := by
  have irr : ¬ A x x := fun e => ori _ _ e e
  have := ori _ _ ax
  have := ori _ _ bx
  have h := consume (A:=A) (W:=I) (x:=x) (D:=((I.erase x).erase a).erase b) (by
    intro w hw xw;simp only [mem_erase];grind)
  rw [card_erase_of_mem (by simp;grind),card_erase_of_mem (by simp;grind),
    card_erase_of_mem hx] at h
  omega

theorem priceOff {Y : Finset V} {p z : V} {l : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (sub : I ⊆ insert p (insert z Y))
    (h : k ≤ freeDeg A Y p + l) : k ≤ freeDeg A I p + l + 1 := by
  have e := spentBound (Z:=Y) (W:=I) (D:={z}) (v:=p) (A:=A) (by
    intro w hw nw pw
    rcases mem_insert.mp (sub hw) with rfl|h'
    · exact (ori _ _ pw pw).elim
    exact mem_singleton.mpr ((mem_insert.mp h').resolve_right nw))
  rw [card_singleton] at e;omega

theorem priceOffTwo {Y : Finset V} {p u w : V} {l : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (sub : I ⊆ insert p (insert u (insert w Y)))
    (h : k ≤ freeDeg A Y p + l) : k ≤ freeDeg A I p + l + 2 := by
  have e := spentBound (Z:=Y) (W:=I) (D:={u,w}) (v:=p) (A:=A) (by
    intro t ht nt pt
    have := sub ht
    have irr : ¬ A p p := fun e => ori _ _ e e
    simp only [mem_insert,mem_singleton] at this ⊢;grind)
  have := card_insert_le u ({w} : Finset V)
  rw [card_singleton] at this;omega

omit [Fintype V] in
theorem sevenSize (a b c d x y z : V) : ({a,b,c,d,x,y,z} : Finset V).card ≤ 7 := by
  have := card_insert_le a ({b,c,d,x,y,z} : Finset V)
  have := card_insert_le b ({c,d,x,y,z} : Finset V)
  have := card_insert_le c ({d,x,y,z} : Finset V)
  have := fourSize d x y z
  omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {N U : ℕ}
set_option maxHeartbeats 3000000 in
theorem fullyHit (ori : ∀ x y, A x y → ¬ A y x)
    (ab : A a b) (bc : A b c) (cd : A c d) (ad : a ≠ d)
    (av : A a v) (vb : A v b) (vc : A v c) (vd : A v d)
    (ha : k ≤ deg A a + 3) (hb : k ≤ deg A b + 3) (hc : k ≤ deg A c + 3)
    (hd : k ≤ deg A d + 3) (hv : k ≤ deg A v + 6)
    (room : N+S+10 ≤ k)
    (stock : ∃ p : Fin 3 → V, Function.Injective p ∧
      ∀ j, p j ∉ ({a,b,c,d,v} : Finset V) ∧ A d (p j) ∧
        k ≤ freeDeg A {a,b,c,d,v} (p j) + 5 + j.val) :
    FixedPlan A k 3 N S R U := by
  obtain ⟨p,inj,st⟩ := stock
  let Y : Finset V := {a,b,c,d,v}
  let x := p 0
  let y := p 1
  let z := p 2
  have xy : x ≠ y := fun e => (by decide : (0:Fin 3) ≠ 1) (inj e)
  have yz : y ≠ z := fun e => (by decide : (1:Fin 3) ≠ 2) (inj e)
  have xz : x ≠ z := fun e => (by decide : (0:Fin 3) ≠ 2) (inj e)
  have hx : x ∉ Y ∧ A d x ∧ k ≤ freeDeg A Y x + 5 := st 0
  have hy : y ∉ Y ∧ A d y ∧ k ≤ freeDeg A Y y + 6 := st 1
  have hz : z ∉ Y ∧ A d z ∧ k ≤ freeDeg A Y z + 7 := st 2
  have irr (i) : ¬ A i i := fun h => ori _ _ h h
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have va := ori _ _ av
  by_contra fail
  have need (w : V) (hw : w ∉ Y) (dw : A d w) (pw : k ≤ freeDeg A Y w + 7) (nw : x ≠ w) :
      A v x ∧ A v w ∧ k < S+11 := by
    let I : Finset V := {a,b,c,d,v,x,w}
    have n : I.card ≤ 7 := sevenSize ..
    have low : k ≤ freeDeg A I v + 11 := by
      have := outside ori I (show v ∈ I by simp [I]) 2
        (.inr ⟨rfl,a,by simp [I],av⟩)
      unfold freeDeg;omega
    have sub : ({a,v,c,d} : Finset V) ⊆ I := by intro t ht;simp [I] at ht ⊢;grind only
    have no : ¬ (k ≤ freeDeg A I v + 10 ∨ S ≤ freeDeg A I v) := by
      intro seat
      apply fail
      refine triplePin (x:=b) (y:=x) (z:=w) av vc cd ad ab sub ?_ (.inl rfl) ?_
        (leaveTwo ori n (by simp [I]) (by simp [I]) (by simp [I]) (by grind) ab vb hb) ?_ ?_
        (.inr (.inl ⟨?_,seat,?_,?_⟩))
      · have xh := hx.1
        simp only [Y,mem_insert,mem_singleton] at xh hw;grind
      · intro t ht
        have xh := hx.1
        have xd := hx.2.1
        simp only [I,Y,mem_insert,mem_singleton] at xh hw ht ⊢;grind
      · have h := priceOff (I:=I) (z:=w) ori (by intro t ht;simp [I,Y] at ht ⊢;grind only) hx.2.2
        omega
      · have h := priceOff (I:=I) (z:=x) ori (by intro t ht;simp [I,Y] at ht ⊢;grind only) pw
        omega
      · have := leaveSeven ori n (by simp [I]) ha;omega
      · have := leaveSeven ori n (by simp [I]) hc;omega
      have := leaveSeven ori n (by simp [I]) hd;omega
    have full (r t : V) (cov : ∀ i ∈ I, A v i → i ∈ ({b,c,r,t} : Finset V)) : False := by
      have := consume cov
      have := fourSize b c r t
      omega
    have vx : A v x := by
      by_contra nv
      apply full d w
      intro i hi vi;simp only [I,mem_insert,mem_singleton] at hi ⊢;grind
    have vw : A v w := by
      by_contra nv
      apply full d x
      intro i hi vi;simp only [I,mem_insert,mem_singleton] at hi ⊢;grind
    exact ⟨vx,vw,by omega⟩
  obtain ⟨vx,vy,ks⟩ := need y hy.1 hy.2.1 (by have := hy.2.2;omega) xy
  obtain ⟨_,vz,_⟩ := need z hz.1 hz.2.1 hz.2.2 xz
  let I : Finset V := {v,b,c,d,x,y,z}
  have n : I.card ≤ 7 := sevenSize ..
  have root : N ≤ freeDeg A I v := by omega
  apply fail
  refine triplePin (x:=x) (y:=y) (z:=z) vb bc cd (by grind) vx
    (by intro t ht;simp [I] at ht ⊢;grind only) ⟨xy,xz,yz⟩ (.inl rfl) ?_ ?_ ?_ ?_
    (.inl ⟨.inr root,?_,?_,?_⟩)
  · intro t ht
    simp only [I,Y,mem_insert,mem_singleton] at hx hy hz ht ⊢;grind
  · exact priceOffTwo (u:=y) (w:=z) ori (by intro t ht;simp [I,Y] at ht ⊢;grind only) hx.2.2
  · exact priceOffTwo (u:=x) (w:=z) ori (by intro t ht;simp [I,Y] at ht ⊢;grind only) hy.2.2
  · exact priceOffTwo (u:=x) (w:=y) ori (by intro t ht;simp [I,Y] at ht ⊢;grind only) hz.2.2
  · have := leaveSeven ori n (by simp [I]) hb;omega
  · have := leaveSeven ori n (by simp [I]) hc;omega
  have := leaveSeven ori n (by simp [I]) hd;omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {N U : ℕ}

set_option maxHeartbeats 2000000 in
theorem spareOrTurn (ori : ∀ x y, A x y → ¬ A y x)
    (ab : A a b) (bc : A b c) (cd : A c d) (ad : a ≠ d) (ac : A a c)
    (av : A a v) (vb : A v b) (vc : A v c) (dv : A d v)
    (ha : k ≤ deg A a + 3) (hb : k ≤ deg A b + 3) (hc : k ≤ deg A c + 3)
    (hd : k ≤ deg A d + 3) (hv : k ≤ deg A v + 6)
    (bad : ¬ k ≤ freeDeg A {a,b,c,d} v + 7)
    (dc : fourCredit A {a,b,c,d} k 3 d 0) : FixedPlan A k 3 N S R U := by
  obtain ⟨x,hx,dx,px⟩ := cheapOne dc (by decide)
  have count := dc 2 (by decide)
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ ((exits A {a,b,c,d} d).filter
      (fun z => k-(5+freeDeg A {a,b,c,d} z)<2)) ⊆ {x} from by
        intro h;have := card_le_card h;rw [card_singleton] at this;omega)
  obtain ⟨ey,py⟩ := mem_filter.mp hy
  obtain ⟨_,yo,dy⟩ := mem_filter.mp ey
  have pp : k ≤ freeDeg A {a,b,c,d} y + 6 := by omega
  have xv : x ≠ v := by rintro rfl;omega
  have yv : y ≠ v := by rintro rfl;omega
  have xy : x ≠ y := fun e => ny (mem_singleton.mpr e.symm)
  have irr (i) : ¬ A i i := fun h => ori _ _ h h
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have va := ori _ _ av
  have vd := ori _ _ dv
  let I : Finset V := {a,b,c,d,v,x,y}
  have n : I.card ≤ 7 := sevenSize ..
  have fx := priceOffTwo (I:=I) (u:=v) (w:=y) ori
    (by intro t ht;simp [I] at ht ⊢;grind only) px
  have fy := priceOffTwo (I:=I) (u:=v) (w:=x) ori
    (by intro t ht;simp [I] at ht ⊢;grind only) pp
  have sa := leaveSeven ori n (by simp [I]) ha
  have sb := leaveSeven ori n (by simp [I]) hb
  have sc := leaveSeven ori n (by simp [I]) hc
  have sd := leaveSeven ori n (by simp [I]) hd
  simp only [mem_insert,mem_singleton] at hx yo
  by_cases hit : A v x ∧ A v y
  · have sv := consume (W:=I) (A:=A) (x:=v) (D:={b,c,x,y}) (by
      intro w hw vw;simp only [I,mem_insert,mem_singleton] at hw ⊢;grind)
    have := fourSize b c x y
    refine triplePin (x:=x) (y:=y) (z:=b) ac cd dv (by grind) ab
      (by intro t ht;simp [I] at ht ⊢;grind only) (by grind) (.inr (.inr rfl)) ?_
      fx fy sb (.inl ⟨.inl (by omega),by omega,by omega,by omega⟩)
    intro t ht
    simp only [I,mem_insert,mem_singleton] at ht ⊢;grind
  have sv : k ≤ freeDeg A I v + 9 := by
    have save (w : V) (e : ∀ i ∈ I, A v i → i ∈ ({b,c,w} : Finset V)) :
        k ≤ freeDeg A I v + 9 := by
      have := consume e
      have := card_insert_le b ({c,w} : Finset V)
      have := card_insert_le c ({w} : Finset V)
      rw [card_singleton] at this;omega
    by_cases h : A v x
    · apply save x
      intro i hi vi;simp only [I,mem_insert,mem_singleton] at hi ⊢;grind
    apply save y
    intro i hi vi;simp only [I,mem_insert,mem_singleton] at hi ⊢;grind
  refine triplePin (x:=x) (y:=y) (z:=v) ab bc cd ad av
    (by intro t ht;simp [I] at ht ⊢;grind only) ⟨xy,xv,yv⟩ (.inr (.inr rfl)) ?_ fx fy sv
    (.inl ⟨.inl (by omega),by omega,by omega,by omega⟩)
  intro t ht
  simp only [I,mem_insert,mem_singleton] at ht ⊢;grind

theorem savedSeat {q : V} (ori : ∀ x y, A x y → ¬ A y x) (h : Z.card ≤ 4) (hv : v ∈ Z)
    (da : k ≤ deg A v + 6) (a₁ : a ∈ Z ∨ a=q) (b₁ : b ∈ Z ∨ b=q)
    (av : a ≠ v) (bv : b ≠ v) (ab : a ≠ b) (va : ¬ A v a) (vb : ¬ A v b) :
    Seat A Z q v k 3 := by
  intro T ht qt
  let W := Z ∪ T
  have u : v ∈ W := mem_union_left _ hv
  have i : a ∈ W := by rw [show W=Z∪T from rfl,mem_union];grind
  have j : b ∈ W := by rw [show W=Z∪T from rfl,mem_union];grind
  have irr : ¬ A v v := fun e => ori _ _ e e
  have t := consume (W:=W) (x:=v) (A:=A) (D:=((W.erase v).erase a).erase b) (by
    intro w hw vw;simp only [mem_erase];grind)
  rw [card_erase_of_mem (by simp;grind),card_erase_of_mem (by simp;grind),card_erase_of_mem u] at t
  have : W.card ≤ Z.card+T.card := card_union_le _ _
  change k ≤ freeDeg A W v + 3 + 4 + 3
  omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {N U : ℕ}
theorem spin {q : V} (ori : ∀ x y, A x y → ¬ A y x)
    (ab : A a b) (bc : A b c) (cd : A c d) (ne : a ≠ d)
    (ha : k ≤ deg A a + 3) (hd : k ≤ deg A d + 3)
    (out : q ∉ ({a,b,c,d} : Finset V)) (aq : A a q) (hq : k ≤ deg A q + 3)
    (st : Stock A Z d k 3 M) (big : 3 ≤ M) (past : a ∈ Z)
    (db : ¬ A d b) (ba : Seat A {a,b,c,d} q b k 3)
    (ca : Seat A {a,b,c,d} q c k 3) : Launch A k 3 S R false := by
  have dc : fourCredit A {a,b,c,d} k 3 d 0 := by
    apply finalStock ori st big (a₁:=a) (b:=b) (c:=c)
      (by ext;simp;grind only) past
    have := ori _ _ cd
    have n : ¬ A d d := fun e => ori _ _ e e
    simp only [mem_insert,mem_singleton];grind
  exact ⟨a,b,c,d,q,ab,bc,cd,ne,aq,issue ori dc out
    (shortPrice ori (fourSize ..) (by simp) aq hq (by decide)),
    placeBound ori (fourSize ..) (by simp) (.inl (by omega)),
    placeBound ori (fourSize ..) (by simp) (.inl (by omega)),.inl ⟨.inl ba,ca⟩⟩

set_option maxHeartbeats 2000000 in
theorem richRoot (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 M)
    (big : 4 ≤ M)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a b) (bc : A b c) (cd : A c d) (ad : A a d) (ac : A a c)
    (ca : a ∈ beforeSet B f c) (da : a ∈ beforeSet B f d)
    (db : A d b → f b < f d) (dc : fourCredit A {a,b,c,d} k 3 d 0)
    (room : N+S+10 ≤ k) : Launch A k 3 S R false ∨ FixedPlan A k 3 N S R U := by
  have aa := totalDegree (ord.2 _ ha)
  have bb := totalDegree (ord.2 _ hb)
  have cc := totalDegree (ord.2 _ hc)
  have dd := totalDegree (ord.2 _ hd)
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have neq : a ≠ d := by grind
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have ne : c ≠ d := by grind
  have nb : b ≠ c := by grind
  obtain ⟨v,out,av,dv,pr⟩ := stockOut (Z:={a,b,c,d}) (ord.2 _ ha)
    (by omega : 3 < M) (D:={b,c,d}) (by
      rw [card_insert_of_notMem (by simp [nb,bd]),card_pair ne])
    (by simp only [mem_insert,mem_singleton];grind)
  by_cases ok : k ≤ freeDeg A {a,b,c,d} v + 7
  · exact .inl (quickLaunch ori (by decide) ab bc cd neq aa (by omega) (by omega) (by omega)
      rfl dc out av ok)
  have va := ori _ _ av
  have two (t : V) (cov : ∀ i ∈ ({a,b,c,d} : Finset V), A v i → i ∈ ({t} : Finset V)) : False := by
    have := consume cov
    rw [card_singleton] at this;omega
  simp only [mem_insert,mem_singleton] at out
  by_cases cv : A v c
  · by_cases dv' : A d v
    · have vb : A v b := by
        by_contra h
        apply two c
        have := ori _ _ dv'
        simp only [mem_insert,mem_singleton];grind
      exact .inr (spareOrTurn ori ab bc cd neq ac av vb cv dv' aa bb cc dd dv ok dc)
    by_cases full : A v b ∧ A v d
    · have yes := fiveOrTurn (S:=S) (R:=R) ori (by decide : 2 ≤ 3) (by omega)
        ord ha hb hc hd bc cd (mem_filter.mp da).2 db dv'
      exact yes.imp_right (fullyHit ori ab bc cd neq av full.1 cv full.2 aa bb cc dd dv room)
    left
    refine spin ori av cv cd neq aa dd (by simp;grind) ab bb (ord.2 d hd) (by omega) da dv' ?_
      (placeBound ori (fourSize ..) (by simp) (.inl (by omega)))
    by_cases h : A v b
    · exact savedSeat (a:=a) (b:=d) ori (fourSize ..) (by simp) dv (.inl (by simp))
        (.inl (by simp)) (by grind) (by grind) neq va (by tauto)
    exact savedSeat (a:=a) (b:=b) ori (fourSize ..) (by simp) dv (.inl (by simp))
      (.inr rfl) (by grind) (by grind) (by grind) va h
  have vb : A v b := by
    by_contra h
    apply two d
    simp only [mem_insert,mem_singleton];grind
  have vd : A v d := by
    by_contra h
    apply two b
    simp only [mem_insert,mem_singleton];grind
  left
  by_cases e : A c v
  · exact spin ori ac e vd neq aa dd (by simp;grind) ab bb (ord.2 d hd) (by omega) da
      (ori _ _ cd) (placeBound ori (fourSize ..) (by simp) (.inl (by omega)))
      (savedSeat (a:=a) (b:=c) ori (fourSize ..) (by simp) dv (.inl (by simp))
        (.inl (by simp)) (by grind) (by grind) (by grind) va cv)
  exact spin ori av vb bc (by grind) aa cc (by simp;grind) ad dd (ord.2 c hc) (by omega) ca e
    (savedSeat (a:=a) (b:=c) ori (fourSize ..) (by simp) dv (.inl (by simp))
      (.inl (by simp)) (by grind) (by grind) (by grind) va cv)
    (placeBound ori (fourSize ..) (by simp) (.inl (by omega)))

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {x y z : V} {T : Digraph (Fin k)} {r s t₀ : Fin k} {C : Finset (Fin k)}
variable {N U : ℕ}

set_option maxHeartbeats 1500000 in
theorem rootThree (ori : ∀ x y, A x y → ¬ A y x) (ord : Ordered A B f k 3 M)
    (big : 4 ≤ M) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : A a b) (bc : A b c) (cd : A c d) (ad : a ≠ d)
    (db : A d b → f b < f d) (dc : fourCredit A {a,b,c,d} k 3 d 0)
    (room : N+S+10 ≤ k) : Launch A k 3 S R false ∨ FixedPlan A k 3 N S R U := by
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have ac : a ≠ c := by rintro rfl;exact ori _ _ ab bc
  have bd : b ≠ d := by rintro rfl;exact ori _ _ bc cd
  have ne : c ≠ d := by grind
  have nb : b ≠ c := by grind
  let P := beforeSet B f a
  let D := ({b,c,d} : Finset V).filter fun w => w ∉ P ∧ A a w
  by_cases full : ({b,c,d} : Finset V) ⊆ D
  · obtain ⟨cp,ax⟩ := (mem_filter.mp (full (by simp : c ∈ ({b,c,d} : Finset V)))).2
    obtain ⟨dp,ay⟩ := (mem_filter.mp (full (by simp : d ∈ ({b,c,d} : Finset V)))).2
    exact richRoot ori ord big ha hb hc hd ab bc cd ay ax (earlier ord ha hc ac cp)
      (earlier ord ha hd ad dp) db dc room
  left
  have small : D.card ≤ 2 := by
    have l := card_lt_card (show D ⊂ ({b,c,d} : Finset V) from ⟨filter_subset _ _,full⟩)
    rw [card_insert_of_notMem (by simp [nb,bd]),card_pair ne] at l
    omega
  have aa := totalDegree (ord.2 _ ha)
  have bb := totalDegree (ord.2 _ hb)
  have cc := totalDegree (ord.2 _ hc)
  have dd := totalDegree (ord.2 _ hd)
  obtain ⟨v,out,av,dv,free⟩ := stockOut (Z:={a,b,c,d}) (ord.2 _ ha)
    (by omega : 2 < M) small (by
      intro t ht n e
      exact mem_filter.mpr ⟨(mem_insert.mp ht).resolve_left (by rintro rfl;grind),n,e⟩)
  rcases charge (b:=b) (c:=c) (d:=d) ori rfl av free with pay|⟨_,_,off,_,vc,vd⟩
  · exact quickLaunch ori (by decide) ab bc cd ad aa (by omega) (by omega) (by omega)
      rfl dc out av (by omega)
  have past := earlier ord ha hd ad off
  simp only [mem_insert,mem_singleton] at out
  exact spin ori av vc cd ad aa dd (by simp;grind) ab bb (ord.2 d hd) (by omega) past
    (ori _ _ vd) (placeBound ori (fourSize ..) (by simp) (.inr ⟨a,by simp,av,dv⟩))
    (placeBound ori (fourSize ..) (by simp) (.inl (by omega)))

theorem expandRootTwo (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {l : Fin k} (shape : Spur T r s t₀ l C false) (hm : C.card = 3) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have sz := spurRootSize tree root shape
  obtain ⟨B,f,ord,bad⟩ := orderedPool ori chi (t:=3) (m:=4) (by decide) (by decide) (by omega)
  obtain ⟨a,ha,b,hb,c,hc,w,hw,ab,bc,cw,n,wa,wb,_⟩ := orderedPathG ori ord.1 bad
  by_cases ok : fourCredit A {a,b,c,w} k 3 w 0
  · rcases rootThree (S:=(wants T s).card) (R:=(wants T t₀).card)
      (N:=(wants T r).card) (U:=(wants T l).card)
      ori ord le_rfl ha hb hc hw ab bc cw n wb ok (by omega) with h|h
    · apply spurPay ori hk tree root shape
      rw [hm];exact h
    apply payFixed ori hk tree root shape
    rw [hm];exact h
  apply spurPay ori hk tree root shape
  rw [hm]
  exact pivotLast ori (by decide) (by decide) ord ha hb hc hw ab bc cw n wa wb ok

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {j h g t : ℕ} {C : Finset V}

def RichAt (A : V → V → Prop) (B : Finset V) (f : V → ℕ) (m : ℕ) (x : V) :=
  ∃ y ∈ B, f x ≤ f y ∧ m+1 ≤ (B.filter (A y)).card

noncomputable def front (A : V → V → Prop) (B : Finset V) (f : V → ℕ) (m : ℕ) :=
  B.filter (RichAt A B f m)

omit [Fintype V] in
theorem highFork (ori : ∀ x y, A x y → ¬ A y x)
    (jp : 0 < j) (hp : 0 < h) (gp : 0 < g)
    (ha : a ∈ front A B f (j+h+g)) (hb : b ∈ front A B f (j+h+g))
    (hc : c ∈ front A B f (j+h+g)) (hd : d ∈ front A B f (j+h+g))
    (ab : A a b) (bc : A b c) (bd : A b d) (cd : c ≠ d)
    (first : t = 5 →
      tallDebit A {a,b,c,d} (beforeSet B f a) a 5 ≤ 1 ∨
      tallDebit A {a,b,c,d} (beforeSet B f c) c 5 ≤ 1 ∨
      tallDebit A {a,b,c,d} (beforeSet B f d) d 5 ≤ 1) :
    OrderFork A B f t j h g := by
  have irr (i) : ¬ A i i := fun e => ori _ _ e e
  have ba := ori _ _ ab
  have cb := ori _ _ bc
  have db := ori _ _ bd
  let Z : Finset V := {a,b,c,d}
  let D (x) := (Z.filter (A x)).card
  have da : D a ≤ 3 := by
    have ss : Z.filter (A a) ⊆ {b,c,d} := by
      intro i hi;simp only [Z,mem_filter,mem_insert,mem_singleton] at hi ⊢;grind
    have := card_le_card ss
    have := card_insert_le b ({c,d} : Finset V)
    rw [card_pair cd] at this
    unfold D;omega
  have pair (x y : V) (eq : Z={a,b,x,y}) (n : ¬ A x b) : D x ≤ 2 ∧ (¬ A x y → D x ≤ 1) := by
    have ss : Z.filter (A x) ⊆ {a,y} := by
      intro i hi;simp only [eq,mem_filter,mem_insert,mem_singleton] at hi ⊢;grind
    constructor
    · have := card_insert_le a ({y} : Finset V)
      rw [card_singleton] at this
      exact (card_le_card ss).trans this
    intro no
    refine (card_le_card (show Z.filter (A x) ⊆ {a} from ?_)).trans (card_singleton _).le
    intro i hi;simp only [eq,mem_filter,mem_insert,mem_singleton] at hi ⊢;grind
  obtain ⟨dc,e⟩ := pair c d rfl cb
  obtain ⟨dd,e'⟩ := pair d c (by ext;simp [Z];grind only) db
  have one : D c ≤ 1 ∨ D d ≤ 1 := by
    by_cases w : A c d
    · exact .inr (e' (ori _ _ w))
    exact .inl (e w)
  let u (i : Fin 3) := if i=0 then a else if i=1 then c else d
  let score (i : Fin 3) := j+h+g+1-D (u i)
  refine ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,c,(mem_filter.mp hc).1,d,
    (mem_filter.mp hd).1,ab,bc,bd,by grind,?_,score,?_,?_⟩
  · intro eq
    rcases first eq with ok|ok|ok
    · exact ⟨0,eq ▸ ok⟩
    · exact ⟨1,eq ▸ ok⟩
    exact ⟨2,eq ▸ ok⟩
  · intro i r s ij rh sg pos
    change (0 < i ∧ i+r+s ≤ j+h+g+1-D a) ∨
      (0 < r ∧ i+r+s ≤ j+h+g+1-D c) ∨ (0 < s ∧ i+r+s ≤ j+h+g+1-D d)
    omega
  intro i
  have live : u i ∈ front A B f (j+h+g) := by unfold u;split_ifs <;> assumption
  obtain ⟨y,hy,lt,cap⟩ := (mem_filter.mp live).2
  exact ⟨y,hy,lt,le_max_of_le_right (Nat.sub_le_sub_right cap _)⟩

omit [Fintype V] in
theorem topDebit (ori : ∀ x y, A x y → ¬ A y x) (n : ¬ A x b)
    (past : ∀ y ∈ Z, y ≠ x → y ≠ b → y ∈ C) :
    tallDebit A Z C x 5 ≤ 1 := by
  have only : (Z \ C).erase x ⊆ {b} := by
    intro y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    exact mem_singleton.mpr (Classical.byContradiction fun d => (mem_sdiff.mp h).2 (past y (mem_sdiff.mp h).1 ne d))
  have none : (Z \ C).filter (A x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨mem,xy⟩ := mem_filter.mp hy
    have := mem_singleton.mp (only (mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xy xy,mem⟩))
    exact n (this ▸ xy)
  have := card_le_card only
  rw [card_singleton] at this
  unfold tallDebit;rw [none,card_empty];omega

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {j h g t : ℕ} {C : Finset V}
omit [Fintype V] in
theorem frontOrder (ori : ∀ x y, A x y → ¬ A y x) (inj : Set.InjOn f (B : Set V))
    (jp : 0 < j) (hp : 0 < h) (gp : 0 < g) (fail : ¬ OrderFork A B f t j h g)
    (ha : a ∈ front A B f (j+h+g)) (hb : b ∈ front A B f (j+h+g))
    (hc : c ∈ front A B f (j+h+g)) (hd : d ∈ front A B f (j+h+g))
    (ab : A a b) (bc : A b c) (bd : A b d) (cd : c ≠ d) :
    t=5 ∧ f c < f a ∧ f d < f a ∧ f a < f b := by
  by_contra miss
  apply fail
  apply highFork ori jp hp gp ha hb hc hd ab bc bd cd
  intro eq
  let Z : Finset V := {a,b,c,d}
  have irr (x) : ¬ A x x := fun e => ori _ _ e e
  have := ori _ _ ab
  have live (x) (hx : x ∈ Z) : x ∈ B := by
    have sub : x ∈ front A B f (j+h+g) := by simp only [Z,mem_insert,mem_singleton] at hx;grind
    exact (mem_filter.mp sub).1
  have dist (x y : V) (hx : x ∈ Z) (hy : y ∈ Z) (n : x ≠ y) : f x ≠ f y :=
    fun e => n (inj (live x hx) (live y hy) e)
  have ca := dist c a (by simp [Z]) (by simp [Z]) (by grind)
  have da := dist d a (by simp [Z]) (by simp [Z]) (by grind)
  have dc := dist d c (by simp [Z]) (by simp [Z]) cd.symm
  have ba := dist b a (by simp [Z]) (by simp [Z]) (by grind)
  by_cases h : f a < f c ∧ f d < f c
  · right;left
    apply topDebit ori (ori _ _ bc)
    intro i hi ia ib
    refine mem_filter.mpr ⟨live i hi,?_⟩
    simp only [mem_insert,mem_singleton] at hi;grind
  by_cases l : f a < f d ∧ f c < f d
  · right;right
    apply topDebit ori (ori _ _ bd)
    intro i hi ia ib
    refine mem_filter.mpr ⟨live i hi,?_⟩
    simp only [mem_insert,mem_singleton] at hi;grind
  left
  apply topDebit ori (irr a)
  intro i hi ia _
  refine mem_filter.mpr ⟨live i hi,?_⟩
  simp only [mem_insert,mem_singleton] at hi;grind

omit [Fintype V] in
theorem twoChildren {C : Finset V} (out : 2 ≤ (C.filter (A b)).card) (c : V) :
    ∃ d ∈ C, A b d ∧ c ≠ d := by
  obtain ⟨d,hd,n⟩ := not_subset.mp (show ¬ C.filter (A b) ⊆ {c} from fun e =>
    by have := card_le_card e;rw [card_singleton] at this;omega)
  exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2,fun eq => n (mem_singleton.mpr eq.symm)⟩

noncomputable def frontCore (A : V → V → Prop) (C : Finset V) :=
  C.filter fun x => 2 ≤ (C.filter (A x)).card

omit [Fintype V] in
theorem frontBipartite (ori : ∀ x y, A x y → ¬ A y x) (inj : Set.InjOn f (B : Set V))
    (jp : 0 < j) (hp : 0 < h) (gp : 0 < g) (fail : ¬ OrderFork A B f t j h g) :
    Paint A (frontCore A (front A B f (j+h+g))) 2 := by
  by_contra no
  obtain ⟨u,hu,v,hv,w,hw,uv,vw⟩ := directedPath le_rfl no
  obtain ⟨v',dv⟩ := mem_filter.mp hv
  obtain ⟨w',dw⟩ := mem_filter.mp hw
  obtain ⟨x,hx,vx,wx⟩ := twoChildren dv w
  obtain ⟨y,hy,wy,_⟩ := twoChildren dw w
  obtain ⟨z,hz,wz,yz⟩ := twoChildren dw y
  have a := frontOrder ori inj jp hp gp fail (mem_filter.mp hu).1 v' w' hx uv vw vx wx
  have b := frontOrder ori inj jp hp gp fail v' w' hy hz vw wy wz yz
  omega

omit [Fintype V] in
theorem frontFive (ori : ∀ x y, A x y → ¬ A y x) (inj : Set.InjOn f (B : Set V))
    (jp : 0 < j) (hp : 0 < h) (gp : 0 < g) (fail : ¬ OrderFork A B f t j h g) :
    Paint A (front A B f (j+h+g)) 5 := by
  let H := front A B f (j+h+g)
  let W := frontCore A H
  have low : Paint A (H \ W) 3 := by
    by_contra n
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,lt,_⟩ := goodFork ori (fun i hi r hr =>
      inj (mem_filter.mp (mem_sdiff.mp hi).1).1 (mem_filter.mp (mem_sdiff.mp hr).1).1) n
    obtain ⟨i,off⟩ := mem_sdiff.mp hx
    apply off
    refine mem_filter.mpr ⟨i,?_⟩
    have sub : ({y,z} : Finset V) ⊆ H.filter (A x) :=
      insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,xy⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,xz⟩))
    have le := card_le_card sub
    rwa [card_pair (by rintro rfl;omega)] at le
  apply splitPaint low
  have eq : H \ (H \ W) = W := by
    have sub : W ⊆ H := filter_subset _ _
    ext i;simp only [mem_sdiff];grind
  rw [eq]
  exact frontBipartite ori inj jp hp gp fail

end OutwardFan

namespace OutwardFan
open OutwardChain OutwardCuts
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k m M S R : ℕ}
  {a b c d v x y : V} {B Z : Finset V} {f : V → ℕ}
variable {j h g : ℕ}

theorem frontFour (ori : ∀ x y, A x y → ¬ A y x) (inj : Set.InjOn f (B : Set V))
    (jp : 0 < j) (hp : 0 < h) (gp : 0 < g) (fail : ¬ OrderFork A B f 4 j h g) :
    Paint A (front A B f (j+h+g)) 4 := by
  let H := front A B f (j+h+g)
  have no (x) (hx : x ∈ H) (y) (hy : y ∈ H) (xy : A x y) (dy : 2 ≤ (H.filter (A y)).card) :
      False := by
    obtain ⟨c,hc,yc,_⟩ := twoChildren dy y
    obtain ⟨d,hd,yd,cd⟩ := twoChildren dy c
    exact (by decide : 4 ≠ 5) (frontOrder ori inj jp hp gp fail hx hy hc hd xy yc yd cd).1
  by_contra bad
  rcases forkDensity ori bad with ⟨x,hx,y,hy,xy,_,dy⟩|⟨C,sub,⟨x,hx⟩,many⟩
  · exact no x hx y hy xy dy
  obtain ⟨y,hy,xy,_⟩ := twoChildren (many x hx) x
  exact no x (sub hx) y (sub hy) xy ((many y hy).trans
    (card_le_card (filter_subset_filter _ sub)))

def ShortTail (t j h g : ℕ) :=
  ∀ {W : Type} [Fintype W] (E : W → W → Prop) (B : Finset W) (f : W → ℕ),
    (∀ x y, E x y → ¬ E y x) → Set.InjOn f (B : Set W) →
    ¬ Paint E B (2*t-4) → Paint E (front E B f (j+h+g)) t →
    Paint E (frontCore E (front E B f (j+h+g))) 2 →
    OrderFork E B f t j h g

theorem simplifyOrder {t : ℕ} (mode : t=4 ∨ t=5)
    (jp : 0 < j) (hp : 0 < h) (gp : 0 < g) :
    (∀ {W : Type} [Fintype W] (E : W → W → Prop) (B : Finset W) (f : W → ℕ),
      (∀ x y, E x y → ¬ E y x) → Set.InjOn f (B : Set W) →
      ¬ Paint E B (2*t-4) → OrderFork E B f t j h g) ↔ ShortTail t j h g := by
  constructor
  · exact fun a _ _ E B f o i n _ _ => a E B f o i n
  intro a W inst E B f o i n
  by_contra fail
  refine fail (a E B f o i n ?_ (frontBipartite o i jp hp gp fail))
  rcases mode with rfl|rfl
  · exact frontFour o i jp hp gp fail
  exact frontFive o i jp hp gp fail

theorem scoreInterval {a b d v j₁ j₂ : ℕ} (l : j₁ ≤ j) (r : j ≤ j₂)
    (_p : a ≤ b) (bit : Bool)
    (lo : (if bit then j₁ else 0)+a ≤ max (j₁+b-d) v)
    (hi : (if bit then j₂ else 0)+a ≤ max (j₂+b-d) v) :
    (if bit then j else 0)+a ≤ max (j+b-d) v := by
  cases bit <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem priceCriterion {a m d v : ℕ} (pos : 0 < a) (cap : a ≤ m) :
    a ≤ max (m-d) v ↔ d ≤ m-a ∨ a ≤ v := by omega
def DRResidual : Prop :=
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
      4 ≤ (centres T).card → (¬ ∃ s t d C mid, SplitTips T r s t d C mid) →
      ¬ ExtraCovered T r →
      (¬ ∃ s t d C, Spur T r s t d C false ∧ 3 ≤ C.card) →
        OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T


theorem dr_iff : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ DRResidual := by
  rw [extra_iff]
  constructor
  · intro h n hn W _ E ori chi tree good base reach no unp br div many four old ex _
    exact h n hn W E ori chi tree good base reach no unp br div many four old ex
  intro h n hn W _ E ori chi tree good base reach no unp br div many four old ex
  by_cases e : ∃ s t d C, Spur tree base s t d C false ∧ 3 ≤ C.card
  · obtain ⟨s,t,d,D,shape,sz⟩ := e
    rcases sz.eq_or_lt with eq|lt
    · exact expandRootTwo ori hn chi good reach shape eq.symm
    exact expandRootMany ori hn chi good reach shape lt
  exact h n hn W E ori chi tree good base reach no unp br div many four old ex e

end OutwardFan
