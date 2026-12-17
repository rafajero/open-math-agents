import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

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
   and DFFan (e6400f7). New results begin at readyEdge. P6 additions follow manyCentres_iff. -/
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
