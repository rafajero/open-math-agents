import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

/- VH02. Joint expansion for adjacent centres with 1 + d tips.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. 17 Dec 2026.
   Extends DFFan (B502–B506), commit e6400f7798acdd7114117eeb7f7dcbe0bd9b88eb.
   Uses the tree interface from #304874 and DEHall, and the reductions
   of @zxcipo753 and predecessors. Partial result for #290001 H2.
   Additional leaves can be attached to both centres and all tips.
   The new results are richEdge, adjacentFans and expandAdjacent. -/

namespace OutwardChain
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}
/- Rooted reachability gives at least one predecessor off the root.
   The tree edge count leaves no room for any others. -/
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
open OutwardChain
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}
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

/- A directed edge only needs to be paid for if the two palettes can meet. -/
set_option maxHeartbeats 1800000 in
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

/- Pick the children in order from nested lists by Hall. -/
set_option maxHeartbeats 1800000 in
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

/- Internal images consume at most c−1 exits, and at most c−2 at a
vertex which already has a predecessor. -/
set_option maxHeartbeats 1800000 in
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

omit [Fintype V] in
/- If every list has size at least M−d, and for
each i a different designated leaf has at least M−i choices, use Hall.
No hypotheses on intersections are needed. -/
set_option maxHeartbeats 1800000 in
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

set_option maxHeartbeats 1800000 in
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


def terminal (A : V → V → Prop) (k d : ℕ) (v : V) : Prop :=
  Ready A k d v ∧ ¬ ∃ w, A v w ∧ Ready A k d w

/- A high root has a ready successor and more than d nonterminal
eligible exits. Nonterminal is needed to resolve the last collision. -/
set_option maxHeartbeats 1800000 in
theorem richEdge (ori : ∀ x y, A x y → ¬ A y x) (hk : d + 3 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ x y, k ≤ deg A x + 2 ∧ A x y ∧ Ready A k d y ∧
      d < ((tier A k x d).filter fun v => ¬terminal A k d v).card := by
  by_contra no
  have cut (x : V) : ∃ i : ℕ, i ≤ d ∧
      (¬ Ready A k d x → k ≤ deg A x + 2 → (tier A k x i).card ≤ i) ∧
      (Ready A k d x → i = d) := by
    by_cases h : ¬ Ready A k d x ∧ k ≤ deg A x + 2
    · have hn : ¬ ∀ i < d, i < (tier A k x i).card := fun r => h.1 ⟨h.2,r⟩
      push Not at hn
      obtain ⟨i,hi,e⟩ := hn
      exact ⟨i,hi.le,fun _ _ => e,fun r => (h.1 r).elim⟩
    exact ⟨d,le_rfl,fun u v => (h ⟨u,v⟩).elim,fun _ => rfl⟩
  choose a ha using cut
  let lo (x : V) := if k ≤ deg A x + 2 then (if terminal A k d x then 0 else 1)
    else 2*(k-2-deg A x)
  let hi (x : V) := if k ≤ deg A x + 2 then (if terminal A k d x then 0 else 2*a x+1)
    else 2*k-4
  let paid (x : V) := univ.filter fun y => A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y
  have cap (x : V) : hi x < 2*k-3 := by
    have := (ha x).1
    unfold hi
    split_ifs <;> omega
  have cost (x : V) : lo x + 2 * (paid x).card ≤ hi x := by
    by_cases tx : k ≤ deg A x + 2
    · by_cases rx : terminal A k d x
      · have nil : paid x = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          intro y h
          obtain ⟨_,e,le,_⟩ := mem_filter.mp h
          simp only [hi,if_pos tx,if_pos rx,lo] at le
          split at le
          next ty =>
            split at le
            next ry => exact rx.2 ⟨y,e,ry.1⟩
            omega
          omega
        simp [nil,lo,hi,tx,rx]
      have sub : paid x ⊆ (tier A k x (a x)).filter fun v => ¬ terminal A k d v := by
        intro y h
        obtain ⟨hy,e,le,l⟩ := mem_filter.mp h
        simp only [hi,if_pos tx,if_neg rx,lo] at le l
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy,e,?_⟩,?_⟩
        · split at le <;> omega
        intro r
        simp [r.1.1,r] at l
      have small : (paid x).card ≤ a x := by
        by_cases t : Ready A k d x
        · have suc : ∃ y, A x y ∧ Ready A k d y := by
            by_contra z
            exact rx ⟨t,z⟩
          obtain ⟨y,xy,ry⟩ := suc
          rw [(ha x).2.2 t] at sub ⊢
          exact (card_le_card sub).trans (le_of_not_gt fun high => no ⟨x,y,tx,xy,ry,high⟩)
        exact (card_le_card (sub.trans (filter_subset _ _))).trans ((ha x).2.1 t tx)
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

/- Either change the second centre, or replace a conflicting tip by
a high successor of that centre. The d other tips keep their grades. -/
set_option maxHeartbeats 1800000 in
theorem adjacentFans (ori : ∀ x y, A x y → ¬ A y x) (hk : d + 3 ≤ k)
    (hd : 0 < d)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (x y z : V) (f : Fin d → V), k ≤ deg A x + 2 ∧ A x y ∧ k ≤ deg A y + 2 ∧
      A x z ∧ y ≠ z ∧ k ≤ deg A z + d + 2 ∧ Function.Injective f ∧
      ∀ i, A y (f i) ∧ k ≤ deg A (f i) + i.val + 2 ∧ f i ≠ z := by
  obtain ⟨x,y,hx,xy,ry,many⟩ := richEdge ori hk chi
  let S := (tier A k x d).filter fun v => ¬terminal A k d v
  obtain ⟨f,inj,ff⟩ := selectFan ry
  have hy := ry.1
  by_cases spare : ∃ z ∈ S, y ≠ z ∧ ∀ i, f i ≠ z
  · obtain ⟨z,hz,yz,off⟩ := spare
    obtain ⟨xz,tz⟩ := (mem_filter.mp (mem_filter.mp hz).1).2
    exact ⟨x,y,z,f,hx,xy,hy,xz,yz,tz,inj,fun i => ⟨(ff i).1,(ff i).2,off i⟩⟩
  have ym : y ∈ S := by
    by_contra ns
    have sub : S ⊆ univ.image f := by
      intro z hz
      by_contra none
      exact spare ⟨z,hz,by rintro rfl; contradiction,
        fun i h => none (mem_image.mpr ⟨i,mem_univ _,h⟩)⟩
    have u := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_fin] at u
    exact many.not_ge u
  have suc : ∃ w, A y w ∧ Ready A k d w := by
    by_contra z
    exact (mem_filter.mp ym).2 ⟨ry,z⟩
  obtain ⟨w,yw,rw⟩ := suc
  by_cases xw : A x w
  · obtain ⟨g,ig,gg⟩ := selectFan rw
    refine ⟨x,w,y,g,hx,xw,rw.1,xy,?_,by omega,ig,?_⟩
    · rintro rfl; exact ori _ _ yw yw
    intro i
    refine ⟨(gg i).1,(gg i).2,?_⟩
    intro h
    have e := (gg i).1
    rw [h] at e
    exact ori _ _ yw e
  have big : d < S.card := many
  have pos : 0 < (S.erase y).card := by rw [card_erase_of_mem ym]; omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨zy,zs⟩ := mem_erase.mp hz
  obtain ⟨xz,tz⟩ := (mem_filter.mp (mem_filter.mp zs).1).2
  have someZ : ∃ i, f i = z := by
    by_contra no
    exact spare ⟨z,zs,zy.symm,fun i h => no ⟨i,h⟩⟩
  obtain ⟨i,fi⟩ := someZ
  by_cases used : ∃ j, f j = w
  · obtain ⟨j,hj⟩ := used
    have sub : S ⊆ insert y ((univ.erase j).image f) := by
      intro v hv
      by_cases h : y = v
      · exact mem_insert.mpr (.inl h.symm)
      apply mem_insert.mpr
      right
      by_contra bad
      refine spare ⟨v,hv,h,?_⟩
      intro l e
      by_cases lj : l = j
      · subst l
        rw [hj] at e
        have := (mem_filter.mp (mem_filter.mp hv).1).2.1
        exact xw (e.symm ▸ this)
      exact bad (mem_image.mpr ⟨l,mem_erase.mpr ⟨lj,mem_univ _⟩,e⟩)
    have s := (card_le_card sub).trans (card_insert_le _ _)
    have u : ((univ.erase j).image f).card ≤ (univ.erase j).card := card_image_le
    have v : (univ.erase j).card = d-1 := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let g (j : Fin d) := if j = i then w else f j
  have new : ∀ j, f j ≠ w := fun j h => used ⟨j,h⟩
  refine ⟨x,y,z,g,hx,xy,hy,xz,zy.symm,tz,?_,?_⟩
  · intro l j h
    simp only [g] at h
    split_ifs at h <;> grind
  intro j
  have hw := rw.1
  dsimp [g]
  split
  · exact ⟨yw,by omega,fun h => xw (h.symm ▸ xz)⟩
  next h => exact ⟨(ff j).1,(ff j).2,fun e => h (inj (e.trans fi.symm))⟩

variable {T : Digraph (Fin k)} {r : Fin k}

/- The root has a side tip a and a child b carrying arbitrarily many
tips. All internal vertices may support arbitrary additional leaves.
The same d designated leaves pay for the entire family at once. -/
set_option maxHeartbeats 1800000 in
theorem expandAdjacent (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {a b : Fin k} (ra : T.Adj r a) (rb : T.Adj r b) (ab : a ≠ b)
    (ai : a ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (fan : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, i = r ∨ i = a ∨ i = b ∨ T.Adj b i)
    (live : ∃ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, T.Adj b i) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let C := (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).filter (T.Adj b)
  have prior := parents tree root
  have ar : a ≠ r := by rintro rfl;exact tree.1 _ _ ra ra
  have br : b ≠ r := by rintro rfl;exact tree.1 _ _ rb rb
  have nz : C.Nonempty := by
    obtain ⟨i,hi,e⟩ := live
    exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  have pos := card_pos.mpr nz
  have spec (i) (hi : i ∈ C) : i ≠ b ∧ i ≠ r ∧ i ≠ a ∧ T.Adj b i := by
    have e := (mem_filter.mp hi).2
    refine ⟨by rintro rfl; exact tree.1 _ _ e e,by rintro rfl;exact prior.1 _ e,?_,e⟩
    rintro rfl
    exact br (prior.2 _ _ _ e ra)
  have atTip (i : ↥C) : ∃ j : Leaves T, T.Adj i.val j.val := by
    obtain ⟨_,j,e⟩ := mem_filter.mp (mem_filter.mp i.property).1
    have no : j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
      intro ij
      rcases fan j ij with h|h|h|bj
      · subst j; exact prior.1 _ e
      · subst j; exact (spec _ i.property).2.1 (prior.2 _ _ _ e ra)
      · subst j; exact (spec _ i.property).2.1 (prior.2 _ _ _ e rb)
      exact (spec _ i.property).1 (prior.2 _ _ _ e bj)
    exact ⟨⟨j,mem_compl.mpr no⟩,e⟩
  choose leaf edge using atTip
  have ileaf : Function.Injective leaf := by
    intro i j eq
    have h := edge i
    rw [eq] at h
    exact Subtype.ext (prior.2 _ _ _ h (edge j))
  have bc : b ∉ C := fun h => (spec _ h).1 rfl
  have ac : a ∉ C := fun h => (spec _ h).2.2.1 rfl
  have rc : r ∉ C := fun h => (spec _ h).2.1 rfl
  have bi : b ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    obtain ⟨i,_,e⟩ := live
    exact mem_filter.mpr ⟨mem_univ _,i,e⟩
  have sz : C.card + 3 ≤ k := by
    have le := card_le_card (insert_subset ai (insert_subset bi
      (filter_subset (T.Adj b) (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T))))
    rw [card_insert_of_notMem (show a ∉ insert b C from fun h => (mem_insert.mp h).elim ab ac),card_insert_of_notMem bc] at le
    obtain ⟨i,hi⟩ := nz
    have lt := card_lt_univ_of_notMem (mem_compl.mp (leaf ⟨i,hi⟩).property)
    rw [Fintype.card_fin] at lt
    omega
  obtain ⟨x,y,z,f,hx,xy,hy,xz,yz,hz,inj,ff⟩ := adjacentFans ori sz pos chi
  let idx := C.equivFin
  let g (i : Fin k) := if h : i ∈ C then f (idx ⟨i,h⟩) else
    if i = b then y else if i = a then z else x
  have gb : g b = y := by simp [g,bc]
  have ga : g a = z := by simp [g,ac,ab]
  have gr : g r = x := by simp [g,rc,br.symm,ar.symm]
  have gf (i : ↥C) : g i.val = f (idx i) := by simp [g,i.property]
  have off (i) (hi : i ∉ C) : g i = x ∨ g i = y ∨ g i = z := by
    simp only [g,dif_neg hi];split_ifs <;> simp
  have nx : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have nzx : x ≠ z := by rintro rfl;exact ori _ _ xz xz
  have apart (i) (hi : i ∈ C) (j) (hj : j ∉ C) : g i ≠ g j := by
    have e : A y (g i) := by rw [gf ⟨i,hi⟩];exact (ff _).1
    intro eq
    rw [eq] at e
    rcases off _ hj with h|h|h
    · rw [h] at e;exact ori _ _ xy e
    · rw [h] at e;exact ori _ _ e e
    rw [gf ⟨i,hi⟩,h] at eq
    exact (ff _).2.2 eq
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
      have casesOff (t) (ht : t ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (ct : t ∉ C) : t = r ∨ t = a ∨ t = b := by
        rcases fan _ ht with h|h|h|e
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        exact (ct (mem_filter.mpr ⟨ht,e⟩)).elim
      have := casesOff _ hi ci
      have := casesOff _ hj cj
      grind
    intro i j e hj
    rcases fan _ hj with h|h|h|bj
    · subst j;exact (prior.1 _ e).elim
    · subst j;rw [prior.2 _ _ _ e ra,gr,ga];exact xz
    · subst j;rw [prior.2 _ _ _ e rb,gr,gb];exact xy
    rw [prior.2 _ _ _ e bj,gb,gf ⟨j,mem_filter.mpr ⟨hj,bj⟩⟩]
    exact (ff _).1
  refine ⟨g,ok.1,ok.2,?_⟩
  have tips (i : ↥C) (j : Leaves T) (e : T.Adj i.val j.val) :
      Fintype.card (Leaves T) ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g j).card + (idx i).val := by
    apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,b,(spec _ i.property).2.2.2⟩)
    rw [gf]
    have h := (ff (idx i)).2.1
    omega
  refine gradedHall (d := C.card) _ ?_ (fun i => leaf (idx.symm i))
    (ileaf.comp idx.symm.injective) ?_
  · intro j
    have jr : j.val ≠ r := fun h => mem_compl.mp j.property (h.symm ▸ rootLive hk root)
    obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left jr
    by_cases ci : i ∈ C
    · exact (tips ⟨i,ci⟩ j e).trans (Nat.add_le_add_left (idx ⟨i,ci⟩).isLt.le _)
    by_cases ia : i = a
    · subst i
      apply leafBound ori tree root ok j e (n := 2) (.inr ⟨rfl,r,ra⟩)
      rw [ga]
      omega
    apply leafBound ori tree root ok j e (n := 1) (.inl rfl)
    simp only [g,dif_neg ci,if_neg ia]
    split <;> omega
  intro i
  simpa only [Equiv.apply_symm_apply] using tips (idx.symm i) _ (edge (idx.symm i))

end OutwardFan
