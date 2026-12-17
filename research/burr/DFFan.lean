import DEHall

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

/- Burr P5 • DF. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   On top of the DE tree interface and the list-colouring lemma in the OMA
   reduction. Every leaf of the internal star may carry its own leaf set. -/

namespace OutwardFan
open OutwardChain OutwardCuts
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {A : V → V → Prop} {k d : ℕ}

noncomputable def deg (A : V → V → Prop) (x : V) := (univ.filter (A x)).card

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

def Active (A : V → V → Prop) (k : ℕ) (x : V) :=
  k ≤ deg A x + 2 ∧ ∃ y, A x y ∧ k ≤ deg A y + 2

/-- One child may itself have a high child. In the absence of a fork with
a continuing arm, among active vertices there is at most one outgoing
edge, and a vertex with such an edge cannot point to a medium low vertex. -/
theorem bentColors (ori : ∀ x y, A x y → ¬ A y x) (hk : 4 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ x y z w, A x y ∧ A x z ∧ A y w ∧ y ≠ z ∧ z ≠ w ∧
      k ≤ deg A x + 2 ∧ k ≤ deg A y + 2 ∧ k ≤ deg A w + 2 ∧ k ≤ deg A z + 3 := by
  by_contra no
  let two (x : V) := ∃ y, A x y ∧ Active A k y
  have block {x y z} (hx : k ≤ deg A x + 2) (xy : A x y) (ay : Active A k y)
      (xz : A x z) (mz : k ≤ deg A z + 3) (yz : y ≠ z) : A y z ∧ k ≤ deg A z + 2 := by
    obtain ⟨hy,w,yw,hw⟩ := ay
    by_cases h : z = w
    · subst z;exact ⟨yw,hw⟩
    exact (no ⟨x,y,z,w,xy,xz,yw,yz,h,hx,hy,hw,mz⟩).elim
  let lo (x : V) := if k ≤ deg A x + 2 then (if Active A k x then 1 else 0)
    else 2*(k-2-deg A x)
  let hi (x : V) := if k ≤ deg A x + 2 then (if Active A k x then (if two x then 3 else 1) else 0)
    else 2*k-4
  let paid (x : V) := univ.filter fun y => A x y ∧ lo y ≤ hi x ∧ lo x ≤ hi y
  have cap (x : V) : hi x < 2*k-3 := by unfold hi;split_ifs <;> omega
  have cost (x : V) : lo x + 2 * (paid x).card ≤ hi x := by
    by_cases tx : k ≤ deg A x + 2
    · by_cases ax : Active A k x
      · have step {z} (hz : z ∈ paid x) : A x z ∧ Active A k z := by
          obtain ⟨_,e,l,h⟩ := mem_filter.mp hz
          refine ⟨e,?_⟩
          simp only [lo,hi,if_pos tx,if_pos ax] at l h
          by_cases tz : k ≤ deg A z + 2
          · by_contra az
            simp [tz,az] at h
          rw [if_neg tz] at l
          split at l
          next yes =>
            obtain ⟨y,xy,ay⟩ := yes
            have ne : y ≠ z := by rintro rfl;exact tz ay.1
            exact (tz (block tx xy ay e (by omega) ne).2).elim
          omega
        have small : (paid x).card ≤ 1 := by
          apply card_le_one.mpr
          intro y hy z hz
          obtain ⟨xy,ay⟩ := step hy
          obtain ⟨xz,az⟩ := step hz
          by_contra ne
          have cy := ay.1
          have cz := az.1
          exact ori _ _ (block tx xy ay xz (by omega) ne).1
            (block tx xz az xy (by omega) (Ne.symm ne)).1
        simp only [lo,hi,if_pos tx,if_pos ax]
        split
        · omega
        next nt =>
          have nil : paid x = ∅ := eq_empty_of_forall_notMem fun y h => nt ⟨y,step h⟩
          simp [nil]
      have nil : paid x = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro y h
        obtain ⟨_,e,l,_⟩ := mem_filter.mp h
        have ny : ¬ k ≤ deg A y + 2 := fun hy => ax ⟨tx,y,e,hy⟩
        simp only [lo,hi,if_pos tx,if_neg ax,if_neg ny] at l
        omega
      simp [lo,hi,tx,ax,nil]
    have h : (paid x).card ≤ deg A x :=
      card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
    simp only [lo,hi,if_neg tx]
    omega
  have col := intervals ori (p := 2*k-3) (by omega) lo hi cap cost
  have h := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ 2*k-3 := by exact_mod_cast h
  omega

/-- The other shape with four internal vertices. -/
theorem bentExpansion (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {a b c : Fin k} (ab : a ≠ b) (ra : T.Adj r a) (rb : T.Adj r b)
    (ac : T.Adj a c) (shape : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T = {r,a,b,c}) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  have prior := parents tree root
  have nr : r ≠ a := by rintro rfl;exact tree.1 _ _ ra ra
  have nb : r ≠ b := by rintro rfl;exact tree.1 _ _ rb rb
  have nc : r ≠ c := by rintro rfl;exact prior.1 a ac
  have na : a ≠ c := by rintro rfl;exact tree.1 _ _ ac ac
  have bc : b ≠ c := by rintro rfl;exact nr (prior.2 _ _ _ rb ac)
  have hk : 4 ≤ k := by simpa [nr,nb,nc,ab,na,bc] using card_le_univ ({r,a,b,c} : Finset _)
  obtain ⟨x,y,z,w,xy,xz,yw,yz,zw,hx,hy,hw,hz⟩ := bentColors ori hk chi
  have nxy : x ≠ y := by rintro rfl;exact ori _ _ xy xy
  have nxz : x ≠ z := by rintro rfl;exact ori _ _ xz xz
  have nyw : y ≠ w := by rintro rfl;exact ori _ _ yw yw
  have nxw : x ≠ w := by rintro rfl;exact ori _ _ xy yw
  let g (i : Fin k) := if i=r then x else if i=a then y else if i=b then z else w
  have gr : g r = x := by simp [g]
  have ga : g a = y := by simp [g,nr.symm]
  have gb : g b = z := by simp [g,nb.symm,ab.symm]
  have gc : g c = w := by simp [g,nc.symm,na.symm,bc.symm]
  have casesCore (i) (hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : i=r ∨ i=a ∨ i=b ∨ i=c := by simpa [shape] using hi
  have ok : Core A T g := by
    constructor
    · intro i hi j hj e
      rcases casesCore i hi with rfl|rfl|rfl|rfl <;>
        rcases casesCore j hj with rfl|rfl|rfl|rfl <;>
        simp [gr,ga,gb,gc,nxy,nxz,nyw,nxw,yz,zw,nxy.symm,nxz.symm,nyw.symm,nxw.symm,yz.symm,zw.symm] at e ⊢
    intro i j e hj
    rcases casesCore j hj with h|h|h|h <;> subst j
    · exact (prior.1 _ e).elim
    · rwa [prior.2 _ _ _ e ra,gr,ga]
    · rwa [prior.2 _ _ _ e rb,gr,gb]
    rwa [prior.2 _ _ _ e ac,ga,gc]
  have ci : c ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by simp [shape]
  obtain ⟨_,j,e⟩ := mem_filter.mp ci
  have out : j ∉ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    intro hj
    rcases casesCore j hj with h|h|h|h <;> subst j
    · exact prior.1 _ e
    · exact nc (prior.2 _ _ _ ra e)
    · exact nc (prior.2 _ _ _ rb e)
    exact tree.1 _ _ e e
  let tip : Leaves T := ⟨j,mem_compl.mpr out⟩
  refine ⟨g,ok.1,ok.2,gradedHall (d := 1) _ ?_ (fun _ => tip)
    (fun i j _ => Subsingleton.elim i j) ?_⟩
  · intro l
    have lr : l.val ≠ r := fun h => mem_compl.mp l.property (by rw [h,shape];simp)
    obtain ⟨i,_,il⟩ := (root l.val).cases_tail.resolve_left lr
    have hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,_,il⟩
    rcases casesCore i hi with h|h|h|h <;> subst i
    · apply leafBound ori tree root ok l il (n := 1) (.inl rfl)
      rw [gr];omega
    · apply leafBound ori tree root ok l il (n := 1) (.inl rfl)
      rw [ga];omega
    · apply leafBound ori tree root ok l il (n := 2) (.inr ⟨rfl,r,rb⟩)
      rw [gb];omega
    apply leafBound ori tree root ok l il (n := 1) (.inl rfl)
    rw [gc];omega
  intro i
  apply leafBound ori tree root ok tip (i := c) e (n := 2) (.inr ⟨rfl,a,ac⟩)
  rw [gc];omega

/-- This is the exact Expands conclusion of R2.H2, on all internal
cores of size at most four. There is no bound on the order of the tree. -/
theorem fourInternal (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (branch : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T) (small : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card ≤ 4) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨a,b,c,bc,ab,ac,ib,ic⟩ := branch
  have prior := parents tree root
  have ia : a ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,b,ab⟩
  have nab : a ≠ b := by rintro rfl;exact tree.1 _ _ ab ab
  have nac : a ≠ c := by rintro rfl;exact tree.1 _ _ ac ac
  have tri := insert_subset ia (insert_subset ib (singleton_subset_iff.mpr ic))
  have cover (v) (iv : v ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) :
      OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T = {v,a,b,c} := by
    refine (eq_of_subset_of_card_le (insert_subset iv tri) ?_).symm
    simpa [va,vb,vc,nab,nac,bc] using small
  by_cases ra : r = a
  · subst r
    by_cases all : ∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, i=a ∨ i=a ∨ T.Adj a i
    · exact expandFan ori hk chi tree root (.inl rfl) all ⟨b,ib,ab⟩
    push Not at all
    obtain ⟨v,iv,va,_,no⟩ := all
    have vb : v ≠ b := by rintro rfl;exact no ab
    have vc : v ≠ c := by rintro rfl;exact no ac
    have shape := cover v iv va vb vc
    obtain ⟨i,_,e⟩ := (root v).cases_tail.resolve_left va
    have hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,v,e⟩
    rw [shape] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h|h <;> subst i
    · exact (tree.1 _ _ e e).elim
    · exact (no e).elim
    · exact bentExpansion ori chi tree root bc ab ac e (by rw [shape];ext;simp only [mem_insert,mem_singleton];grind)
    exact bentExpansion ori chi tree root bc.symm ac ab e (by rw [shape];ext;simp only [mem_insert,mem_singleton];grind)
  have rb : r ≠ b := by rintro rfl;exact prior.1 _ ab
  have rc : r ≠ c := by rintro rfl;exact prior.1 _ ac
  have shape := cover _ (rootLive hk root) ra rb rc
  obtain ⟨i,_,e⟩ := (root a).cases_tail.resolve_left (Ne.symm ra)
  have hi : i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,a,e⟩
  have ir : i = r := by
    rw [shape] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h|h <;> subst i
    · rfl
    · exact (tree.1 _ _ e e).elim
    · exact (tree.1 _ _ ab e).elim
    exact (tree.1 _ _ ac e).elim
  subst i
  refine expandFan ori hk chi tree root (.inr e) ?_ ⟨b,ib,ab⟩
  intro j hj
  rw [shape] at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with h|h|h|h <;> subst j <;> simp [ab,ac]

/-- Internal stars rooted at the centre or at one of their tips. -/
def HasFan (T : Digraph (Fin k)) (r : Fin k) : Prop :=
  ∃ b, (b = r ∨ T.Adj r b) ∧
    (∀ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, i = r ∨ i = b ∨ T.Adj b i) ∧
    ∃ i ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, T.Adj b i

/-- Only this residual implication is still needed for the H2 of PR 290001. -/
def Remaining : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ r, (∀ v, Relation.ReflTransGen T.Adj r v) →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine T →
      ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T →
      OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T → 5 ≤ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card → ¬ HasFan T r → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T

theorem remaining_iff :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H2 ↔ Remaining := by
  constructor
  · intro h k hk V _ A ori chi T tree r root s p br _ _
    exact h k hk V A ori chi T tree ⟨r,root⟩ s p br
  intro h k hk V _ A ori chi T tree reach s p br
  obtain ⟨r,root⟩ := reach
  by_cases small : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card ≤ 4
  · exact fourInternal ori hk chi tree root br small
  by_cases has : HasFan T r
  · obtain ⟨b,stem,fan,live⟩ := has
    exact expandFan ori hk chi tree root stem fan live
  exact h k hk V A ori chi T tree r root s p br (by omega) has
end OutwardFan
