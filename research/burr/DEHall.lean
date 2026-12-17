import Proof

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

namespace OutwardCuts
open OutwardChain
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}
/- Optimal Hall cuts for moving a parent. @rafajero with Codex.
   This file is independent of the proof of H1 except for the tree interface. -/
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] {d : ℕ}

section Groups
omit [Fintype V] in
theorem minimalGroups (F : I → Finset V) (w : I → ℕ)
    (bad : ∃ S : Finset I, (S.biUnion F).card < ∑ i∈S, w i) :
    ∃ S : Finset I, ∃ D : ℕ, 0<D ∧ (S.biUnion F).card + D = ∑ i∈S, w i ∧
      ∀ B ⊆ S, B.Nonempty →
        (S.biUnion F \ (S \ B).biUnion F).card + D ≤ ∑ i∈B, w i := by
  let L := univ.filter fun S : Finset I => (S.biUnion F).card < ∑ i∈S, w i
  obtain ⟨Q,hq⟩ := bad
  obtain ⟨S,hs,sm⟩ := L.exists_min_image card ⟨Q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  have less := (mem_filter.mp hs).2
  refine ⟨S,(∑ i∈S,w i)-(S.biUnion F).card,by omega,by omega,?_⟩
  intro B bs live
  have lt := card_pos.mpr live
  have := card_sdiff_add_card_eq_card bs
  have ok : ∑ i∈S \ B,w i ≤ ((S \ B).biUnion F).card := by
    by_contra! no
    have := sm _ (mem_filter.mpr ⟨mem_univ _,no⟩)
    omega
  have cost := sum_sdiff bs (f:=w)
  have cover := card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left F
    (show S \ B ⊆ S from sdiff_subset))
  omega
end Groups

noncomputable def gap (F : I → Finset V) (S : Finset I) : ℤ :=
  (S.card : ℤ) - (S.biUnion F).card

omit [Fintype V] [Fintype I] in
theorem lattice (F : I → Finset V) (S T : Finset I) :
    gap F S + gap F T ≤ gap F (S ∪ T) + gap F (S ∩ T) := by
  have small : (S ∩ T).biUnion F ⊆ S.biUnion F ∩ T.biUnion F :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  have := card_le_card small
  have p := card_union_add_card_inter S T
  have q := card_union_add_card_inter (S.biUnion F) (T.biUnion F)
  unfold gap
  rw [union_biUnion]
  omega

noncomputable def debt (F : I → Finset V) : ℤ :=
  univ.sup' univ_nonempty (gap F)

omit [Fintype V] in
theorem gapBound (F : I → Finset V) (S : Finset I) : gap F S ≤ debt F :=
  le_sup' (gap F) (mem_univ S)

omit [Fintype V] in
theorem leastWorst (F : I → Finset V) :
    ∃ S : Finset I, gap F S = debt F ∧ ∀ U, gap F U = debt F → S ⊆ U := by
  let C := univ.filter fun S => gap F S = debt F
  obtain ⟨Q,_,hq⟩ := exists_mem_eq_sup' univ_nonempty (gap F)
  obtain ⟨S,hs,lo⟩ := C.exists_min_image card ⟨Q,mem_filter.mpr ⟨mem_univ _,hq.symm⟩⟩
  have eq := (mem_filter.mp hs).2
  refine ⟨S,eq,?_⟩
  intro U hu
  have a := lattice F S U
  have b := gapBound F (S ∪ U)
  have c := gapBound F (S ∩ U)
  have eq' : gap F (S ∩ U)=debt F := by omega
  have le := lo _ (mem_filter.mpr ⟨mem_univ _,eq'⟩)
  exact (eq_of_subset_of_card_le inter_subset_left le) ▸ (show S ∩ U ⊆ U from inter_subset_right)

/- All near-extremal cuts missing a compulsory block lie in one cut.
   The old parent can additionally pay for a second block. -/
omit [Fintype V] in
theorem oneBarrier (F : I → Finset V) (J : Finset I)
    (avoid : ∀ U, Disjoint U J → gap F U < debt F)
    (Z : Finset V) (live : Z.Nonempty)
    (forced : ∀ z∈Z, ∃ U, Disjoint U J ∧ gap F U + 1 = debt F ∧ z∈U.biUnion F) :
    ∃ U, Disjoint U J ∧ gap F U + 1 = debt F ∧ Z ⊆ U.biUnion F ∧
      (Z.card : ℤ) + J.card + debt F ≤ Fintype.card I + (1 : ℤ) := by
  let C := univ.filter fun S => Disjoint S J ∧ gap F S + 1 = debt F
  obtain ⟨z,hz⟩ := live
  obtain ⟨Q,dq,gq,_⟩ := forced z hz
  obtain ⟨U,hu,top⟩ := C.exists_max_image card ⟨Q,mem_filter.mpr ⟨mem_univ _,dq,gq⟩⟩
  obtain ⟨du,gu⟩ := (mem_filter.mp hu).2
  have cov : Z ⊆ U.biUnion F := by
    intro x hx
    obtain ⟨W,dw,gw,xw⟩ := forced x hx
    have sep := disjoint_union_left.mpr ⟨du,dw⟩
    have p := avoid _ sep
    have q := avoid _ (du.mono_left (show U ∩ W ⊆ U from inter_subset_left))
    have := lattice F U W
    have eq : gap F (U ∪ W)+1=debt F := by omega
    have up := top _ (mem_filter.mpr ⟨mem_univ _,sep,eq⟩)
    have sub : W ⊆ U := union_eq_left.mp (eq_of_subset_of_card_le subset_union_left up).symm
    exact biUnion_subset_biUnion_of_subset_left F sub xw
  refine ⟨U,du,gu,cov,?_⟩
  have cap := card_le_univ (U ∪ J)
  rw [card_union_of_disjoint du] at cap
  have := card_le_card cov
  unfold gap at gu
  omega

omit [Fintype V] in
theorem swapCut [DecidableEq I] (F G : I → Finset V) (Y X : Finset I) (z b : V)
    (avoid : ∀ U, Disjoint U Y → gap F U < debt F)
    (opt : debt F ≤ debt G)
    (wide : ∀ i∈Y, (Fintype.card I : ℤ) < (G i).card + debt F)
    (keep : ∀ i, i∉Y → F i ⊆ insert z (G i))
    (fresh : ∀ i, b ∉ F i)
    (gain : ∀ i∈X, b ∈ G i) :
    ∃ U, Disjoint U (Y ∪ X) ∧ gap F U + 1 = debt F ∧ z∈U.biUnion F := by
  obtain ⟨U,eq,_⟩ := leastWorst G
  have eq' := eq
  unfold gap at eq'
  have dy : Disjoint U Y := by
    refine disjoint_left.mpr ?_
    intro i hi iy
    have := card_le_card (show G i ⊆ U.biUnion G from fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
    have := wide i iy
    have := card_le_univ U
    omega
  have prev := avoid U dy
  have prev' := prev
  unfold gap at prev'
  have sets : U.biUnion F ⊆ insert z (U.biUnion G) := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp (keep i (disjoint_left.mp dy hi) h) with e|ok
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i,hi,ok⟩))
  have le := card_le_card sets
  have fee := card_insert_le z (U.biUnion G)
  have same := eq_of_subset_of_card_le sets (by omega)
  refine ⟨U,disjoint_union_right.mpr ⟨dy,?_⟩,by unfold gap;omega,by rw [same];simp⟩
  refine disjoint_left.mpr ?_
  intro i hi ix
  have old : b∈U.biUnion F := by
    rw [same]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,gain i ix⟩)
  obtain ⟨j,_,jv⟩ := mem_biUnion.mp old
  exact fresh j jv

omit [Fintype V] in
theorem localPaint (ori : ∀ x y, A x y → ¬A y x) (S : Finset V)
    {p : ℕ} (hp : 0<p) (b : V → ℕ)
    (pay : ∀ x∈S, 2*(S.filter (A x)).card < b x ∧ b x ≤ p) :
    ∃ f : V → ℕ, (∀ x∈S, f x < b x) ∧
      ∀ x∈S, ∀ y∈S, (fromRel A).Adj x y → f x ≠ f y := by
  let L (x : V) := univ.filter fun i : Fin p => i.val < b x
  have count (U : Finset V) (sub : U ⊆ S) (x) (hx : x∈U) :
      2*(U.filter (A x)).card < (L x).card := by
    have cap := pay x (sub hx)
    have le := card_le_card (filter_subset_filter (A x) sub)
    have inL : range (b x) ⊆ (L x).image Fin.val := by
      intro i hi
      have l := mem_range.mp hi
      exact mem_image.mpr ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩
    have := (card_le_card inL).trans card_image_le
    rw [card_range] at this
    omega
  have sparse (U : Finset V) (sub : U ⊆ S) (ne : U.Nonempty) :
      ∃ x∈U, (U.filter ((fromRel A).Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori U).symm
  obtain ⟨f,mem,diff⟩ :=
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor (fromRel A) hp L S sparse
  exact ⟨fun x => (f x).val,fun x hx => (mem_filter.mp (mem x hx)).2,
    fun x hx y hy e he => diff x hx y hy e (Fin.ext he)⟩

noncomputable def tall (A : V → V → Prop) (k : ℕ) :=
  univ.filter fun x => k-2 ≤ (univ.filter (A x)).card

theorem forkColors (ori : ∀ x y, A x y → ¬A y x) (hk : 5≤k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ x∈tall A k, ∃ y∈tall A k, ∃ z, y≠z ∧ A x y ∧ A x z ∧
      (z∈tall A k ∨ k-3 ≤ (((tall A k)ᶜ).filter (A z)).card) := by
  let H := tall A k
  let L := Hᶜ
  let a (x : V) : ℕ := if (H.filter (A x)).Nonempty then 3 else 2
  let b (x : V) := if k-3 ≤ (L.filter (A x)).card then 2*k-5 else 2*k-6
  let p := 2*k-3
  by_contra no
  have single (x) (hx : x∈H) : 2*(H.filter (A x)).card < a x ∧ a x ≤ p := by
    have le : (H.filter (A x)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro y hy z hz
      obtain ⟨yh,e⟩ := mem_filter.mp hy
      obtain ⟨zh,f⟩ := mem_filter.mp hz
      by_contra ne
      exact no ⟨x,hx,y,yh,z,ne,e,f,.inl zh⟩
    unfold a p
    split
    · omega
    next empty => rw [not_nonempty_iff_eq_empty.mp empty,card_empty];omega
  have small (x) (hx : x∈L) : 2*(L.filter (A x)).card < b x ∧ b x ≤ p := by
    have less : (univ.filter (A x)).card < k-2 :=
      lt_of_not_ge fun e => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := card_le_card (filter_subset_filter (A x) (subset_univ L))
    unfold b p
    split <;> omega
  have hp : 0<p := by unfold p;omega
  obtain ⟨f,fs,fp⟩ := localPaint ori H hp a single
  obtain ⟨g,gs,gp⟩ := localPaint ori L hp b small
  have cross (x z) (hx : x∈H) (hz : z∈L) (adj : (fromRel A).Adj x z) :
      p-1-f x ≠ g z := by
    have one := fs x hx
    have two := gs z hz
    unfold a at one
    unfold b at two
    unfold p
    split at one
    · next h =>
        obtain ⟨y,hy⟩ := h
        obtain ⟨yh,e⟩ := mem_filter.mp hy
        split at two
        · next big =>
            rcases ((fromRel_adj _ _ _).mp adj).2 with xz|zx
            · exact (no ⟨x,hx,y,yh,z,fun h => mem_compl.mp hz (h ▸ yh),e,xz,.inr big⟩).elim
            have plus : L.filter (A z) ⊂ univ.filter (A z) :=
              ⟨filter_subset_filter _ (subset_univ _),fun sub => mem_compl.mp
                (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,zx⟩))).1 hx⟩
            have := card_lt_card plus
            have low : (univ.filter (A z)).card < k-2 :=
              lt_of_not_ge fun ge => mem_compl.mp hz (mem_filter.mpr ⟨mem_univ _,ge⟩)
            omega
        omega
    split at two <;> omega
  let col (x : V) := if x∈H then p-1-f x else g x
  have size (x) : col x < p := by
    unfold col
    split
    · omega
    next xh => exact (gs _ (mem_compl.mpr xh)).trans_le (small _ (mem_compl.mpr xh)).2
  have good {x y} (adj : (fromRel A).Adj x y) : col x ≠ col y := by
    unfold col
    split_ifs with hx hy hy
    · have := (fs x hx).trans_le (single _ hx).2
      have := (fs y hy).trans_le (single _ hy).2
      have := fp _ hx _ hy adj
      omega
    · exact cross x y hx (mem_compl.mpr hy) adj
    · exact (cross y x hy (mem_compl.mpr hx) adj.symm).symm
    exact gp _ (mem_compl.mpr hx) _ (mem_compl.mpr hy) adj
  have color : (fromRel A).Colorable p :=
    ⟨Coloring.mk (fun x => ⟨col x,size x⟩) (fun h he => good h (congrArg Fin.val he))⟩
  have le := chi.trans (chromaticNumber_le_iff_colorable.mpr color)
  have : 2*k-2 ≤ p := by exact_mod_cast le
  unfold p at this
  omega

def Core (A : V → V → Prop) (T : Digraph (Fin k)) (g : Fin k → V) :=
  Set.InjOn g (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T : Set (Fin k)) ∧
    ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T → A (g i) (g j)

abbrev Leaves (T : Digraph (Fin k)) := ↥((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)ᶜ : Finset (Fin k))

noncomputable def kids (T : Digraph (Fin k)) (y : Fin k) : Finset (Leaves T) :=
  univ.filter fun j => T.Adj y j.val

variable {T : Digraph (Fin k)} {g : Fin k → V}

theorem optimalCore (existsCore : ∃ g, Core A T g) (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    ∃ g, Core A T g ∧ 0 < debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) ∧
      (∀ h, Core A T h → debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) ≤ debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T h)) ∧
      ∃ j, ∀ U, gap (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) U = debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) → j∈U := by
  let C := univ.filter (Core A T)
  obtain ⟨g0,h0⟩ := existsCore
  obtain ⟨g,hg,lo⟩ := C.exists_min_image (fun h => debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T h))
    ⟨g0,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have ok := (mem_filter.mp hg).2
  have pos : 0<debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) := by
    by_contra! no
    apply fail
    refine ⟨g,ok.1,ok.2,?_⟩
    intro L
    have := gapBound (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) L
    unfold gap at this
    omega
  obtain ⟨S,eq,small⟩ := leastWorst (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g)
  have ne : S.Nonempty := by
    by_contra emp
    rw [not_nonempty_iff_eq_empty.mp emp] at eq
    simp [gap] at eq
    omega
  obtain ⟨j,hj⟩ := ne
  exact ⟨g,ok,pos,fun h hh => lo h (mem_filter.mpr ⟨mem_univ _,hh⟩),
    j,fun U hu => small U hu hj⟩

theorem treeBarrier (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (ok : Core A T g)
    (opt : ∀ h, Core A T h → debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) ≤ debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T h))
    {x y : Fin k} (edge : T.Adj x y) (iy : y∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)
    (compulsory : ∀ U, gap (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) U = debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) →
      ¬Disjoint U (kids T y))
    (Z : Finset V) (live : Z.Nonempty)
    (move : ∀ z∈Z, z∉(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image g ∧ A (g x) z ∧
      (∀ i∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, T.Adj y i → A z (g i)) ∧
      (Fintype.card (Leaves T) : ℤ) <
        (univ.filter fun v => v∉(OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image (Function.update g y z) ∧ A z v).card +
          debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g)) :
    ∃ U, Disjoint U (kids T y ∪ kids T x) ∧
      gap (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) U + 1 = debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) ∧
      Z ⊆ U.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) ∧
      (Z.card : ℤ) + (kids T y ∪ kids T x).card + debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g)
        ≤ Fintype.card (Leaves T) + (1 : ℤ) := by
  have xy : x ≠ y := by rintro rfl;exact tree.1 _ _ edge edge
  have strict (U) (d : Disjoint U (kids T y)) : gap (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) U < debt (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) :=
    lt_of_le_of_ne (gapBound _ _) (fun e => compulsory U e d)
  apply oneBarrier _ _ (fun U d => strict U (disjoint_union_right.mp d).1) _ live
  intro z hz
  obtain ⟨free,arc,back,wide⟩ := move z hz
  let h := Function.update g y z
  have same (i) (hi : i≠y) : h i=g i := Function.update_of_ne hi _ _
  have new : h y=z := Function.update_self _ _ _
  have far (i) (hi : i∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : z≠g i := fun e => free (e.symm ▸ mem_image_of_mem g hi)
  have valid : Core A T h := by
    constructor
    · intro i hi j hj eq
      by_cases a : i=y <;> by_cases b : j=y
      · exact a.trans b.symm
      · rw [a,new,same _ b] at eq
        exact (far j hj eq).elim
      · rw [b,new,same _ a] at eq
        exact (far i hi eq.symm).elim
      rw [same _ a,same _ b] at eq
      exact ok.1 hi hj eq
    intro i j e hj
    by_cases b : j=y
    · subst j
      rw [(parents tree root).2 i x y e edge,same _ xy,new]
      exact arc
    rw [same _ b]
    by_cases a : i=y
    · subst i
      rw [new]
      exact back _ hj e
    rw [same _ a]
    exact ok.2 _ _ e hj
  apply swapCut (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T h) _ _ z (g y) strict (opt h valid)
  · intro j hj
    apply wide.trans_le
    apply add_le_add_left
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro v hv
    obtain ⟨hv,fv,av⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hv,fv,?_⟩
    intro i e
    rw [(parents tree root).2 i y _ e (mem_filter.mp hj).2,new]
    exact av
  · intro j hj v hv
    obtain ⟨hv,fv,av⟩ := mem_filter.mp hv
    by_cases ev : v=z
    · exact mem_insert.mpr (.inl ev)
    refine mem_insert_of_mem (mem_filter.mpr ⟨hv,?_,?_⟩)
    · intro clash
      obtain ⟨i,hi,eq⟩ := mem_image.mp clash
      by_cases a : i=y
      · rw [a,new] at eq
        exact ev eq.symm
      rw [same _ a] at eq
      exact fv (mem_image.mpr ⟨i,hi,eq⟩)
    intro i e
    have a : i≠y := by rintro rfl;exact hj (mem_filter.mpr ⟨mem_univ _,e⟩)
    rw [same _ a]
    exact av i e
  · exact fun _ m => (mem_filter.mp m).2.1 (mem_image_of_mem g iy)
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro clash
    obtain ⟨i,hi,eq⟩ := mem_image.mp clash
    by_cases a : i=y
    · rw [a,new] at eq
      exact far y iy eq
    rw [same _ a] at eq
    exact a (ok.1 hi iy eq)
  intro i e
  rw [(parents tree root).2 i x _ e (mem_filter.mp hj).2,same _ xy]
  exact ok.2 _ _ edge iy

theorem forkExpansion (ori : ∀ x y, A x y → ¬A y x) (hk : 5≤k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) {r : Fin k} (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (branch : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T) (small : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card ≤ 3) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨a,b,c,bc,ab,ac,ib,ic⟩ := branch
  have ia : a ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := mem_filter.mpr ⟨mem_univ _,b,ab⟩
  have eab : a≠b := by rintro rfl;exact tree.1 _ _ ab ab
  have eac : a≠c := by rintro rfl;exact tree.1 _ _ ac ac
  have core : ({a,b,c} : Finset (Fin k)) = OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
    refine eq_of_subset_of_card_le (insert_subset ia (insert_subset ib (singleton_subset_iff.mpr ic))) ?_
    simpa [eab,eac,bc] using small
  have splitC (i) (hi : i∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : i=a ∨ i=b ∨ i=c := by simpa [← core] using hi
  have ra : r=a := by
    rcases splitC r (rootLive (by omega) root) with eq|eq|eq
    · exact eq
    · subst r;exact ((parents tree root).1 a ab).elim
    subst r;exact ((parents tree root).1 a ac).elim
  subst r
  have prior := parents tree root
  obtain ⟨x,hx,y,hy,z,yz,xy,xz,extra⟩ := forkColors ori hk chi
  have exy : x≠y := by rintro rfl;exact ori _ _ xy xy
  have exz : x≠z := by rintro rfl;exact ori _ _ xz xz
  let g i := if i=a then x else if i=b then y else z
  have ga : g a=x := by simp [g]
  have gb : g b=y := by simp [g,eab.symm]
  have gc : g c=z := by simp [g,eac.symm,bc.symm]
  have used : (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image g = {x,y,z} := by simp [← core,ga,gb,gc]
  have inj : Set.InjOn g (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T : Set (Fin k)) := by
    intro i hi j hj
    rcases splitC i hi with rfl|rfl|rfl <;> rcases splitC j hj with rfl|rfl|rfl <;>
      simp [ga,gb,gc,exy,exy.symm,exz,exz.symm,yz,yz.symm]
  have arcs (i j) (e : T.Adj i j) (hj : j∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T) : A (g i) (g j) := by
    rcases splitC _ hj with rfl|rfl|rfl
    · exact (prior.1 _ e).elim
    · rwa [prior.2 _ _ _ e ab,ga,gb]
    rwa [prior.2 _ _ _ e ac,ga,gc]
  let free (v : V) := univ.filter fun u => u ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image g ∧ A v u
  have thin (u v) (hu : u∈tall A k) (edge : A x u)
      (perm : ({x,y,z} : Finset V) = {x,u,v}) : k-3 ≤ (free u).card := by
    have sub : univ.filter (A u) ⊆ insert v (free u) := by
      intro w hw
      have e := (mem_filter.mp hw).2
      by_cases h : w=v
      · exact mem_insert.mpr (.inl h)
      refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_,e⟩)
      rw [used,perm]
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact ori _ _ edge e
      · exact ori _ _ e e
      exact h rfl
    have := (mem_filter.mp hu).2
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  have yy : k-3 ≤ (free y).card := thin y z hy xy rfl
  have zz : k-3 ≤ (free z).card := by
    by_cases hz : z∈tall A k
    · exact thin z y hz xz (by ext;simp [or_comm])
    refine (extra.resolve_left hz).trans (card_le_card ?_)
    intro w hw
    obtain ⟨off,e⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_univ _,?_,e⟩
    rw [used]
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact mem_compl.mp off hx
    · exact mem_compl.mp off hy
    exact ori _ _ e e
  have xx : k-4 ≤ (free x).card := by
    have sub : univ.filter (A x) ⊆ insert y (insert z (free x)) := by
      intro v hv
      have e := (mem_filter.mp hv).2
      by_cases h : v=y
      · exact mem_insert.mpr (.inl h)
      by_cases h' : v=z
      · exact mem_insert_of_mem (mem_insert.mpr (.inl h'))
      refine mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_,e⟩))
      rw [used]
      have ne : v≠x := by rintro rfl;exact ori _ _ e e
      simp [h,h',ne]
    have := (mem_filter.mp hx).2
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := card_insert_le z (free x)
    omega
  have size : Fintype.card (Leaves T) = k-3 := by
    unfold Leaves
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,← core]
    simp [eab,eac,bc]
  refine ⟨g,inj,arcs,?_⟩
  intro L
  have enough (j : Leaves T) (hj : j∈L) (i) (e : T.Adj i j.val) :
      (free (g i)).card ≤ (L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g)).card := by
    apply card_le_card
    intro u hu
    obtain ⟨mem,off,ed⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem,off,fun d h => by
      rw [prior.2 _ _ _ h e];exact ed⟩⟩
  have cap : L.card ≤ k-3 := (card_le_univ L).trans_eq size
  by_cases full : L.card = k-3
  · have all : L=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];exact size.trans_le full.symm.le)
    obtain ⟨_,j,e⟩ := mem_filter.mp ib
    have leaf : j∉OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
      intro hj
      rcases splitC j hj with rfl|rfl|rfl
      · exact prior.1 _ e
      · exact tree.1 _ _ e e
      exact eab (prior.2 _ _ _ ac e)
    have h := enough ⟨j,mem_compl.mpr leaf⟩ (by rw [all];simp) b e
    rw [gb] at h
    omega
  by_cases live : L.Nonempty
  · obtain ⟨j,hj⟩ := live
    have ne : j.val ≠ a := fun he => mem_compl.mp j.property (he.symm ▸ ia)
    obtain ⟨i,_,e⟩ := (root j.val).cases_tail.resolve_left ne
    have h := enough j hj i e
    rcases splitC i (mem_filter.mpr ⟨mem_univ _,j.val,e⟩) with rfl|rfl|rfl
    · rw [ga] at h;omega
    · rw [gb] at h;omega
    rw [gc] at h;omega
  simp [not_nonempty_iff_eq_empty.mp live]
end OutwardCuts
