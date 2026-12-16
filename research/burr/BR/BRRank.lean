import BOSix
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000
omit [DecidableRel A] in
theorem palette (Z F : Finset V) (h : V → ℕ)
    (hc : 0<c) (room : c-1+n ≤ r)
    (pal : Density.colours A F n) (no : ¬ SpinePath A (Z \ F) h j c) :
    ∃ f : V → ℕ, ∃ p : V → Fin (r),
      Maximal A (Z \ F) h j f ∧ Proper A (Mark f ∪ F) p ∧
      ∀ x ∈ Mark f, (p x).val+1=f x := by
  obtain ⟨g,good⟩ := pal
  obtain ⟨f,opt⟩ := best A _ _ _ hc no
  have bd (x) := bounded A _ _ _ hc no opt.1 x
  let p (x : V) : Fin (r) :=
    ⟨if 0 < f x then f x-1 else c-1+(g x).val,by
       have := bd x;have := (g x).isLt;split <;> omega⟩
  have ini (x) (a : x ∈ Mark f ∪ F) (zero : ¬0<f x) : x ∈ F :=
    (mem_union.mp a).resolve_left (fun u => zero (mem_filter.mp u).2)
  refine ⟨f,p,opt,?_,?_⟩
  · intro x hx y hy e eq
    have z := congrArg Fin.val eq
    have := bd x;have := bd y
    dsimp only [p] at z
    split_ifs at z with xp yp yp
    · exact apart A opt xp yp e (by omega)
    · omega
    · omega
    have xf := ini _ hx xp
    have yf := ini _ hy yp
    rcases ((fromRel_adj _ _ _).mp e).2 with a|a
    · exact good x xf y yf a (Fin.ext (by omega))
    exact good y yf x xf a (Fin.ext (by omega))
  intro x u
  have v := (mem_filter.mp u).2
  dsimp only [p];rw [if_pos v];omega

#print axioms palette

omit [Fintype V] [DecidableEq V] in
theorem little (p : V → Fin (r)) (U : Finset V) (n : ℕ)
    (low : ∀ v ∈ U, (p v).val < n) :
    (U.image p).card ≤ n := by
  have sub : (U.image p).image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (low _ hx)
  have h := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,card_range] at h
  exact h
#print axioms little
include ori in
theorem account (Z F : Finset V) {D E j : ℕ} (hc : 0<c)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ D ∧ (out A univ x).card ≤ E)
    (bad : ¬ Density.colours A Z (r))
    {n : ℕ} (pal : Density.colours A F n) (short : c-1+n≤r) :
    SpinePath A (Z \ F) (load A F) j c ∨
    ∃ U ⊆ Z \ F, U.Nonempty ∧ ∀ x ∈ U,
      r+1 ≤ (inc A U x).card + (out A univ x).card + j ∧ (out A U x).card ≤ D ∧ load A F x < j := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨f,p,hf,pp,eq⟩ := palette A Z F (load A F) hc (r:=r) short pal no
  let G := Mark f ∪ F
  obtain ⟨U,su,ne,lim⟩ := obstruction A ori Z G p pp bad
  have rest {x} (h : x ∈ U) : x ∈ Z \ F ∧ f x=0 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (su h)
    have nz : ¬0 < f x := fun a => v (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact ⟨mem_sdiff.mpr ⟨u,fun a => v (mem_union_right _ a)⟩,by omega⟩
  refine ⟨U,fun _ h => (rest h).1,ne,?_⟩
  intro x hx
  obtain ⟨u,zero⟩ := rest hx
  obtain ⟨localOut,totalOut⟩ := thin x (mem_sdiff.mp u).2
  refine ⟨?_,le_trans (card_le_card ?_) localOut,start A _ _ _ hf u zero⟩
  · let extra := (Mark f).filter fun y => A y x
    have low := start A _ _ _ hf u zero
    have fee : (extra.image p).card ≤ j-1-load A F x := by
      apply little
      intro y hy
      obtain ⟨v,a⟩ := mem_filter.mp hy
      have high := (mem_filter.mp v).2
      have ny : y ≠ x := by intro e;subst x;omega
      have := promote A _ _ _ hf a ny high u (.inl zero)
      have := eq y v
      omega
    have split : Near A G x ⊆ (out A G x ∪ inc A F x) ∪ extra := by
      intro y hy
      rcases mem_union.mp hy with e|e
      · obtain ⟨mem,a⟩ := mem_filter.mp e
        rcases mem_union.mp mem with mf|ff
        · exact mem_union_right _ (mem_filter.mpr ⟨mf,a⟩)
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ff,a⟩))
      exact mem_union_left _ (mem_union_left _ e)
    have colors : ((Near A G x).image p).card ≤ (out A G x).card+(inc A F x).card+
        (extra.image p).card := by
      have h := card_le_card (image_mono (f:=p) split)
      rw [image_union] at h
      exact h.trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _))
    have dis : Disjoint (out A U x) (out A G x) :=
      Finset.disjoint_left.mpr fun _ h v => (mem_sdiff.mp (su (mem_filter.mp h).1)).2
          (mem_filter.mp v).1
    have sub : out A U x ∪ out A G x ⊆ out A univ x :=
      union_subset (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
    have all := card_le_card sub
    rw [card_union_of_disjoint dis] at all
    have := lim x hx
    unfold load at fee low
    omega
  intro y hy
  obtain ⟨mem,a⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(mem_sdiff.mp (rest mem).1).2⟩

#print axioms account

end BurrP1.Twin.Spine.Multi.Seven
