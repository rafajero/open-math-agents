import BOEFour
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t b m : ℕ}

/-- The initial vertex of the shorter path can still receive a direct leaf
    after the active parents and all their private leaves have been placed. -/
def Ready (F : Finset V) (b : ℕ) (a : Fin t → Fin c) (hc : 0<c) : Prop :=
  ∃ (p : Fin c → V) (g : Fin t → V), Function.Injective p ∧ Function.Injective g ∧
    (∀ i z, p i ≠ g z) ∧ (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
    (∀ z, A (g z) (p (a z))) ∧ (∀ z, g z ∈ F) ∧
      t+b+1 ≤ (inc A univ (p ⟨0,hc⟩) \ univ.image p).card

set_option maxHeartbeats 1600000 in
include ori in
theorem rankBudget (Z F : Finset V) {D E j : ℕ} (hc : 0<c)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ D ∧ (out A univ x).card ≤ E)
    (bad : ¬ Density.colours A Z (2*m+1))
    {n : ℕ} (pal : Density.colours A F n) (short : c-1+n≤2*m+1) :
    SpinePath A (Z \ F) (load A F) j c ∨
    ∃ U ⊆ Z \ F, U.Nonempty ∧ ∀ x ∈ U,
      2*m+2 ≤ (inc A U x).card + E + j ∧ (out A U x).card ≤ D := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨f,p,hf,pp,eq⟩ := combine A Z F (load A F) hc (m:=m) short pal no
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
  refine ⟨?_,le_trans (card_le_card ?_) localOut⟩
  · let extra := (Mark f).filter fun y => A y x
    have low := start A _ _ _ hf u zero
    have fee : (extra.image p).card ≤ j-1-load A F x := by
      apply smallImage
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

include ori in
theorem latePath (Z F : Finset V) (hc : 0<c) (ht : 0<t) (sz : m+2=c+t+b+1)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+c-1 ∧
      (out A univ x).card ≤ b+c-1+(t-1)/2)
    (bad : ¬ Density.colours A Z (2*m+1))
    {n : ℕ} (pal : Density.colours A F n) (short : c-1+n≤2*m+1) :
    SpinePath A (Z \ F) (load A F) (allowance t+2) c := by
  rcases rankBudget A ori Z F hc (j:=allowance t+2) thin bad pal short with yes|⟨U,_,ne,deg⟩
  · exact yes
  obtain ⟨x,hx⟩ := ne
  have both := balance A U (b+c) (fun y hy => by
    obtain ⟨e,v⟩ := deg y hy
    unfold allowance at e
    constructor <;> omega) x hx
  have := (deg x hx).2
  omega

include ori in
theorem prepare (Z F : Finset V) (a : Fin t → Fin c) (hc : 0<c) (ai : Function.Injective a)
    {j : ℕ} (pos : ∀ z,(a z).val < j) (sz : m+2=c+t+b+1)
    (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (path : SpinePath A (Z \ F) (load A F) j c) : Ready A F b a hc := by
  obtain ⟨p,pi,safe,e⟩ := path
  let L := fun z => inc A F (p (a z))
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,first⟩ := J.exists_min_image (fun w => (a w).val) ne
      have sub : J.image (Fin.val ∘ a) ⊆ Ico (a z).val j := by
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        exact mem_Ico.mpr ⟨first w hw,pos w⟩
      have := card_le_card sub
      rw [card_image_of_injective _ (Fin.val_injective.comp ai),Nat.card_Ico] at this
      have h : j ≤ (L z).card + (a z).val := (safe _).2
      exact (le_trans (show J.card ≤ (L z).card by omega) (card_le_card
        (fun _ k => mem_biUnion.mpr ⟨z,hz,k⟩)))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have mem (z) : g z ∈ F := (mem_filter.mp (gl z)).1
  refine ⟨p,g,pi,gi,?_,e,fun z => (mem_filter.mp (gl z)).2,mem,?_⟩
  · intro i z eq
    exact (mem_sdiff.mp (safe i).1).2 (eq.symm ▸ mem z)
  have := outside A ori univ p ⟨0,hc⟩
  have := high _ (safe ⟨0,hc⟩).1
  omega

include ori in
theorem late (Z F : Finset V) (a : Fin t → Fin c) (hc : 0<c) (ht : 0<t)
    (ai : Function.Injective a) (pos : ∀ z,(a z).val < allowance t+2)
    (sz : m+2=c+t+b+1)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+c-1 ∧
      (out A univ x).card ≤ b+c-1+(t-1)/2)
    (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (bad : ¬ Density.colours A Z (2*m+1))
    {n : ℕ} (pal : Density.colours A F n) (short : c-1+n≤2*m+1) : Ready A F b a hc :=
  prepare A ori Z F a hc ai pos sz high (latePath A ori Z F hc ht sz thin bad pal short)

#print axioms rankBudget
#print axioms latePath
#print axioms prepare
#print axioms late
end BurrP1.Twin.Spine.Multi
