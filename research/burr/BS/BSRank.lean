import BRStage
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b n : ℕ}
set_option maxHeartbeats 2400000

/-- A pair of available parents meets the entire demand at every position. -/
def credit (F : Finset V) (x : V) :=
  if 2 ≤ (inc A F x).card then 7 else (inc A F x).card

/-- The prefix avoids both the obstruction and the reserved set. -/
def Entry (Z F U : Finset V) (x : V) : Prop :=
  ∃ n, (n=5 ∨ n=6) ∧ (n=5 → 1 ≤ (inc A F x).card) ∧
    ∃ p : Fin n → V, Function.Injective p ∧
      (∀ i, p i ∈ Z \ F ∧ p i ∉ U ∧ 2 ≤ (inc A F (p i)).card) ∧
      (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧
      ∀ i,i.val+1=n → A (p i) x

omit [Fintype V] in
theorem extract (Z F U : Finset V) (f : V → ℕ) (ok : Valid A (Z \ F) (credit A F) 7 f)
    (off : ∀ z ∈ U, f z=0) (x y : V) (edge : A y x)
    (h : (inc A F x).card ≤ 1) (top : f y + (inc A F x).card = 6) :
    Entry A Z F U x := by
  obtain ⟨p,last,rk,walk⟩ := traceRank A _ _ _ ok (f y-1) y (by omega)
  refine ⟨f y,by omega,fun _ => by omega,fun i => p i.val,?_,?_,?_,?_⟩
  · intro i j eq
    have e : f (p i.val) = f (p j.val) := congrArg f eq
    rw [rk _ (by omega),rk _ (by omega)] at e
    exact Fin.ext (by omega)
  · intro i
    have r := rk i.val (by omega)
    obtain ⟨s,big,_⟩ := ok (p i.val) (by omega)
    refine ⟨s,fun mem => by have := off _ mem;dsimp only at this;omega,?_⟩
    dsimp only
    unfold credit at big
    split at big <;> omega
  · intro i j e
    dsimp only
    rw [← e];exact walk _ (by omega)
  intro i e
  dsimp only
  rw [show i.val=f y-1 by omega,last]
  exact edge

#print axioms extract

include ori in
theorem funded (Z F : Finset V) (a : Fin 2 → Fin c)
    (hc : 0<c) (ai : Function.Injective a) (pos : ∀ z,(a z).val < 7)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (path : SpinePath A (Z \ F) (credit A F) 7 c) : Ready A F b a hc := by
  obtain ⟨p,pi,safe,e⟩ := path
  let L := fun z => inc A F (p (a z))
  have hall (J : Finset (Fin 2)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,first⟩ := J.exists_min_image (fun w => (a w).val) ne
      have sub : J.image (Fin.val ∘ a) ⊆ Ico (a z).val 7 := by
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        exact mem_Ico.mpr ⟨first w hw,pos w⟩
      have := card_le_card sub
      rw [card_image_of_injective _ (Fin.val_injective.comp ai),Nat.card_Ico] at this
      have sz : J.card ≤ 2 := by simpa using card_le_univ J
      have h : 7 ≤ (if 2 ≤ (L z).card then 7 else (L z).card) + (a z).val := (safe _).2
      exact (le_trans (show J.card ≤ (L z).card by split at h <;> omega) (card_le_card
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

#print axioms funded

include ori in
theorem access (Z F : Finset V) (a : Fin 2 → Fin c)
    (hc : 0<c) (ai : Function.Injective a) (pos : ∀ z,(a z).val < 7)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (thin : ∀ x ∉ F, (out A univ x).card ≤ b+c-1)
    (bad : ¬ Density.colours A Z (2*(b+c-1)+5)) (pal : Density.colours A F (c+2*(2+b))) :
    Ready A F b a hc ∨ ∃ U ⊆ Z \ F, U.Nonempty ∧ ∀ x ∈ U,
      2*(b+c-1) ≤ (inc A U x).card + (out A univ x).card + 1 ∧
      ((inc A U x).card+1 = b+c-1 → Entry A Z F U x) := by
  by_cases path : SpinePath A (Z \ F) (credit A F) 7 c
  · exact .inl (funded A ori Z F a hc ai pos high path)
  right
  obtain ⟨f,p,hf,pp,eq⟩ := palette A Z F _ hc (r:=2*(b+c-1)+5) (by omega) pal path
  let G := Mark f ∪ F
  obtain ⟨U,su,ne,lim⟩ := obstruction A ori Z G p pp bad
  have rest {x} (h : x ∈ U) : x ∈ Z \ F ∧ f x=0 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (su h)
    have nz : ¬0 < f x := fun a => v (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact ⟨mem_sdiff.mpr ⟨u,fun a => v (mem_union_right _ a)⟩,by omega⟩
  refine ⟨U,fun _ h => (rest h).1,ne,?_⟩
  intro x hx
  obtain ⟨u,zero⟩ := rest hx
  have total := thin x (mem_sdiff.mp u).2
  let extra := (Mark f).filter fun y => A y x
  have low := start A _ _ _ hf u zero
  have h : (inc A F x).card ≤ 1 := by unfold credit at low;split at low <;> omega
  have fit (y) (hy : y ∈ extra) : f y + (inc A F x).card ≤ 6 := by
    obtain ⟨v,a⟩ := mem_filter.mp hy
    have high := (mem_filter.mp v).2
    have ny : y ≠ x := by intro e;subst x;omega
    have pay := promote A _ _ _ hf a ny high u (.inl zero)
    unfold credit at pay
    split at pay <;> omega
  have fee : (extra.image p).card ≤ 6-(inc A F x).card := by
    apply little
    intro y hy
    have := eq y (mem_filter.mp hy).1
    have := fit y hy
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
  refine ⟨by omega,?_⟩
  intro tight
  by_contra no
  have less : (extra.image p).card ≤ 5-(inc A F x).card := by
    apply little
    intro y hy
    have e := eq y (mem_filter.mp hy).1
    have w := fit y hy
    have neq : f y + (inc A F x).card ≠ 6 := fun k =>
      no (extract A Z F U f hf.1 (fun _ m => (rest m).2) x y (mem_filter.mp hy).2 h k)
    omega
  omega
#print axioms access

end BurrP1.Twin.Spine.Multi.Seven
