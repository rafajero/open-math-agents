import BOEPaint
/- BO. A minimal obstruction to extending a partial colouring yields
   degree bounds. With one more unit on the rank demand the only possible
   obstruction is a regular oriented subgraph. -/
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t b d m n : ℕ}

include ori in
theorem obstruction (Z G : Finset V) (p : V → Fin n)
    (good : Proper A G p) (bad : ¬ Density.colours A Z n) :
    ∃ U ⊆ Z \ G, U.Nonempty ∧ ∀ x ∈ U, n ≤
      (inc A U x).card+(out A U x).card+((Near A G x).image p).card := by
  let ok (U : Finset V) := ∃ h : V → Fin n, (∀ v ∈ G, h v=p v) ∧ Proper A (U ∪ G) h
  let S := (Z \ G).powerset.filter (fun U => ¬ok U)
  have s : Z \ G ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    rintro ⟨h,_,ph⟩
    have inZ (x) (hx : x ∈ Z) : x ∈ Z \ G ∪ G := by by_cases a : x∈G <;> simp [a,hx]
    apply bad
    refine ⟨h,fun x hx y hy e => ph _ (inZ x hx) _ (inZ y hy) ?_⟩
    exact (fromRel_adj _ _ _).mpr ⟨by rintro rfl;exact ori _ _ e e,.inl e⟩
  obtain ⟨U,hU,low⟩ := S.exists_min_image Finset.card ⟨_,s⟩
  obtain ⟨sub,no⟩ := mem_filter.mp hU
  have su := mem_powerset.mp sub
  have ne : U.Nonempty := by
    by_contra! empty
    exact no ⟨p,fun _ _ => rfl,by simpa [show U = ∅ by simpa using empty] using good⟩
  refine ⟨U,su,ne,fun x hx => ?_⟩
  have off := (mem_sdiff.mp (su hx)).2
  have less : ok (U.erase x) := by
    by_contra wrong
    exact (card_erase_lt_of_mem hx).not_ge
      (low _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans su),wrong⟩))
  obtain ⟨h,fix,ph⟩ := less
  let C := (Near A U x).image h ∪ (Near A G x).image p
  have cover : univ ⊆ C := by
    intro i _
    by_contra hi
    have miss (y : V) (hy : y ∈ U ∪ G) (e : (fromRel A).Adj x y) : i ≠ h y := by
      rintro rfl
      apply hi
      rcases mem_union.mp hy with yu|yg
      · exact mem_union_left _ (mem_image_of_mem h (close A yu e))
      rw [fix _ yg]
      exact mem_union_right _ (mem_image_of_mem p (close A yg e))
    have keep (y) (hy : y ∈ U ∪ G) (yx : y ≠ x) : y ∈ U.erase x ∪ G :=
      mem_union.mpr ((mem_union.mp hy).imp_left fun h => mem_erase.mpr ⟨yx,h⟩)
    apply no
    refine ⟨fun y => if y=x then i else h y,?_,?_⟩
    · intro y yg
      dsimp only
      rw [if_neg (show y ≠ x by rintro rfl;exact off yg),fix _ yg]
    intro y hy z hz e
    dsimp only
    split_ifs with yx zx zx
    · subst y;subst z;exact ((fromRel A).irrefl e).elim
    · subst y;exact miss z hz e
    · subst z;exact (miss y hy e.symm).symm
    exact ph _ (keep _ hy yx) _ (keep _ hz zx) e
  have lim := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at lim
  exact lim.trans (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _)

#print axioms obstruction

omit [Fintype V] [DecidableEq V] in
theorem balance (U : Finset V) (D : ℕ)
    (cost : ∀ x ∈ U, D ≤ (inc A U x).card ∧ (out A U x).card ≤ D) :
    ∀ x ∈ U, D ≤ (inc A U x).card ∧ D ≤ (out A U x).card := by
  have swap : ∑ x ∈ U, (inc A U x).card = ∑ x ∈ U, (out A U x).card := by
    simp only [inc,out,card_filter]
    exact sum_comm
  intro x hx
  refine ⟨(cost x hx).1,?_⟩
  by_contra! low
  have lt : ∑ x ∈ U, (out A U x).card < ∑ x ∈ U, (inc A U x).card := by
    apply sum_lt_sum
    · exact fun y hy => (cost y hy).2.trans (cost y hy).1
    exact ⟨x,hx,low.trans_le (cost x hx).1⟩
  exact lt.ne swap.symm

set_option maxHeartbeats 1600000 in
include ori in
theorem tight (Z F : Finset V) (hc : 0<c) (ht : 0<t)
    (sz : m+2=c+t+d+b)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+d+c-1 ∧
      (out A univ x).card ≤ b+d+c-1 + (t-1)/2)
    (bad : ¬ Density.colours A Z (2*m+1))
    {n : ℕ} (pal : Density.colours A F n) (short : c-1+n≤2*m+1) :
    SpinePath A (Z \ F) (load A F) (allowance t+1) c ∨
    ∃ U : Finset V, U.Nonempty ∧ ∀ x ∈ U,
      b+d+c-1 ≤ (inc A U x).card ∧ b+d+c-1 ≤ (out A U x).card := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨f,p,hf,pp,eq⟩ := combine A Z F (load A F) hc (m:=m) short pal no
  let G := Mark f ∪ F
  obtain ⟨U,su,ne,lim⟩ := obstruction A ori Z G p pp bad
  have rest {x} (h : x ∈ U) : x ∈ Z \ F ∧ f x=0 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (su h)
    have nz : ¬0 < f x := fun a => v (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    exact ⟨mem_sdiff.mpr ⟨u,fun a => v (mem_union_right _ a)⟩,by omega⟩
  refine ⟨U,ne,balance A U _ ?_⟩
  intro x hx
  obtain ⟨u,zero⟩ := rest hx
  obtain ⟨localOut,totalOut⟩ := thin x (mem_sdiff.mp u).2
  refine ⟨?_,le_trans (card_le_card ?_) localOut⟩
  · let extra := (Mark f).filter fun y => A y x
    have low := start A _ _ _ hf u zero
    have fee : (extra.image p).card ≤ allowance t-load A F x := by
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
    unfold allowance load at fee low
    omega
  intro y hy
  obtain ⟨mem,a⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,(mem_sdiff.mp (rest mem).1).2⟩

#print axioms balance
#print axioms tight
end BurrP1.Twin.Spine.Multi
