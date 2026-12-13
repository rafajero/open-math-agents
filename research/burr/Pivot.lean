import Border
/- Select a hub with few internal exits. Each small side requires
one less slot than the previous average-degree test. -/
namespace BurrP1.Twin.One
open Finset SimpleGraph JointEdge
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ v w, A v w → ¬ A w v) {m r s i j a b : ℕ}

omit [Fintype V] in
theorem takeAway (S T : Finset V) (h : r+T.card ≤ S.card) :
    ∃ P ⊆ S, P.card = r ∧ Disjoint P T := by
  have := card_sdiff_add_card_inter S T
  have := card_le_card (inter_subset_right (s₁:=S) (s₂:=T))
  obtain ⟨P,hp,sz⟩ := exists_subset_card_eq (show r ≤ (S \ T).card by omega)
  exact ⟨P,hp.trans sdiff_subset,sz,disjoint_left.mpr fun x hx => (mem_sdiff.mp (hp hx)).2⟩

omit [Fintype V] in
theorem cut (S : Finset V) (x : V) : S.card ≤ (S.erase x).card+1 := by
  by_cases h : x ∈ S
  · rw [card_erase_of_mem h];omega
  rw [erase_eq_of_notMem h];omega

include ori in
omit [Fintype V] in
theorem pivot (S : Finset V) (hr : 0 < r) (large : r+1 < S.card) :
    ∃ y ∈ S, ∃ P ⊆ S.erase y, P.card = r ∧ 2*(out A P y).card < r := by
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show r+2 ≤ S.card by omega)
  obtain ⟨y,hy,lim⟩ : ∃ y ∈ T, 2*(out A T y).card < T.card := by
    by_contra! no
    have pay : ∀ z ∈ T, (T.card+1)/2 ≤
        (T.filter (BurrP1.Batch.arc (⟨A⟩ : Digraph V) true z)).card := by
      intro z hz
      have := no z hz
      have a : (T.card+1)/2 ≤ (out A T z).card := by omega
      apply a.trans;apply card_le_card;intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
    have := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) true ori T
      (card_pos.mp (by omega)) pay
    omega
  have sz' := card_erase_add_one hy
  obtain ⟨z,hz,pref⟩ : ∃ z ∈ T.erase y, ((out A T y).Nonempty → z ∈ out A T y) := by
    by_cases ne : (out A T y).Nonempty
    · obtain ⟨z,hz⟩ := ne
      obtain ⟨zt,e⟩ := mem_filter.mp hz
      exact ⟨z,mem_erase.mpr ⟨by rintro rfl; exact ori _ _ e e,zt⟩,fun _ => hz⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T.erase y).card by omega)
    exact ⟨z,hz,fun h => (ne h).elim⟩
  have cv : out A ((T.erase y).erase z) y ⊆ (out A T y).erase z := by
    intro u hu
    obtain ⟨m,e⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_filter.mpr
      ⟨(mem_erase.mp (mem_erase.mp m).2).2,e⟩⟩
  refine ⟨y,sub hy,(T.erase y).erase z,(erase_subset _ _).trans (erase_subset_erase _ sub),?_,?_⟩
  · have := card_erase_add_one hz;omega
  have := card_le_card cv
  by_cases ne : (out A T y).Nonempty
  · have := card_erase_add_one (pref ne);omega
  rw [not_nonempty_iff_eq_empty.mp ne] at this;simp at this;rw [this,card_empty];omega

include ori in
omit [Fintype V] in
theorem directedSum (U : Finset V) :
    2 * ∑ z ∈ U, (inc A U z).card ≤ U.card*(U.card-1) := by
  have eq : ∑ z ∈ U, (out A U z).card = ∑ z ∈ U, (inc A U z).card := by
    simp only [out,inc,card_filter];exact sum_comm
  rw [two_mul,← eq,eq,← sum_add_distrib]
  have tot : ∑ z ∈ U, ((out A U z).card+(inc A U z).card) ≤ ∑ _z ∈ U, (U.card-1) := by
    apply sum_le_sum
    intro z hz
    have dis : Disjoint (out A U z) (inc A U z) := disjoint_left.mpr
      fun u a b => ori _ _ (mem_filter.mp a).2 (mem_filter.mp b).2
    have sub : out A U z ∪ inc A U z ⊆ U.erase z := by
      intro u hu
      rcases mem_union.mp hu with e|e
      · obtain ⟨h,v⟩ := mem_filter.mp e
        exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ v v,h⟩
      obtain ⟨h,v⟩ := mem_filter.mp e
      exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ v v,h⟩
    rw [← card_union_of_disjoint dis,← card_erase_of_mem hz]
    exact card_le_card sub
  rw [sum_add_distrib,eq,sum_const,smul_eq_mul] at tot
  rw [sum_add_distrib];exact tot

include ori in
omit [Fintype V] in
theorem roomAt (U : Finset V) (ne : U.Nonempty) (y : V) (cnt : U.card ≤ r)
    (hb : r ≤ 2*b+2) (few : 2*(out A U y).card < r) :
    ∃ z ∈ U, (inc A U z).card + (if A y z then 1 else 0) ≤ b := by
  by_contra! no
  have tot := directedSum A ori U
  have le : ∑ _z ∈ U, (b+1) ≤ ∑ z ∈ U, ((inc A U z).card + (if A y z then 1 else 0)) :=
    sum_le_sum fun z hz => no z hz
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at le
  change U.card*(b+1) ≤ (∑ z ∈ U, (inc A U z).card) + (out A U y).card at le
  have pos := card_pos.mpr ne
  have lim := card_le_card (show out A U y ⊆ U from filter_subset _ _)
  have key (n : ℕ) (small : U.card-1+n ≤ 2*(b+1)) : U.card*n ≤ 2*(out A U y).card := by
    have h := Nat.mul_le_mul_left U.card small
    rw [Nat.mul_add,Nat.mul_left_comm] at h
    omega
  by_cases e : U.card=r
  · have := key 1 (by omega);omega
  by_cases f : U.card+1=r
  · have := key 2 (by omega);omega
  have := key 3 (by omega);omega

def OK (m b : ℕ) (y : V) (P : Finset V) :=
  ∀ U ⊆ P, U.Nonempty → ∃ z ∈ U, m+1+(inc A U z).card+(if A y z then 1 else 0)
    ≤ (inc A univ z).card + b + P.card

def High (m : ℕ) (P : Finset V) := ∀ z ∈ P, m < (inc A univ z).card

include ori in
theorem strict {P : Finset V} (y : V) (hb : P.card ≤ 2*b+2)
    (h : ∀ z ∈ P, m+1 < (inc A univ z).card+P.card) : OK A m b y P := by
  intro U sub ne
  have pick : ∃ z ∈ U, (inc A U z).card ≤ b := by
    by_contra! no
    have l : ∑ _z ∈ U, (b+1) ≤ ∑ z ∈ U, (inc A U z).card := sum_le_sum no
    rw [sum_const,smul_eq_mul] at l
    have w := (Nat.mul_le_mul_left 2 l).trans (directedSum A ori U)
    rw [Nat.mul_left_comm] at w
    have := Nat.le_of_mul_le_mul_left w (card_pos.mpr ne)
    have := card_le_card sub
    omega
  obtain ⟨z,hz,lo⟩ := pick
  refine ⟨z,hz,?_⟩
  have := h z (sub hz)
  split <;> omega

omit [DecidableEq V] in
theorem up (Z : Finset V) (x : V) : (inc A Z x).card ≤ (inc A univ x).card :=
  card_le_card (filter_subset_filter _ (subset_univ _))

#print axioms pivot
#print axioms roomAt
#print axioms strict
end BurrP1.Twin.One
