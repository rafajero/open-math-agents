import TwoFees
namespace BurrP1.Twin.Seven
open Finset JointEdge BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ v w, A v w → ¬ A w v) {m r s i j a b : ℕ}

include ori in
omit [Fintype V] in
theorem peel (S : Finset V) (hr : 5 ≤ r) (hb : r ≤ 2*b+3) (large : r+4 < S.card) :
    ∃ y ∈ S, ∃ P ⊆ S.erase y, P.card=r ∧ ∀ U ⊆ P, U.Nonempty →
      ∃ z ∈ U, (inc A U z).card + (if A y z then 1 else 0) ≤ b := by
  obtain ⟨T,st,sz⟩ := exists_subset_card_eq (show r+5 ≤ S.card by omega)
  obtain ⟨z,hz,small⟩ : ∃ z ∈ T, (inc A T z).card ≤ b+3 := by
    by_contra! no
    have l : ∑ _z ∈ T, (b+4) ≤ ∑ z ∈ T, (inc A T z).card := sum_le_sum no
    rw [sum_const,smul_eq_mul] at l
    have w := (Nat.mul_le_mul_left 2 l).trans (directedSum A ori T)
    rw [Nat.mul_left_comm] at w
    have := Nat.le_of_mul_le_mul_left w (by omega)
    omega
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (Nat.sub_le (inc A T z).card b)
  let H := T.erase z \ D
  have hc : r ≤ H.card-1 := by
    have := card_erase_add_one hz
    have := card_sdiff_add_card_inter (T.erase z) D
    have := card_le_card (show T.erase z ∩ D ⊆ D from inter_subset_right)
    unfold H;omega
  have sub : H ⊆ T.erase z := sdiff_subset
  obtain ⟨y,hy,P,ps,pc,few⟩ := pivot A ori H (r:=r-1) (by omega) (by omega)
  have pt : P ⊆ H := ps.trans (erase_subset _ _)
  have zy := (mem_erase.mp (sub hy)).1.symm
  have zp : z ∉ P := fun h => (mem_erase.mp (sub (pt h))).1 rfl
  refine ⟨y,st (mem_erase.mp (sub hy)).2,insert z P,?_,?_,?_⟩
  · apply insert_subset
    · exact mem_erase.mpr ⟨zy,st hz⟩
    exact ps.trans (erase_subset_erase _ (sub.trans ((erase_subset _ _).trans st)))
  · rw [card_insert_of_notMem zp];omega
  intro U pu ne
  by_cases zu : z ∈ U
  · refine ⟨z,zu,?_⟩
    have cv : inc A U z ⊆ (inc A T z \ D).erase y := by
      intro v hv
      obtain ⟨vu,vz⟩ := mem_filter.mp hv
      have vp := (mem_insert.mp (pu vu)).resolve_left (by rintro rfl;exact ori _ _ vz vz)
      exact mem_erase.mpr ⟨(mem_erase.mp (ps vp)).1,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨(mem_erase.mp (sub (pt vp))).2,vz⟩,(mem_sdiff.mp (pt vp)).2⟩⟩
    have := card_sdiff_add_card_eq_card ds
    have := card_le_card cv
    split
    · rename_i e
      have := card_erase_add_one (show y ∈ inc A T z \ D from mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨(mem_erase.mp (sub hy)).2,e⟩,(mem_sdiff.mp hy).2⟩)
      omega
    have := card_le_card (erase_subset y (inc A T z \ D));omega
  have up' : U ⊆ P := by
    intro v hv;exact (mem_insert.mp (pu hv)).resolve_left (by rintro rfl;contradiction)
  have lim : (out A U y).card ≤ (out A P y).card := card_le_card (filter_subset_filter _ up')
  exact roomAt A ori U ne y (r:=r-1) (by rw [← pc];exact card_le_card up') (by omega) (by omega)

include ori in
theorem mixed {P W : Finset V} (y : V) (pos : 0 < b) (hb : P.card ≤ 2*b+3)
    (wc : W.card ≤ 2) (lo : ∀ z ∈ P, m < (inc A univ z).card+P.card)
    (good : ∀ z ∈ P, z ∉ W → m+2 < (inc A univ z).card+P.card) :
    OK A m b y P := by
  intro U sub ne
  by_contra! no
  have cost : ∑ _z ∈ U, (b+2) ≤ ∑ z ∈ U, ((inc A U z).card + (if z ∈ W then 2 else 0)) := by
    apply sum_le_sum;intro z hz
    have := no z hz
    have := lo z (sub hz)
    by_cases h : z ∈ W
    · rw [if_pos h];split at * <;> omega
    have := good z (sub hz) h
    rw [if_neg h];split at * <;> omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at cost
  have tot := directedSum A ori U
  have up' := card_le_card sub
  have n := card_pos.mpr ne
  let C := U.filter (· ∈ W)
  have c : C.card ≤ 2 := le_trans (card_le_card (show C ⊆ W from fun _ h => (mem_filter.mp h).2)) wc
  have cu : C.card ≤ U.card := card_le_card (filter_subset _ _)
  change _ ≤ _ + C.card*2 at cost
  have key (d : ℕ) (h : U.card-1+d ≤ 2*(b+2)) : U.card*d ≤ 4*C.card := by
    have l := Nat.mul_le_mul_left U.card h
    rw [Nat.mul_add,Nat.mul_left_comm] at l
    omega
  by_cases a : U.card ≤ 2
  · have := key 5 (by omega);omega
  by_cases a : U.card ≤ 4
  · have := key 3 (by omega);omega
  have := key 2 (by omega);omega

#print axioms peel
#print axioms mixed
end BurrP1.Twin.Seven
