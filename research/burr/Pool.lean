import WideBound
namespace BurrP1.Twin.Ten
open Finset JointEdge BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ v w, A v w → ¬ A w v) {m r s i j a b : ℕ}

/- L10. An induction over the excess, valid even at b=0. -/
include ori in
omit [Fintype V] in
theorem pool (c : ℕ) (S : Finset V) (hb : r ≤ 2*b+c) (large : 2*b+2^c ≤ S.card) :
    ∃ y ∈ S, ∃ P ⊆ S.erase y, P.card=r ∧ ∀ U ⊆ P, U.Nonempty →
      ∃ z ∈ U, (inc A U z).card + (if A y z then 1 else 0) ≤ b := by
  induction c generalizing S r with
  | zero =>
    rw [pow_zero] at large
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
    have := card_erase_add_one hy
    obtain ⟨P,sub,pc⟩ := exists_subset_card_eq (show r ≤ (S.erase y).card by omega)
    refine ⟨y,hy,P,sub,pc,?_⟩
    intro U pu ne
    by_contra! no
    have l : ∑ _z ∈ U, b ≤ ∑ z ∈ U, (inc A U z).card := by
      apply sum_le_sum
      intro z hz
      have := no z hz
      split at this <;> omega
    rw [sum_const,smul_eq_mul] at l
    have w := (Nat.mul_le_mul_left 2 l).trans (directedSum A ori U)
    rw [Nat.mul_left_comm] at w
    have := Nat.le_of_mul_le_mul_left w (card_pos.mpr ne)
    have := card_le_card pu
    have := card_pos.mpr ne
    omega
  | succ c ih =>
    rw [pow_succ] at large
    have pos : 0 < 2^c := Nat.two_pow_pos _
    by_cases zero : r=0
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨y,hy,∅,empty_subset _,by simp [zero],fun U hu ne =>
        (not_nonempty_empty (ne.mono hu)).elim⟩
    obtain ⟨T,st,sz⟩ := exists_subset_card_eq large
    obtain ⟨z,hz,small⟩ : ∃ z ∈ T, (inc A T z).card < b+2^c := by
      by_contra! no
      have l : ∑ _z ∈ T, (b+2^c) ≤ ∑ z ∈ T, (inc A T z).card := sum_le_sum no
      rw [sum_const,smul_eq_mul] at l
      have w := (Nat.mul_le_mul_left 2 l).trans (directedSum A ori T)
      rw [Nat.mul_left_comm] at w
      have := Nat.le_of_mul_le_mul_left w (by omega)
      omega
    obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (Nat.sub_le (inc A T z).card b)
    let H := T.erase z \ D
    have hc : 2*b+2^c ≤ H.card := by
      have := card_erase_add_one hz
      have := card_sdiff_add_card_inter (T.erase z) D
      have := card_le_card (show T.erase z ∩ D ⊆ D from inter_subset_right)
      unfold H;omega
    have sub : H ⊆ T.erase z := sdiff_subset
    obtain ⟨y,hy,P,ps,pc,few⟩ := ih H (r:=r-1) (by omega) hc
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
    exact few U up' ne
  
include ori in
theorem blend {P W : Finset V} (c : ℕ) (y : V) (hb : P.card ≤ 2*b+c)
    (wc : W.card ≤ b) (lo : ∀ z ∈ P, m < (inc A univ z).card+P.card)
    (good : ∀ z ∈ P, z ∉ W → m+c < (inc A univ z).card+P.card) :
    OK A m b y P := by
  intro U sub ne
  by_contra! no
  have cost : ∑ _z ∈ U, (b+c) ≤ ∑ z ∈ U, ((inc A U z).card + (if z ∈ W then c else 0)) := by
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
  have cc : C.card ≤ b := le_trans (card_le_card (show C ⊆ W from fun _ h => (mem_filter.mp h).2)) wc
  have cu : C.card ≤ U.card := card_le_card (filter_subset _ _)
  change _ ≤ _ + C.card*c at cost
  have key (d : ℕ) (h : U.card-1+d ≤ 2*(b+c)) : U.card*d ≤ 2*(C.card*c) := by
    have l := Nat.mul_le_mul_left U.card h
    rw [Nat.mul_add,Nat.mul_left_comm] at l
    omega
  by_cases a : U.card ≤ 2*b
  · have v := key (2*c+1) (by omega)
    rw [Nat.mul_add,Nat.mul_left_comm U.card 2] at v
    have := Nat.mul_le_mul_right c cu;omega
  have v := key (c+1) (by omega)
  rw [Nat.mul_add] at v
  have l := Nat.mul_le_mul_right c (by omega : 2*C.card ≤ U.card)
  rw [Nat.mul_assoc] at l
  omega

#print axioms pool
#print axioms blend
end BurrP1.Twin.Ten
