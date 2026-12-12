import Bridge
import FanReservoir
open Finset
namespace SumnerLowDegree.Bridge
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem screened (T : Tour R) (S : Finset V) (N h : ℕ)
    (sz : 2*N+2*h ≤ S.card) :
    ∃ L ⊆ S, L.card=2*N ∧ ∀ x ∈ L, h ≤ (inc R S x).card := by
  let B := S.filter fun v => (inc R S v).card < h
  have low : B.card ≤ 2*h := by
    by_cases p : 0 < h
    · exact le_of_lt (FanReservoir.low_score_card_lt_on (fun a b => R b a)
        (Reversal.reverseTour R T) S p)
    have emp : B=∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := (mem_filter.mp hx).2
      omega
    rw [emp,card_empty]
    omega
  have u : S.card ≤ (S \ B).card + B.card := card_le_card_sdiff_add_card
  obtain ⟨L,l,c⟩ := exists_subset_card_eq (show 2*N ≤ (S \ B).card by omega)
  refine ⟨L,l.trans sdiff_subset,c,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp (l hx)
  exact le_of_not_gt fun k => b (mem_filter.mpr ⟨a,k⟩)

theorem mixed_pools (T : Tour R) (S : Finset V) (N t i j h : ℕ)
    (sz : 2*N+2*h ≤ S.card) (hi : i+j ≤ h) (hj : j+1 ≤ h)
    (big : 4*N*t+t*t < 2*N*(N-1)) :
    ∃ y ∈ S, ∃ r ∈ out R S y, ∃ I ⊆ (inc R S y).erase r, ∃ J ⊆ (inc R S r).erase y,
    ∃ U ⊆ (out R S y).erase r, ∃ Z ⊆ (out R S r).erase y,
      I.card=i ∧ J.card=j ∧ N-1 ≤ U.card+j ∧ t+1 ≤ Z.card+i ∧
      Disjoint I J ∧ Disjoint U Z ∧ Disjoint (I ∪ J) (U ∪ Z) := by
  obtain ⟨L,ls,lc,high⟩ := screened R T S N h sz
  obtain ⟨y,hy,r,hr,A,ha,B,hb,a,b,d⟩ := pools R T L N t lc big
  obtain ⟨rl,yr⟩ := mem_filter.mp hr
  have ne : y ≠ r := by rintro rfl; exact T.1 _ yr
  have ry := (T.2 y r ne).mp yr
  have large := high r rl
  have sub : y ∈ inc R S r := mem_filter.mpr ⟨ls hy,yr⟩
  obtain ⟨J,jr,cj⟩ := exists_subset_card_eq
    (show j ≤ ((inc R S r).erase y).card by rw [card_erase_of_mem sub]; omega)
  have aux : (inc R S y).card ≤ (inc R S y \ J).card + J.card := card_le_card_sdiff_add_card
  have many := high y hy
  obtain ⟨I,iy,ci⟩ := exists_subset_card_eq (show i ≤ (inc R S y \ J).card by omega)
  have ua : A ⊆ (out R S y).erase r := ha.trans (erase_subset_erase _ (filter_subset_filter _ ls))
  have zb : B ⊆ (out R S r).erase y := by
    intro x hx
    obtain ⟨xl,rx⟩ := mem_filter.mp (hb hx)
    exact mem_erase.mpr ⟨by rintro rfl; exact ry rx,mem_filter.mpr ⟨ls xl,rx⟩⟩
  have ii : I ⊆ (inc R S y).erase r := by
    intro x hx
    obtain ⟨m,_⟩ := mem_sdiff.mp (iy hx)
    exact mem_erase.mpr ⟨by rintro rfl; exact ry (mem_filter.mp m).2,m⟩
  refine ⟨y,ls hy,r,mem_filter.mpr ⟨ls rl,yr⟩,I,ii,J,jr,A \ J,sdiff_subset.trans ua,
    B \ I,sdiff_subset.trans zb,ci,cj,?_,?_,sdiff_disjoint.mono_left iy,
    d.mono sdiff_subset sdiff_subset,?_⟩
  · rw [← a,← cj]; exact card_le_card_sdiff_add_card
  · rw [← b,← ci]; exact card_le_card_sdiff_add_card
  apply disjoint_left.mpr
  intro w hw hu
  rcases mem_union.mp hw with m|m <;> rcases mem_union.mp hu with k|k
  · have wy := (mem_filter.mp (mem_erase.mp (ii m)).2).2
    have yw := (mem_filter.mp (mem_erase.mp (ua (mem_sdiff.mp k).1)).2).2
    exact (T.2 w y (by rintro rfl; exact T.1 _ wy)).mp wy yw
  · exact (mem_sdiff.mp k).2 m
  · exact (mem_sdiff.mp k).2 m
  · have wr := (mem_filter.mp (mem_erase.mp (jr m)).2).2
    have rw' := (mem_filter.mp (mem_erase.mp (zb (mem_sdiff.mp k).1)).2).2
    exact (T.2 w r (by rintro rfl; exact T.1 _ wr)).mp wr rw'
#print axioms screened
#print axioms mixed_pools
end SumnerLowDegree.Bridge
