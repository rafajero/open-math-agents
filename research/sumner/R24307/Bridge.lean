import Weighted
import OrderedPacking
open Finset
namespace SumnerLowDegree.Bridge
open Degrees

theorem threshold (N t D h B C : ℕ)
    (big : 4*N*t+t*t < 2*N*(N-1))
    (size : N ≤ D) (outside : C ≤ (2*N-D)*D) (sub : D ≤ 2*N)
    (balance : 2*(B+C)+2*N=2*N*(2*N))
    (poor : 2*B + 2*(D-h)*(D-N) + h*h ≤ D*D-D+2*D*t+h)
    (few : h ≤ D) : False := by
  have dh := Nat.sub_add_cancel size
  have a := Nat.sub_add_cancel sub
  have b := Nat.sub_add_cancel few
  have p : 0 < N := by
    by_contra! z
    have hh : N=0 := by omega
    simp [hh] at big
  have u := Nat.sub_add_cancel p
  have k : D*D-D ≤ D*D := Nat.sub_le _ _
  have dd : D*D-D+D=D*D := Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left D (show 1 ≤ D by omega))
  have square : 4*(D-N)*t ≤ 4*((D-N)*(D-N))+t*t := by
    by_cases r : 2*(D-N) ≤ t
    · have := Nat.mul_le_mul_right (t-2*(D-N)) r
      have e := Nat.sub_add_cancel r
      have g := congrArg (fun x => x*t) e
      have f := congrArg (fun x => x*(D-N)) e
      grind
    · have := Nat.mul_le_mul_right (2*(D-N)-t) (show t ≤ 2*(D-N) by omega)
      have e := Nat.sub_add_cancel (show t ≤ 2*(D-N) by omega)
      have g := congrArg (fun x => x*t) e
      have f := congrArg (fun x => x*(D-N)) e
      grind
  have integer : 2*h*(D-N)+h ≤ h*h+(D-N)*(D-N)+(D-N) := by
    by_cases r : h ≤ D-N
    · have := Nat.mul_le_mul_right (D-N-h) r
      have e := Nat.sub_add_cancel r
      have g := congrArg (fun x => x*h) e
      have f := congrArg (fun x => x*(D-N)) e
      grind
    · have r' : D-N+1 ≤ h := by omega
      have := Nat.mul_le_mul_right (h-(D-N)) r'
      have e := Nat.sub_add_cancel (show D-N ≤ h by omega)
      have g := congrArg (fun x => x*h) e
      have f := congrArg (fun x => x*(D-N)) e
      grind
  have h1 := congrArg (fun x => x*N) u
  have h2 := congrArg (fun x => x*D) a
  have h3 := congrArg (fun x => x*(D-N)) b
  have h4 := congrArg (fun x => x*D) dh
  have h5 := congrArg (fun x => x*N) dh
  have h6 := congrArg (fun x => x*t) dh
  have h7 := congrArg (fun x => x*(D-N)) dh
  grind

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem rich (T : Tour R) (S : Finset V) (N t : ℕ)
    (sz : S.card=2*N) (big : 4*N*t+t*t < 2*N*(N-1)) :
    ∃ y ∈ S, N ≤ (out R S y).card ∧ ∃ r ∈ out R S y, t < (out R S r).card ∧
      t+N < (out R S r \ out R S y).card + (out R S y).card := by
  have pos : 0 < N := by
    by_contra! z
    have hh : N=0 := by omega
    simp [hh] at big
  obtain ⟨y,hy,top⟩ := exists_max_image S (fun x => (out R S x).card) (card_pos.mp (by omega))
  let W := out R S y
  have ws : W ⊆ S := filter_subset _ _
  have D : N ≤ W.card := by
    have h : S ⊆ S.filter (fun x => (out R S x).card ≤ W.card) :=
      fun x hx => mem_filter.mpr ⟨hx,top x hx⟩
    have := (card_le_card h).trans (Terminal.low R T S W.card)
    omega
  refine ⟨y,hy,D,?_⟩
  by_contra! bad
  let E := W.filter fun x => (out R S x).card ≤ t
  have ew : E ⊆ W := filter_subset _ _
  have poor : (∑ x ∈ E, ((out R S x).card + (out R E x).card)) ≤
      ∑ x ∈ E, (t + (out R W x).card) := by
    apply sum_le_sum
    intro x hx
    exact Nat.add_le_add (mem_filter.mp hx).2 (card_le_card (filter_subset_filter _ ew))
  have rest : (∑ x ∈ W \ E, ((out R S x).card + (W.card-N))) ≤
      ∑ x ∈ W \ E, (t + (out R W x).card) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨xw,ne⟩ := mem_sdiff.mp hx
    have good : t < (out R S x).card := lt_of_not_ge fun a => ne (mem_filter.mpr ⟨xw,a⟩)
    have k : (out R S x \ W).card + W.card ≤ t+N := bad x xw good
    have i : out R S x ∩ W ⊆ out R W x := by
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨b,(mem_filter.mp a).2⟩
    have := card_le_card i
    have j := card_sdiff_add_card_inter (out R S x) W
    omega
  have combine := Nat.add_le_add rest poor
  rw [sum_sdiff ew,sum_add_distrib,sum_add_distrib (s:=E),sum_const,smul_eq_mul,
      card_sdiff_of_subset ew,sum_add_distrib (s:=W),sum_const,smul_eq_mul] at combine
  have tw := Weighted.total R T W
  have te := Weighted.total R T E
  have sw := sum_sdiff (f:=fun x => (out R S x).card) ew
  have cap : (∑ x ∈ S \ W, (out R S x).card) ≤ (2*N-W.card)*W.card := by
    rw [← sz,← card_sdiff_of_subset ws]
    exact sum_le_card_nsmul _ _ _ fun x hx => top x (mem_sdiff.mp hx).1
  have total := Weighted.total R T S
  rw [← sum_sdiff ws,add_comm (∑ x ∈ S \ W, (out R S x).card),sz] at total
  apply threshold _ _ _ E.card _ _ big D cap (by rw [← sz]; exact card_le_card ws) total _ (card_le_card ew)
  rw [Nat.mul_comm 2 (W.card-E.card),Nat.mul_assoc]
  have a : 2*(W.card-E.card)*(W.card-N) = 2*((W.card-E.card)*(W.card-N)) := Nat.mul_assoc _ _ _
  have b : 2*W.card*t = 2*(W.card*t) := Nat.mul_assoc _ _ _
  grind

theorem split_pools {A B : Finset V} {a b : ℕ} (pa : a ≤ A.card) (pb : b ≤ B.card)
    (joint : a+b ≤ (A ∪ B).card) : ∃ U ⊆ A, ∃ Z ⊆ B, U.card=a ∧ Z.card=b ∧ Disjoint U Z := by
  by_cases big : a ≤ (A \ B).card
  · obtain ⟨U,h,c⟩ := exists_subset_card_eq big
    obtain ⟨Z,g,d⟩ := exists_subset_card_eq pb
    exact ⟨U,h.trans sdiff_subset,Z,g,c,d,sdiff_disjoint.mono h g⟩
  obtain ⟨U,k,h,c⟩ := exists_subsuperset_card_eq (show A \ B ⊆ A from sdiff_subset)
    (by omega : (A \ B).card ≤ a) pa
  have eq : U ∪ B = A ∪ B := by
    refine Subset.antisymm (union_subset_union h (Subset.refl _)) ?_
    intro x hx
    by_cases xb : x ∈ B
    · exact mem_union_right _ xb
    exact mem_union_left _ (k (mem_sdiff.mpr ⟨(mem_union.mp hx).resolve_right xb,xb⟩))
  have room : b ≤ (B \ U).card := by
    have union := card_union_add_card_inter U B
    have diff := card_sdiff_add_card_inter B U
    rw [eq,inter_comm U B] at union
    omega
  obtain ⟨Z,g,d⟩ := exists_subset_card_eq room
  exact ⟨U,h,Z,g.trans sdiff_subset,c,d,disjoint_sdiff.mono_right g⟩

theorem pools (T : Tour R) (S : Finset V) (N t : ℕ)
    (sz : S.card=2*N) (big : 4*N*t+t*t < 2*N*(N-1)) :
    ∃ y ∈ S, ∃ r ∈ out R S y, ∃ U ⊆ (out R S y).erase r, ∃ Z ⊆ out R S r,
      U.card=N-1 ∧ Z.card=t+1 ∧ Disjoint U Z := by
  obtain ⟨y,hy,p,r,hr,g,j⟩ := rich R T S N t sz big
  have pos : 0 < N := by
    by_contra! z
    have hh : N=0 := by omega
    simp [hh] at big
  have e := card_erase_of_mem hr
  have c : (out R S r \ out R S y) ⊆ out R S r \ (out R S y).erase r :=
    sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _)
  have u := card_le_card c
  have i := card_sdiff_add_card_inter (out R S r) ((out R S y).erase r)
  have v := card_union_add_card_inter ((out R S y).erase r) (out R S r)
  rw [inter_comm] at v
  have b := card_pos.mpr (show (out R S y).Nonempty from ⟨r,hr⟩)
  exact ⟨y,hy,r,hr,split_pools (by omega) (by omega) (by omega)⟩

#print axioms threshold
#print axioms rich
#print axioms split_pools
#print axioms pools
end SumnerLowDegree.Bridge
