import Protect
import Mixed
open Finset
namespace SumnerLowDegree.Bridge
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem compact (T : Tour R) (S P : Finset V) (k : ℕ)
    (avail : ∀ x ∈ P, k ≤ (inc R S x).card) :
    ∃ H ⊆ S, 2*H.card ≤ k*(k+1) ∧ ∀ x ∈ P, k ≤ (inc R (P ∪ H) x).card := by
  classical
  let E := P.filter fun x => (inc R P x).card < k
  have ep : E ⊆ P := filter_subset _ _
  have ex (x : V) : ∃ U : Finset V, U ⊆ S ∧ (x ∈ E →
      U ⊆ inc R S x \ P ∧ U.card + (inc R P x).card=k) := by
    by_cases h : x ∈ E
    · have d := avail x (mem_filter.mp h).1
      have c := (mem_filter.mp h).2
      have m : inc R S x ∩ P ⊆ inc R P x := fun v hv =>
        mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩
      have := card_le_card m
      have e := card_sdiff_add_card_inter (inc R S x) P
      obtain ⟨U,u,z⟩ := exists_subset_card_eq (show k-(inc R P x).card ≤ (inc R S x \ P).card by omega)
      exact ⟨U,u.trans (sdiff_subset.trans (filter_subset _ _)),fun _ => ⟨u,by omega⟩⟩
    exact ⟨∅,empty_subset _,fun m => (h m).elim⟩
  choose f sub high using ex
  refine ⟨E.biUnion f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,m⟩ := mem_biUnion.mp hx
    exact sub v m
  · have ub : (∑ x ∈ E, ((f x).card + (inc R E x).card)) ≤ E.card*k := by
      rw [← smul_eq_mul]
      apply sum_le_card_nsmul
      intro x hx
      have := (high x hx).2
      have c := card_le_card (show inc R E x ⊆ inc R P x from filter_subset_filter _ ep)
      omega
    rw [sum_add_distrib] at ub
    have tot : 2*(∑ x ∈ E, (inc R E x).card)+E.card=E.card*E.card :=
      Weighted.total (fun a b => R b a) (Reversal.reverseTour R T) E
    have le := card_biUnion_le (s:=E) (t:=f)
    by_cases a : E.card ≤ k
    · have := Nat.mul_le_mul_right (k-E.card) a
      have g := Nat.sub_add_cancel a
      have b := congrArg (fun x => x*k) g
      have c := congrArg (fun x => x*E.card) g
      grind
    · have a' : k+1 ≤ E.card := by omega
      have := Nat.mul_le_mul_right (E.card-k) a'
      have g := Nat.sub_add_cancel (show k ≤ E.card by omega)
      have b := congrArg (fun x => x*k) g
      have c := congrArg (fun x => x*E.card) g
      grind
  intro x hx
  by_cases h : k ≤ (inc R P x).card
  · exact h.trans (card_le_card (filter_subset_filter _ subset_union_left))
  have m : x ∈ E := mem_filter.mpr ⟨hx,not_le.mp h⟩
  obtain ⟨u,c⟩ := high x m
  have both : f x ∪ inc R P x ⊆ inc R (P ∪ E.biUnion f) x := by
    intro v hv
    rcases mem_union.mp hv with r|r
    · exact mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨x,m,r⟩),(mem_filter.mp (mem_sdiff.mp (u r)).1).2⟩
    exact (filter_subset_filter _ subset_union_left) r
  have dj : Disjoint (f x) (inc R P x) := sdiff_disjoint.mono u (filter_subset _ _)
  rw [← c,← card_union_of_disjoint dj]
  exact card_le_card both

theorem joint (T : Tour R) (S P : Finset V) (i j : ℕ)
    (a : ∀ x ∈ P, i ≤ (inc R S x).card)
    (b : ∀ x ∈ P, j ≤ (out R S x).card) :
    ∃ H ⊆ S, 2*H.card ≤ i*(i+1)+j*(j+1) ∧ ∀ x ∈ P,
    i ≤ (inc R (P ∪ H) x).card ∧ j ≤ (out R (P ∪ H) x).card := by
  obtain ⟨A,asub,ac,ai⟩ := compact R T S P i a
  obtain ⟨B,bsub,bc,bo⟩ := compact (fun x y => R y x) (Reversal.reverseTour R T) S P j b
  refine ⟨A ∪ B,union_subset asub bsub,by have := card_union_le A B; omega,?_⟩
  intro x hx
  exact ⟨(ai x hx).trans (card_le_card (filter_subset_filter _ (union_subset_union (Subset.refl P) subset_union_left))),
    (bo x hx).trans (card_le_card (filter_subset_filter _ (union_subset_union (Subset.refl P) subset_union_right)))⟩
#print axioms compact
#print axioms joint
end SumnerLowDegree.Bridge
