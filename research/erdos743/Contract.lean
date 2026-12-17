import Neutral

/-!
# Erdős 743 P3. Compress the residual Hall test to one cut per subset.
The residual indices are R. The replacement indices are D. Pick B ⊆ D.
Removing the entire candidate union of B from the residual lists
makes the worst residual inequality for B an ordinary Hall maximum.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (K : I → Finset V) {R D B S : Finset I}
def trim (B : Finset I) (i : I) := K i \ B.biUnion K

theorem contracted (dis : Disjoint S B) :
    val K (S ∪ B) = val (trim K B) S + val K B := by
  have eq : S.biUnion (trim K B) = S.biUnion K \ B.biUnion K := by
    ext x
    simp only [trim,mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,hi,hx,w⟩
      exact ⟨⟨i,hi,hx⟩,w⟩
    rintro ⟨⟨i,hi,hx⟩,w⟩
    exact ⟨i,hi,hx,w⟩
  unfold val
  rw [card_union_of_disjoint dis,union_biUnion,eq]
  have := card_sdiff_add_card_inter (S.biUnion K) (B.biUnion K)
  have := card_union_add_card_inter (S.biUnion K) (B.biUnion K)
  omega

theorem compressed (dis : Disjoint R D) (d : ℤ) :
    (∀ X ⊆ R ∪ D, val K X < d) ↔
    ∀ B ⊆ D, ∃ A, Peak (trim K B) R A ∧ val K (A ∪ B) < d := by
  constructor
  · intro g B b
    obtain ⟨A,a⟩ := peakExists (trim K B) R
    exact ⟨A,a,g _ (union_subset_union a.1 b)⟩
  intro g X t
  have l : X ∩ R ⊆ R := inter_subset_right
  have r : X ∩ D ⊆ D := inter_subset_right
  obtain ⟨A,a,lt⟩ := g _ r
  rw [contracted K (dis.mono a.1 r)] at lt
  have e : X ∩ R ∪ X ∩ D = X := by rw [← inter_union_distrib_left,inter_eq_left.mpr t]
  rw [← e,contracted K (dis.mono l r)]
  have := a.2 _ l
  omega

theorem lastRow {i : I} (fresh : i ∉ R) (d : ℤ) (q : Peak K R S)
    (top : ∀ A, Peak K R A → A ⊆ S) :
    (∀ X ⊆ insert i R, val K X < d) ↔
      val K S ≤ d - 2 ∨ (val K S = d - 1 ∧ ¬ K i ⊆ S.biUnion K) := by
  rw [extend]
  constructor
  · rintro ⟨a,b⟩
    have low := a S q.1
    have g := b S q.1
    rw [growth K S (fun v => fresh (q.1 v))] at g
    by_cases e : K i ⊆ S.biUnion K
    · rw [sdiff_eq_empty_iff_subset.mpr e, card_empty] at g
      omega
    by_cases le : val K S ≤ d - 2
    · exact .inl le
    exact .inr ⟨by omega,e⟩
  intro p
  refine ⟨fun _ u => by have := q.2 _ u; omega,fun A u => ?_⟩
  rw [growth K A (fun v => fresh (u v))]
  have := q.2 _ u
  by_cases w : val K A = val K S
  · have a := top A ⟨u,fun T t => (q.2 T t).trans w.ge⟩
    rcases p with low|⟨eq,missing⟩
    · omega
    have pos : 0 < (K i \ A.biUnion K).card := by
      by_contra! no
      exact missing ((sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero no))).trans
        (biUnion_subset_biUnion_of_subset_left K a))
    omega
  omega
end E743.Cut
