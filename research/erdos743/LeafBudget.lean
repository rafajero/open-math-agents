import Mathlib

/-!
# Leaf support and exceptional rows in a one-vertex extension
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.

The input is a target tree and a load profile. The equation on old vertices
is an explicit hypothesis. No existence of a packing is assumed or proved.
-/
namespace E743.LeafBudget
open Finset
variable {V I : Type} [Fintype V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count degree-two vertices by summing a pointwise inequality. -/
theorem degreeTwo (ht : G.IsTree) :
    Fintype.card V + 2 ≤ (univ.filter fun v => G.degree v = 2).card +
      2 * (univ.filter fun v => G.degree v = 1).card := by
  have h : ∑ _v : V, 3 ≤ ∑ v : V, (G.degree v + (if G.degree v = 2 then 1 else 0) +
      2 * (if G.degree v = 1 then 1 else 0)) := by
    apply sum_le_sum
    intro v _
    have := ht.preconnected.degree_pos_of_nontrivial v
    split_ifs <;> omega
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_add_distrib,
    G.sum_degrees_eq_twice_card_edges, ← mul_sum, sum_boole, sum_boole] at h
  have := ht.card_edgeFinset
  simp only [Nat.cast_id] at h
  omega

variable [DecidableEq V]

/-- A set S of old leaf sites includes the endpoints of the old spare edge E.
F holds the endpoints of the new spare edge. A unit load certifies a leaf. -/
theorem support (ht : G.IsTree) (w : V) (S E F : Finset V) (load : V → ℕ)
    (he : E ⊆ S) (hf : F.card ≤ 2)
    (balance : ∀ v, v ≠ w → v ∉ E → v ∉ F → G.degree v = 1 + load v)
    (leaf : ∀ v, v ≠ w → load v = 1 → v ∈ S) :
    Fintype.card V ≤ S.card + 2 * (univ.filter fun v => G.degree v = 1).card + 1 := by
  have sub : (univ.filter fun v => G.degree v = 2) ⊆ insert w (S ∪ F) := by
    intro v hv
    have hd := (mem_filter.mp hv).2
    simp only [mem_insert, mem_union]
    by_cases hw : v = w
    · exact Or.inl hw
    by_cases hs : v ∈ S
    · exact Or.inr (Or.inl hs)
    by_cases hx : v ∈ F
    · exact Or.inr (Or.inr hx)
    have := balance v hw (fun h => hs (he h)) hx
    exact Or.inr (Or.inl (leaf v hw (by omega)))
  have := card_le_card sub
  have hu := card_union_le S F
  have hi := card_insert_le w (S ∪ F)
  have hd := degreeTwo G ht
  omega

/-- Positive contributions are grouped by their tail. Unit load at a tail
forces the contributing row to donate exactly one incidence. -/
theorem forcedRows (ht : G.IsTree) (w : V) (E F : Finset V) (R : Finset I)
    (tail : I → V) (cost : I → ℕ)
    (he : E.card ≤ 2) (hf : F.card ≤ 2) (pos : ∀ i ∈ R, 0 < cost i)
    (balance : ∀ v, v ≠ w → v ∉ E → v ∉ F →
      G.degree v = 1 + ∑ i ∈ R.filter (fun i => tail i = v), cost i) :
    ∃ A : Finset I, A ⊆ R ∧ Set.InjOn tail (A : Set I) ∧
      (∀ i ∈ A, cost i = 1 ∧ tail i ≠ w ∧ tail i ∉ E ∧ tail i ∉ F) ∧
      Fintype.card V ≤ A.card + 2 * (univ.filter fun v => G.degree v = 1).card + 3 := by
  classical
  let T := univ.filter fun v => G.degree v = 2
  let X := insert w (E ∪ F)
  let B := T \ X
  have hB : ∀ v ∈ B, ∃ i ∈ R, tail i = v ∧ cost i = 1 := by
    intro v hv
    obtain ⟨hd, hx⟩ := mem_sdiff.mp hv
    have hdeg := (mem_filter.mp hd).2
    simp only [X, mem_insert, mem_union, not_or] at hx
    have hz := balance v hx.1 hx.2.1 hx.2.2
    let P := R.filter fun i => tail i = v
    have hone : ∑ i ∈ P, cost i = 1 := by dsimp [P]; omega
    have hp : P.Nonempty := by
      by_contra! hempty
      simp [hempty] at hone
    obtain ⟨i,hi⟩ := hp
    obtain ⟨hiR,hiv⟩ := mem_filter.mp hi
    have hlo := pos i hiR
    have hhi : cost i ≤ ∑ j ∈ P, cost j := single_le_sum (fun j _ => Nat.zero_le (cost j)) hi
    exact ⟨i,hiR,hiv,by omega⟩
  choose pick hp hspec using fun v : ↥B => hB v v.property
  have hinv : Function.Injective pick := by
    intro v u heq
    exact Subtype.ext ((hspec v).1.symm.trans ((congrArg tail heq).trans (hspec u).1))
  let A := B.attach.image pick
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact hp v
  · intro i hi j hj hij
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    rw [(hspec v).1,(hspec u).1] at hij
    exact congrArg pick (Subtype.ext hij)
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    have hx := (mem_sdiff.mp v.property).2
    simp only [X, mem_insert, mem_union, not_or] at hx
    rw [(hspec v).1]
    exact ⟨(hspec v).2,hx⟩
  · have ha : A.card = B.card := by
      rw [show A = B.attach.image pick from rfl, card_image_of_injective _ hinv, card_attach]
    have ht' : T ⊆ B ∪ X := by
      intro v hv
      by_cases hx : v ∈ X
      · exact mem_union_right _ hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hx⟩)
    have hl := (card_le_card ht').trans (card_union_le B X)
    have hd : Fintype.card V + 2 ≤ T.card + 2 * (univ.filter fun v => G.degree v = 1).card :=
      degreeTwo G ht
    have hh : X.card ≤ (E ∪ F).card + 1 := card_insert_le w (E ∪ F)
    have hu := card_union_le E F
    omega
end E743.LeafBudget
