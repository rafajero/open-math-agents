import MixedCases
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private tour splitCount from CopyHall
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round49
open Sumner.Repeated
abbrev degreeS {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (b : Bool) (v : V) :=
  (univ.filter ((signed G b).Adj v)).card

theorem supply {P V : Type} [Fintype P] [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (t : G.IsTournament)
    (f : P → V) (inj : Function.Injective f) (p : P) (b : Bool) :
    degreeS G b (f p)+1 ≤ Fintype.card P+((free f).filter ((signed G b).Adj (f p))).card := by
  classical
  have split := splitCount (used f) ((signed G b).Adj (f p))
  have tally := degree_sum_finset (tour t b) (used f) (f p) (mem_image_of_mem f (mem_univ p))
  have sz : (used f).card=Fintype.card P := by rw [used,card_image_of_injective _ inj,card_univ]
  change ((free f).filter _).card + ((used f).filter _).card = degreeS G b (f p) at split
  have le := card_le_card (show (used f).filter ((signed G b).Adj (f p)) ⊆ (used f).erase (f p) by
    intro w hw
    exact mem_erase.mpr ⟨fun eq => (tour t b).1 _ (eq ▸ (mem_filter.mp hw).2),(mem_filter.mp hw).1⟩)
  rw [card_erase_of_mem (mem_image_of_mem f (mem_univ p)),sz] at le
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro p)
  omega

def Pattern {I : Type} [DecidableEq I] (k : Fin 6 → I × Bool) (a b : I × Bool) : Prop :=
  ∀ S : Finset (Fin 6), a∈S.image k ∨ (S.card≤4 ∧ b∈S.image k) ∨ S.card≤2

theorem twoDegrees {P V I : Type} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V] [DecidableEq I]
    {L : Type} [Fintype L] [DecidableEq L] {C : Digraph P} [DecidableRel C.Adj]
    {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (key : L → P × Bool) (k : Fin 6 → I × Bool) (a b : I × Bool) (pat : Pattern k a b)
    (e : Fin 6 ≃ L) (p : I ↪ P) (fit : ∀ i, key (e i)=(p (k i).1,(k i).2))
    (t : G.IsTournament) (hs : semi G (n-5)) (m : Fintype.card P+6=n)
    (f : Copy C G) (hi : n-1≤degreeS G a.2 (f.val (p a.1)))
    (mid : n-3≤degreeS G b.2 (f.val (p b.1))) : score C G key f=0 := by
  classical
  apply (zero_iff_hall _).mpr
  intro S
  change S.card ≤ (S.biUnion (choices G key f.val)).card
  let A := S.map e.symm.toEmbedding
  have size : A.card=S.card := by simp [A]
  have six : S.card≤6 := by have := card_le_univ A; simpa [size] using this
  have bound (i : Fin 6) (h : i∈A) :
      degreeS G (k i).2 (f.val (p (k i).1))+1 ≤ Fintype.card P+(S.biUnion (choices G key f.val)).card := by
    have hiS : e i ∈ S := by simpa [A] using h
    have z := card_le_card (subset_biUnion_of_mem (choices G key f.val) hiS)
    have h0 := supply G t f.val f.property (p (k i).1) (k i).2
    simp only [choices,fit] at z
    exact h0.trans (Nat.add_le_add_left z _)
  rcases pat A with h|⟨sz,h⟩|sz
  · obtain ⟨i,ih,eq⟩ := mem_image.mp h
    have z := bound i ih
    rw [eq] at z
    omega
  · obtain ⟨i,ih,eq⟩ := mem_image.mp h
    have z := bound i ih
    rw [eq] at z
    omega
  · by_cases ne : A.Nonempty
    · obtain ⟨i,ih⟩ := ne
      have low : n-5 ≤ degreeS G (k i).2 (f.val (p (k i).1)) := by
        cases h : (k i).2 <;> first | exact (hs _).1 | exact (hs _).2
      have z := bound i ih
      omega
    · have z := not_nonempty_iff_eq_empty.mp ne
      simp [z] at size
      omega
end Sumner.Round49
