import OfficialVirtual
import QuartetBalance
import SiblingHighTriangle

open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)

namespace SumnerLowDegree.FanResidual
open Degrees QuartetBalance RigidRoot

/-- The width distribution, the column sizes, and the pairwise column
intersections at each degree-four pivot. -/
def QuartetBalanceRestriction {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  ∀ v : V, #(out G.Adj univ v) = 4 →
    (8 ≤ countWidth G v 1 ∧
      2 * #(inc G.Adj univ v) + 20 ≤ ∑ x ∈ inc G.Adj univ v, width G v x ∧
      2 * countWidth G v 0 + countWidth G v 1 + 20 ≤ countWidth G v 3 + 2 * countWidth G v 4) ∧
    (∀ q : V, G.Adj v q → n + #(out G.Adj (out G.Adj univ v) q) ≤ #(inc G.Adj (inc G.Adj univ v) q)) ∧
    (∀ q r : V, q ≠ r → G.Adj v q → G.Adj v r →
      11 + #(out G.Adj (out G.Adj univ v) q) + #(out G.Adj (out G.Adj univ v) r) ≤
        #(inc G.Adj (inc G.Adj univ v) q ∩ inc G.Adj (inc G.Adj univ v) r))

/-- The triangle condition applies to each source leaf and each pair of sink
leaves. The balance condition is available even in the absence of source leaves. -/
def MixedLeafTriangleRestriction {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  ∀ v : V, #(out G.Adj univ v) = 4 → ∀ L : Finset W, L.card = 2 →
    (∀ w ∈ L, #{a | D.Adj a w} = 1 ∧ ∀ a, ¬ D.Adj w a) →
    ∀ s t : W, D.Adj s t → (∀ w, ¬ D.Adj w s) → (∀ w, D.Adj s w → w = t) →
      let H := HighTriangle.candidates G v (n + #(out D.Adj Lᶜ t))
      ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

private theorem tree_opposite {U : Type} {P : Digraph U} (tree : IsOrientedTree P) :
    IsOrientedTree (opposite P) := by
  obtain ⟨T,ht,ho⟩ := tree
  exact ⟨T,ht,⟨fun a b h => (ho.1 b a h).symm,fun a b h => ho.2 b a h.symm⟩⟩

/-- Balance follows from nonembedding and the official structural assumptions,
without information about the tree's sources. -/
theorem quartet_balance_of_failure (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (heart : ¬ Heart220.HasFourHeart D) (bad : ¬ Embeds D G) :
    QuartetBalanceRestriction G n := by
  intro v four
  have exc := VirtualCut.no_absorption_of_failure ih pat tree host tour bad
  exact ⟨official_width_distribution hn ih pat tree host tour heart exc v four bad,
    official_column_lower_bound hn ih pat tree host tour heart exc v four bad,
    official_pair_lower_bound hn ih pat tree host tour heart exc v four bad⟩

/-- The mixed-leaf case applies under smaller-order Sumner and nonembedding. -/
theorem mixed_leaf_triangle_of_failure (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (bad : ¬ Embeds D G) : MixedLeafTriangleRestriction D G n := by
  intro v four L two sinks s t st noIn only
  exact HighTriangle.triangle_from_mixed_leaves hn ih pat tree host tour two sinks v four s t st noIn only bad

/-- A single degree-four pivot of ordinary width at most two suffices in
either orientation. No hypothesis on sources or absorption is required. -/
theorem embeds_of_either_width_two (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (heart : ¬ Heart220.HasFourHeart D)
    (pivot : (∃ v : V, #(out G.Adj univ v) = 4 ∧ ∀ y ∈ inc G.Adj univ v, width G v y ≤ 2) ∨
      (∃ v : V, #(inc G.Adj univ v) = 4 ∧ ∀ y ∈ out G.Adj univ v,
        #(inc G.Adj (inc G.Adj univ v) y) ≤ 2)) : Embeds D G := by
  by_contra bad
  rcases pivot with ⟨v,four,cap⟩ | ⟨v,four,cap⟩
  · exact bad (QuartetBalance.embeds_of_width_two hn ih pat tree host tour heart
      (VirtualCut.no_absorption_of_failure ih pat tree host tour bad) v four cap)
  · let Dr := opposite D
    let Gr := opposite G
    let _ : DecidableRel Dr.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
    let _ : DecidableRel Gr.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
    have tr : IsOrientedTree Dr := tree_opposite tree
    have heartR : ¬ Heart220.HasFourHeart Dr := fun h => heart (Heart220.hasFourHeart_reversal Dr h)
    have tourR : Gr.IsTournament := Reversal.reverseTour G.Adj tour
    have badR : ¬ Embeds Dr Gr := fun e => bad (embeds_rev e)
    have excR := VirtualCut.no_absorption_of_failure ih pat tr host tourR badR
    exact badR (QuartetBalance.embeds_of_width_two hn ih pat tr host tourR heartR excR v four cap)

/-- The official residual with simultaneous balance and triangle conditions
in both orientations. -/
def RemainingAfterBalance : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        (∀ v, 4 ≤ (Degrees.inc G.Adj univ v).card ∧ 4 ≤ (Degrees.out G.Adj univ v).card) →
        (n ≤ 27 → ∀ v, 6 ≤ (Degrees.inc G.Adj univ v).card ∧ 6 ≤ (Degrees.out G.Adj univ v).card) →
        (22 ≤ n → n ≤ 27 → ∀ v, #(inc G.Adj univ v) ≠ 5 ∧ #(out G.Adj univ v) ≠ 5) →
        P06Conditions D G n →
        P06Conditions (Digraph.mk (fun x y => D.Adj y x)) (Digraph.mk (fun x y => G.Adj y x)) n →
        FourPivotConditions D G n →
        FourPivotConditions (Digraph.mk (fun x y => D.Adj y x)) (Digraph.mk (fun x y => G.Adj y x)) n →
        MixedPairConditions D G n →
        PivotNeighbourRestriction G n →
        FourRootPinConditions G n →
        FourRootPinConditions (Digraph.mk (fun x y => G.Adj y x)) n →
        AdjacentFanRestriction D G n →
        AdjacentFanRestriction (Digraph.mk (fun x y => D.Adj y x)) (Digraph.mk (fun x y => G.Adj y x)) n →
        EdgeCutParentRestriction D G n →
        EdgeCutParentRestriction (Digraph.mk (fun x y => D.Adj y x)) (Digraph.mk (fun x y => G.Adj y x)) n →
        QuartetRigidRestriction D G n →
        QuartetRigidRestriction (opposite D) (opposite G) n →
        DoubleLockRestriction D G n →
        DoubleLockRestriction (opposite D) (opposite G) n →
        VirtualCutRestriction D G n → VirtualCutRestriction (opposite D) (opposite G) n →
        QuartetBalanceRestriction G n → QuartetBalanceRestriction (opposite G) n →
        MixedLeafTriangleRestriction D G n →
        MixedLeafTriangleRestriction (opposite D) (opposite G) n → Embeds D G

/-- Adding the two restrictions in both orientations preserves the official
target. The balance restriction remains in the branch without a source leaf. -/
theorem r4h2_iff_remaining_after_balance :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 ↔ RemainingAfterBalance := by
  rw [r4h2_iff_remaining_after_virtual_cuts]
  constructor
  · intro h n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score
      sinks sources high upto exc5 a b u v mix neigh pin pinR adj adjR edge edgeR qr qrR dl dlR vc vcR _ _ _ _
    exact h n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources
      high upto exc5 a b u v mix neigh pin pinR adj adjR edge edgeR qr qrR dl dlR vc vcR
  · intro h n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score
      sinks sources high upto exc5 a b u v mix neigh pin pinR adj adjR edge edgeR qr qrR dl dlR vc vcR
    by_contra bad
    let Dr := opposite D
    let Gr := opposite G
    let _ : DecidableRel Dr.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
    let _ : DecidableRel Gr.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
    have tr : IsOrientedTree Dr := tree_opposite tree
    have heartR : ¬ Heart220.HasFourHeart Dr := fun h => heart (Heart220.hasFourHeart_reversal Dr h)
    have tourR : Gr.IsTournament := Reversal.reverseTour G.Adj tour
    have badR : ¬ Embeds Dr Gr := fun e => bad (embeds_rev e)
    exact bad (h n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources
      high upto exc5 a b u v mix neigh pin pinR adj adjR edge edgeR qr qrR dl dlR vc vcR
      (quartet_balance_of_failure (by omega) ih pat tree host tour heart bad)
      (quartet_balance_of_failure (by omega) ih pat tr host tourR heartR badR)
      (mixed_leaf_triangle_of_failure (by omega) ih pat tree host tour bad)
      (mixed_leaf_triangle_of_failure (by omega) ih pat tr host tourR badR))

#print axioms QuartetBalanceRestriction
#print axioms MixedLeafTriangleRestriction
#print axioms tree_opposite
#print axioms quartet_balance_of_failure
#print axioms mixed_leaf_triangle_of_failure
#print axioms embeds_of_either_width_two
#print axioms RemainingAfterBalance
#print axioms r4h2_iff_remaining_after_balance

end SumnerLowDegree.FanResidual
