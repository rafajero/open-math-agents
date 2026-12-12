import GreedyPool
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.GreedyPool
open Degrees
variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- Each set of at most k members admits a common predecessor inside Y. -/
theorem common_predecessor_size (tour : G.IsTournament) (k : ℕ) (Y : Finset V)
    (dom : ∀ A ⊆ Y, A.card ≤ k → ∃ y ∈ Y, ∀ x ∈ A, G.Adj y x) :
    2^(k+1) ≤ Y.card + 1 := by
  induction k generalizing Y with
  | zero =>
    obtain ⟨y,hy,_⟩ := dom ∅ (empty_subset _) (by simp)
    have := card_pos.mpr (show Y.Nonempty from ⟨y,hy⟩)
    omega
  | succ k ih =>
    obtain ⟨y,hy,_⟩ := dom ∅ (empty_subset _) (by simp)
    obtain ⟨x,hx,large⟩ := half_vertex tour Y (card_pos.mpr ⟨y,hy⟩)
    have cut := Degrees.split G.Adj tour hx
    have bound := ih (inc G.Adj Y x) (by
      intro A sub size
      obtain ⟨z,hz,w⟩ := dom (insert x A)
        (insert_subset hx (sub.trans (filter_subset _ _)))
        ((card_insert_le _ _).trans (Nat.succ_le_succ size))
      exact ⟨z,mem_filter.mpr ⟨hz,w x (mem_insert_self _ _)⟩,
        fun a ha => w a (mem_insert_of_mem ha)⟩)
    rw [pow_succ]
    omega

#print axioms common_predecessor_size
/-- A set of witnesses for triples gives nine predecessors to each target. -/
theorem nine_predecessors (tour : G.IsTournament) (B Y : Finset V) (subY : Y ⊆ B)
    (dom : ∀ A ⊆ B, A.card ≤ 3 → ∃ y ∈ Y, ∀ x ∈ A, G.Adj y x)
    (x : V) (hx : x ∈ B) : 9 ≤ (inc G.Adj Y x).card := by
  obtain ⟨b,hb,bx⟩ := dom {x} (singleton_subset_iff.mpr hx) (by simp)
  have ne : (inc G.Adj Y x).Nonempty := ⟨b,mem_filter.mpr ⟨hb,bx x (by simp)⟩⟩
  obtain ⟨y,hy,large⟩ := half_vertex tour _ (card_pos.mpr ne)
  have cy := Degrees.split G.Adj tour hy
  by_contra! small
  let P := inc G.Adj (inc G.Adj Y x) y
  have sub : P ⊆ B := ((filter_subset _ _).trans (filter_subset _ _)).trans subY
  obtain ⟨w,hw,win⟩ := dom P sub (by unfold P; omega)
  have cover : ({x,y,w} : Finset V) ⊆ B :=
    insert_subset hx (insert_subset (subY (mem_filter.mp hy).1) (singleton_subset_iff.mpr (subY hw)))
  have size : ({x,y,w} : Finset V).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  obtain ⟨z,hz,zzz⟩ := dom {x,y,w} cover size
  have wz := win z (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,zzz x (by simp)⟩,zzz y (by simp)⟩)
  exact (tour.2 w z (fun e => tour.1 z (e ▸ wz))).mp wz (zzz w (by simp))

/-- The classical lower bound for Schuette's property S3. -/
theorem triple_size_nineteen (tour : G.IsTournament) (Y : Finset V)
    (dom : ∀ A ⊆ Y, A.card ≤ 3 → ∃ y ∈ Y, ∀ x ∈ A, G.Adj y x) :
    19 ≤ Y.card := by
  obtain ⟨a,ha,_⟩ := dom ∅ (empty_subset _) (by simp)
  obtain ⟨x,hx,large⟩ := half_vertex tour Y (card_pos.mpr ⟨a,ha⟩)
  have cut := Degrees.split G.Adj tour hx
  have nine := nine_predecessors tour Y Y (Subset.rfl) dom x hx
  omega

#print axioms nine_predecessors
#print axioms triple_size_nineteen
end SumnerLowDegree.GreedyPool
