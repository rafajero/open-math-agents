import TripleReserve
import GreedyPool
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.HallCut
open Degrees
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

/-- The pivot's ordinary vertices beating exactly one special successor. -/
def thin (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter fun y => G.Adj y v ∧ #(out G.Adj (out G.Adj univ v) y) = 1

theorem embeds_of_few_thin (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(out G.Adj univ v) = 4)
    (common : ∀ y : V, ∃ q, G.Adj v q ∧ G.Adj y q)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (three : L.card = 3)
    (small : (thin G v).card ≤ 2 * #(univ.image plan.parent)) :
    Embeds D G := by
  let B := thin G v
  let h := #(univ.image plan.parent)
  have hp : 0 < h := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < L.card by omega)
    exact card_pos.mpr (image_nonempty.mpr ⟨⟨a,ha⟩,mem_univ _⟩)
  have pick : ∃ x, G.Adj x v ∧ (out G.Adj B x).card < h := by
    by_cases ne : B.Nonempty
    · let H : Digraph V := ⟨fun x y => G.Adj y x⟩
      have ht : H.IsTournament := ⟨tour.1,fun a b e => tour.2 b a e.symm⟩
      obtain ⟨x,hx,large⟩ := GreedyPool.half_vertex ht B (card_pos.mpr ne)
      have cut := Degrees.split G.Adj tour hx
      change B.card ≤ 2*h at small
      change B.card ≤ 2 * (inc G.Adj B x).card + 1 at large
      exact ⟨x,(mem_filter.mp hx).2.1,by omega⟩
    · have cut := Degrees.split G.Adj tour (mem_univ v)
      rw [card_univ,host,degree] at cut
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(inc G.Adj univ v) by omega)
      exact ⟨x,(mem_filter.mp hx).2,by simp [out,not_nonempty_iff_eq_empty.mp ne,hp]⟩
  obtain ⟨x,xv,low⟩ := pick
  apply embeds_of_small_classes hn ih pat tree host tour v x degree xv common plan sink three
  intro q _
  refine lt_of_le_of_lt (card_le_card ?_) low
  intro y hy
  obtain ⟨_,yv,xy,eq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yv,by rw [eq,card_singleton]⟩,xy⟩

#print axioms embeds_of_few_thin
end SumnerLowDegree.HallCut
