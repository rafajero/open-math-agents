import Tie
import GreedyPool
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.GreedyPool
open Degrees
variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

def Good (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) (b a : V) : Prop :=
  a ∈ S ∧ (∀ x ∈ S, #(out G.Adj S x) ≤ #(out G.Adj S a)) ∧
    (S.card = 2 * #(out G.Adj S a) + 1 → b ∉ S →
      #(out G.Adj S b) < S.card → G.Adj a b)

theorem choose_good (tour : G.IsTournament) (S : Finset V) (b : V) (pos : 3 ≤ S.card) :
    ∃ a, Good G S b a := by
  obtain ⟨v,hv,hi⟩ := exists_max_image S (fun x => #(out G.Adj S x)) (card_pos.mp (by omega))
  by_cases tight : S.card = 2 * #(out G.Adj S v) + 1
  · by_cases h : b ∉ S ∧ #(out G.Adj S b) < S.card
    · have reg := FanSaturation.saturated_low_block G.Adj tour
        (Subset.rfl : S ⊆ S) (k := #(out G.Adj S v)+1) (by omega)
        (fun x hx => Nat.lt_succ_of_le (hi x hx))
      have ex : ∃ x ∈ S, G.Adj x b := by
        by_contra! none
        have all : out G.Adj S b = S := filter_true_of_mem fun x hx =>
          (tour.2 b x (fun e => h.1 (e.symm ▸ hx))).2 (none x hx)
        exact (ne_of_lt h.2) (congrArg card all)
      obtain ⟨a,ha,ab⟩ := ex
      refine ⟨a,ha,fun x hx => ?_,fun _ _ _ => ab⟩
      have := (reg a ha).1
      exact (hi x hx).trans (by omega)
    · exact ⟨v,hv,hi,fun _ hb score => (h ⟨hb,score⟩).elim⟩
  · exact ⟨v,hv,hi,fun eq => (tight eq).elim⟩

/-- Tightness at the first two steps is impossible. -/
theorem break_pair (tour : G.IsTournament) {S W : Finset V} {a b x : V}
    (ha : a ∈ S) (ab : a ≠ b)
    (maxA : ∀ y ∈ S, #(out G.Adj S y) ≤ #(out G.Adj S a))
    (next : Good G (S.erase a) a x)
    (size : 2*W.card+2 ≤ S.card) (large : 1 ≤ W.card)
    (aw : out G.Adj S a ⊆ insert b W)
    (bw : out G.Adj (S.erase a) b ⊆ W)
    (outside : x ∉ W) (gap : x ≠ b → 2*W.card+3 ≤ S.card) : False := by
  obtain ⟨hx,high,pref⟩ := next
  have ascore := (card_le_card aw).trans (card_insert_le _ _)
  have xs := (mem_erase.mp hx).2
  have diff := (mem_erase.mp hx).1
  have ts := card_erase_of_mem ha
  obtain ⟨t,ht,hf⟩ := half_vertex tour (S.erase a) (by omega)
  have xsco := high t ht
  have xeq : x = b := by
    by_contra n
    have xa := (tour.2 x a diff).2 (fun h =>
      (mem_insert.mp (aw (mem_filter.mpr ⟨xs,h⟩))).elim n outside)
    have sub : insert a (out G.Adj (S.erase a) x) ⊆ out G.Adj S x :=
      insert_subset (mem_filter.mpr ⟨ha,xa⟩) (filter_subset_filter _ (erase_subset _ _))
    have co := (card_le_card sub).trans (maxA x xs)
    have miss : a ∉ out G.Adj (S.erase a) x := fun h => notMem_erase _ _ (mem_filter.mp h).1
    rw [card_insert_of_notMem miss] at co
    have := gap n
    omega
  subst x
  have bs := card_le_card bw
  have ext : #(out G.Adj (S.erase a) a) ≤ #(out G.Adj S a) :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have ba := pref (by omega) (notMem_erase _ _) (by omega)
  have sub : out G.Adj S a ⊆ W := by
    intro y hy
    exact (mem_insert.mp (aw hy)).resolve_left (fun e =>
      (tour.2 a b ab).mp (e ▸ (mem_filter.mp hy).2) ba)
  have bound := card_le_card sub
  obtain ⟨y,hy,hh⟩ := half_vertex tour S (by omega)
  have := maxA y hy
  omega

#print axioms choose_good
#print axioms break_pair
end SumnerLowDegree.GreedyPool
