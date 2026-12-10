import QuartetBalance
import FanResidualWideClosure

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.FanOrder
open Degrees SinkRelayBand FanResidual QuartetBalance

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

/-- Every successor of the pivot pays for every leaf of a specified terminal
fan. A leaf outside that fan supplies the comparison parent. -/
theorem successor_score_plus_fan (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p) (q : V) (vq : G.Adj v q) :
    #(out G.Adj univ q) + #(out D.Adj univ p) + 2 ≤ n := by
  classical
  have five := (LastParent.terminal_parent_of_nonembedding hn ih pat tree host tour heart exc
    v four bad).2 p fan.1 fan.2
  obtain ⟨t,pt⟩ := fan.1
  obtain ⟨s,kept,sink⟩ := outside_sink_of_no_heart tree p fan (by omega) heart
  have ps := (TerminalFanGlue.mem_pruned.mp kept).2
  have allSinks := (FourResidual.constraints_of_nonembedding hn ih pat tree host tour heart exc v four bad).1
  obtain ⟨a,only⟩ := card_eq_one.mp (allSinks s sink)
  have as' : D.Adj a s :=
    (mem_filter.mp (show a ∈ ({z | D.Adj z s} : Finset W) from only.symm ▸ mem_singleton_self a)).2
  have ap : a ≠ p := fun eq => ps (eq ▸ as')
  have st : s ≠ t := fun eq => ps (eq.symm ▸ pt)
  have leaf : (∀ x, D.Adj x s → x = a) ∧ (∀ x, ¬ D.Adj s x) := by
    refine ⟨fun x h => mem_singleton.mp ?_,sink⟩
    exact only ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : x ∈ ({z | D.Adj z s} : Finset W))
  have fanRemote : out D.Adj univ p ⊆ remote D a := by
    intro y hy
    have py := (mem_filter.mp hy).2
    obtain ⟨unique,stop⟩ := fan.2 y py
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,allSinks y stop,stop⟩,fun ay => ap (unique a ay)⟩
  have lower := card_le_card fanRemote
  have upper := bound_for_every_successor (by omega) ih pat tree host tour a s p t st as' pt
    leaf (fan.2 t pt) v q four.le vq bad
  omega

/-- If all quartet scores are below k, each width-one vertex costs two more
than an ordinary vertex of width three. The remainder must contribute many
vertices of width four. -/
theorem all_low_forces_full_width (tour : G.IsTournament) (v : V)
    (four : #(out G.Adj univ v) = 4) {k : ℕ}
    (low : ∀ q ∈ out G.Adj univ v, #(out G.Adj univ q) < k) :
    #(inc G.Adj univ v) + 2 * countWidth G v 1 + 10 ≤ 4*k + countWidth G v 4 := by
  classical
  let I := inc G.Adj univ v
  let Q := out G.Adj univ v
  let w := width G v
  have per (x : V) (_hx : x ∈ I) :
      w x + 2 * (if w x = 1 then 1 else 0) ≤ 3 + (if w x = 4 then 1 else 0) := by
    have hi : w x ≤ 4 := (card_le_card (filter_subset _ _)).trans four.le
    split <;> split <;> omega
  have total := sum_le_sum (s := I) per
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,← card_filter] at total
  have cap := sum_le_sum (s := Q) (f := fun q => #(out G.Adj univ q) + 1) (g := fun _ => k) low
  have cardQ : Q.card = 4 := four
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,cardQ,mul_one] at cap
  have score := score_width_identity tour v four
  change (∑ q ∈ Q, #(out G.Adj univ q)) + (∑ x ∈ I, w x) = 4*I.card+6 at score
  change I.card + 2 * #(I.filter fun x => w x=1) + 10 ≤ 4*k + #(I.filter fun x => w x=4)
  omega

/-- A terminal fan with k leaves implies order at least 3k+6, or the
quartet has at least 2n+19-4k ordinary vertices of full width. -/
theorem order_or_full_width (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p) :
    3 * #(out D.Adj univ p) + 6 ≤ n ∨
      2*n + 19 ≤ 4 * #(out D.Adj univ p) + countWidth G v 4 := by
  classical
  let k := #(out D.Adj univ p)
  obtain ⟨_,_,_,gap⟩ := (wide_constraints_of_nonembedding hn ih pat tree host tour
    heart exc core v four bad).2 p fan
  by_cases high : ∃ q ∈ out G.Adj univ v, k ≤ #(out G.Adj univ q)
  · obtain ⟨q,hq,high⟩ := high
    have g := (gap q).resolve_left (not_lt_of_ge high)
    have cap := successor_score_plus_fan hn ih pat tree host tour heart exc v four bad p fan
      q (mem_filter.mp hq).2
    exact Or.inl (by omega)
  · have low := all_low_forces_full_width tour v four (k:=k)
      (fun q hq => Nat.lt_of_not_ge fun h => high ⟨q,hq,h⟩)
    have unit := (official_width_distribution hn ih pat tree host tour heart exc v four bad).1
    have size := Degrees.split G.Adj tour (mem_univ v)
    rw [card_univ,host,four] at size
    right
    change 2*n + 19 ≤ 4*k + countWidth G v 4
    omega

/-- At most 32 ordinary full-width vertices suffice for the same fan
order bound, since the pre-existing order constraint is at least 2k+7. -/
theorem order_of_few_full_width (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p)
    (few : countWidth G v 4 ≤ 32) : 3 * #(out D.Adj univ p) + 6 ≤ n := by
  obtain ⟨_,incoming,order,_⟩ := (wide_constraints_of_nonembedding hn ih pat tree host tour
    heart exc core v four bad).2 p fan
  rcases order_or_full_width hn ih pat tree host tour heart exc core v four bad p fan with good|many
  · exact good
  · omega

/-- With no ordinary vertex beating the entire quartet, every terminal
fan has at most (n-6)/3 children. -/
theorem order_of_width_three (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p)
    (width3 : ∀ x ∈ inc G.Adj univ v, width G v x ≤ 3) :
    3 * #(out D.Adj univ p) + 6 ≤ n := by
  have empty : countWidth G v 4 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hi,w⟩ := mem_filter.mp hx
    have cap := width3 x hi
    omega
  exact order_of_few_full_width hn ih pat tree host tour heart exc core v four bad p fan (by omega)

#print axioms successor_score_plus_fan
#print axioms all_low_forces_full_width
#print axioms order_or_full_width
#print axioms order_of_few_full_width
#print axioms order_of_width_three
end SumnerLowDegree.FanOrder
