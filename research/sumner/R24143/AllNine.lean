import Repeated
import Nine
import SumnerDez

open Sumner.Eight.Helpers SumnerUniversalTournamentConjecture Digraph
namespace Sumner.Repeated
/-- Combines the new repeated-parent branch with R24134, R24135 and R24137. -/
theorem embeds_nine_or_more {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (tree : IsOrientedTree D) (hV : Fintype.card V=2*n-2)
    (t : G.IsTournament) (hc : 2≤n-(leaves D).card) (hk : 9≤(leaves D).card)
    (hs : semi G (n-5)) : Embeds D G := by
  classical
  by_cases unit : ∀ p ∈ core D, pos D p + neg D p ≤ 1
  · have hn : 2≤n := by omega
    by_cases nine : (leaves D).card=9
    · exact Sumner.Nine.embeds_singletons_nine hn hW tree hV t hc nine hs unit
    by_cases ten : (leaves D).card=10
    · exact Sumner.Ten.embeds_singletons_ten hn hW tree hV t hc ten hs unit
    exact Sumner.HallExtension.embeds_singletons_eleven hn hW tree hV t hc
      (show 11≤(leaves D).card by omega) (by simpa [Nat.sub_sub] using hs) unit
  · exact embeds_repeated_nine hW tree hV t hc hk hs unit
end Sumner.Repeated
