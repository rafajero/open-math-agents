import BalancedConclusion
import SixRoute
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round48
namespace Sumner.Round49
theorem embeds_balanced_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_0 a).1,(mix2_0 a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G :=
  embeds_balanced_0_aux (fun A _ t b => Routes.finiteRoute A t b) hW T hT hO hV t hc hk hs parent adj e p fit hn cap
theorem embeds_balanced_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_1 a).1,(mix2_1 a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G :=
  embeds_balanced_1_aux (fun A _ t b => Routes.finiteRoute A t b) hW T hT hO hV t hc hk hs parent adj e p fit hn cap
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj] {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {n : ℕ}

theorem select_balanced_degrees (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (m : Fintype.card W+6=n) (hn : 11≤n) (cap : n≤14) (host : Fintype.card V=2*n-2)
    (hs : semi G (n-5)) (i j : W) (ij : i≠j)
    (src : ∀ q, T.Adj i q → D.Adj i q) (snk : ∀ q, T.Adj j q → D.Adj q j) :
    ∃ F : D →g G, Function.Injective F ∧
      ((n-1≤degreeS G true (F i) ∧ n-3≤degreeS G false (F j)) ∨
       (n-1≤degreeS G false (F j) ∧ n-3≤degreeS G true (F i))) :=
  selectBalanced (fun A _ t b => Routes.finiteRoute A t b) ht ho t m hn cap host hs i j ij src snk
end Sumner.Round49
