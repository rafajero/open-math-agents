import Signature
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round52

def Rule {m : ℕ} (k : Fin 6 → Fin m × Bool) : Prop :=
  ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin m ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (k a).1,(k a).2))
    (hn : 11≤n) (cap : n≤14), Embeds D G

structure Entry where
  arity : ℕ
  key : Fin 6 → Fin arity × Bool
  tag : Shape
  agrees : shape key = tag
  solve : Rule key
end Sumner.Round52
