import ProfilePass
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round53
def key7 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true)]
theorem embeds_key7 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key7 a).1,(key7 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key7 _ fit (2,true) 0 1 (by decide)
  decide +kernel
def key13 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false)]
theorem embeds_key13 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key13 a).1,(key13 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key13 _ fit (2,false) 0 1 (by decide)
  decide +kernel
def key16 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true)]
theorem embeds_key16 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key16 a).1,(key16 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key16 _ fit (1,true) 0 2 (by decide)
  decide +kernel
def key18 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false)]
theorem embeds_key18 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key18 a).1,(key18 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key18 _ fit (1,true) 0 2 (by decide)
  decide +kernel
def key19 : Fin 5 → Fin 2 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true)]
theorem embeds_key19 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key19 a).1,(key19 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key19 _ fit (1,true) 0 1 (by decide)
  decide +kernel
def key25 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,false), (2,false), (2,false), (2,false)]
theorem embeds_key25 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key25 a).1,(key25 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key25 _ fit (2,false) 0 1 (by decide)
  decide +kernel
def key26 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true)]
theorem embeds_key26 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key26 a).1,(key26 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key26 _ fit (0,true) 1 2 (by decide)
  decide +kernel
def key27 : Fin 5 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false)]
theorem embeds_key27 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key27 a).1,(key27 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key27 _ fit (2,false) 0 1 (by decide)
  decide +kernel
def key28 : Fin 5 → Fin 2 × Bool := ![(0,true), (1,false), (1,true), (1,true), (1,true)]
theorem embeds_key28 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key28 a).1,(key28 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key28 _ fit (1,true) 0 1 (by decide)
  decide +kernel
def key31 : Fin 5 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,true)]
theorem embeds_key31 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key31 a).1,(key31 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key31 _ fit (1,false) 0 1 (by decide)
  decide +kernel
def key32 : Fin 5 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false)]
theorem embeds_key32 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key32 a).1,(key32 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key32 _ fit (1,false) 0 1 (by decide)
  decide +kernel
def key36 : Fin 5 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (2,false), (2,true)]
theorem embeds_key36 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key36 a).1,(key36 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key36 _ fit (0,true) 1 2 (by decide)
  decide +kernel
def key41 : Fin 5 → Fin 3 × Bool := ![(0,true), (0,true), (0,true), (1,false), (2,false)]
theorem embeds_key41 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key41 a).1,(key41 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key41 _ fit (0,true) 0 1 (by decide)
  decide +kernel
def key42 : Fin 5 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,true)]
theorem embeds_key42 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key42 a).1,(key42 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key42 _ fit (0,true) 0 1 (by decide)
  decide +kernel
def key44 : Fin 5 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false)]
theorem embeds_key44 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key44 a).1,(key44 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key44 _ fit (0,true) 0 1 (by decide)
  decide +kernel
def key51 : Fin 5 → Fin 3 × Bool := ![(0,false), (1,false), (2,false), (2,false), (2,false)]
theorem embeds_key51 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key51 a).1,(key51 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key51 _ fit (2,false) 0 1 (by decide)
  decide +kernel
def key52 : Fin 5 → Fin 3 × Bool := ![(0,false), (1,false), (1,true), (2,false), (2,true)]
theorem embeds_key52 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key52 a).1,(key52 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key52 _ fit (0,false) 1 2 (by decide)
  decide +kernel
def key53 : Fin 5 → Fin 3 × Bool := ![(0,false), (1,false), (1,true), (2,false), (2,false)]
theorem embeds_key53 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key53 a).1,(key53 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key53 _ fit (2,false) 0 1 (by decide)
  decide +kernel
def key54 : Fin 5 → Fin 2 × Bool := ![(0,false), (1,false), (1,true), (1,true), (1,true)]
theorem embeds_key54 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key54 a).1,(key54 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key54 _ fit (1,true) 0 1 (by decide)
  decide +kernel
def key57 : Fin 5 → Fin 2 × Bool := ![(0,false), (1,false), (1,false), (1,false), (1,true)]
theorem embeds_key57 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key57 a).1,(key57 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key57 _ fit (1,false) 0 1 (by decide)
  decide +kernel
def key58 : Fin 5 → Fin 2 × Bool := ![(0,false), (1,false), (1,false), (1,false), (1,false)]
theorem embeds_key58 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key58 a).1,(key58 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key58 _ fit (1,false) 0 1 (by decide)
  decide +kernel
def key59 : Fin 5 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,true), (1,true)]
theorem embeds_key59 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key59 a).1,(key59 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key59 _ fit (1,true) 0 1 (by decide)
  decide +kernel
def key60 : Fin 5 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,false), (1,true)]
theorem embeds_key60 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key60 a).1,(key60 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key60 _ fit (1,false) 0 1 (by decide)
  decide +kernel
def key61 : Fin 5 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,false), (1,false)]
theorem embeds_key61 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=5) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 5 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key61 a).1,(key61 a).2))
    : Embeds D G := by
  classical
  apply embeds_five_selected hW T hT hO hV t hc hk hs parent adj
  apply profilePass _ e p key61 _ fit (1,false) 0 1 (by decide)
  decide +kernel
end Sumner.Round53
