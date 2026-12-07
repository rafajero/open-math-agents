import SixProfile
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.SixAudit
namespace Sumner.Round48
def key0_0 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (4,false), (4,true)]
theorem cert_key0_0 : Covered key0_0 := by
  refine Or.inr ⟨(0,true),2,3,false,false,by decide,?_⟩
  decide +kernel
theorem embeds_key0_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 5 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key0_0 a).1,(key0_0 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key0_0 cert_key0_0 e p fit
def key0_1 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,true), (3,true), (4,true), (4,false)]
theorem cert_key0_1 : Covered key0_1 := by
  refine Or.inr ⟨(0,false),2,3,true,true,by decide,?_⟩
  decide +kernel
theorem embeds_key0_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 5 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key0_1 a).1,(key0_1 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key0_1 cert_key0_1 e p fit
def key1_0 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,false)]
theorem cert_key1_0 : Covered key1_0 := by
  refine Or.inr ⟨(1,true),0,2,true,false,by decide,?_⟩
  decide +kernel
theorem embeds_key1_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key1_0 a).1,(key1_0 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key1_0 cert_key1_0 e p fit
def key1_1 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (1,false), (1,false), (2,true), (2,true)]
theorem cert_key1_1 : Covered key1_1 := by
  refine Or.inr ⟨(1,false),0,2,false,true,by decide,?_⟩
  decide +kernel
theorem embeds_key1_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key1_1 a).1,(key1_1 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key1_1 cert_key1_1 e p fit
def key2_0 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (2,false)]
theorem cert_key2_0 : Covered key2_0 := by
  refine Or.inr ⟨(2,false),0,1,true,false,by decide,?_⟩
  decide +kernel
theorem embeds_key2_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key2_0 a).1,(key2_0 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key2_0 cert_key2_0 e p fit
def key2_1 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (1,true), (2,true), (2,true), (2,true)]
theorem cert_key2_1 : Covered key2_1 := by
  refine Or.inr ⟨(2,true),0,1,false,true,by decide,?_⟩
  decide +kernel
theorem embeds_key2_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 3 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key2_1 a).1,(key2_1 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key2_1 cert_key2_1 e p fit
def key3_0 : Fin 6 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,true), (1,true), (1,true)]
theorem cert_key3_0 : Covered key3_0 := by
  refine Or.inr ⟨(1,true),0,1,true,false,by decide,?_⟩
  decide +kernel
theorem embeds_key3_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key3_0 a).1,(key3_0 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key3_0 cert_key3_0 e p fit
def key3_1 : Fin 6 → Fin 2 × Bool := ![(0,false), (1,true), (1,true), (1,false), (1,false), (1,false)]
theorem cert_key3_1 : Covered key3_1 := by
  refine Or.inr ⟨(1,false),0,1,false,true,by decide,?_⟩
  decide +kernel
theorem embeds_key3_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key3_1 a).1,(key3_1 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key3_1 cert_key3_1 e p fit
def key4_0 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,true), (1,true), (1,true)]
theorem cert_key4_0 : Covered key4_0 := by
  refine Or.inr ⟨(1,true),0,1,true,false,by decide,?_⟩
  decide +kernel
theorem embeds_key4_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key4_0 a).1,(key4_0 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key4_0 cert_key4_0 e p fit
def key4_1 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (1,true), (1,false), (1,false), (1,false)]
theorem cert_key4_1 : Covered key4_1 := by
  refine Or.inr ⟨(1,false),0,1,false,true,by decide,?_⟩
  decide +kernel
theorem embeds_key4_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (key4_1 a).1,(key4_1 a).2)) :
    Embeds D G :=
  embeds_profile hW T hT hO hV t hc hk hs parent adj key4_1 cert_key4_1 e p fit
end Sumner.Round48
