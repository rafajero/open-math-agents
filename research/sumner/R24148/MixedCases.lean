import MixedBridge
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round48
def mix0_0 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (3,false), (3,false)]
theorem dichotomy_mix0_0_0 : ∀ S, Obstruction mix0_0 (2,false) S →
    (S.card=4 ∧ (0,true)∈S.image mix0_0 ∧ (1,true)∈S.image mix0_0) ∨
    (S.card≤3 ∧ (3,false)∈S.image mix0_0) := by decide +kernel
theorem repair_mix0_0_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix0_0 a).1,(mix0_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix0_0 e p fit (2,false) 0 1 true (by decide) 3 false guard dichotomy_mix0_0_0
theorem dichotomy_mix0_0_1 : ∀ S, Obstruction mix0_0 (3,false) S →
    (S.card=4 ∧ (0,true)∈S.image mix0_0 ∧ (1,true)∈S.image mix0_0) ∨
    (S.card≤3 ∧ (2,false)∈S.image mix0_0) := by decide +kernel
theorem repair_mix0_0_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix0_0 a).1,(mix0_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 2).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix0_0 e p fit (3,false) 0 1 true (by decide) 2 false guard dichotomy_mix0_0_1
def mix0_1 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,true), (2,true), (3,true), (3,true)]
theorem dichotomy_mix0_1_0 : ∀ S, Obstruction mix0_1 (2,true) S →
    (S.card=4 ∧ (0,false)∈S.image mix0_1 ∧ (1,false)∈S.image mix0_1) ∨
    (S.card≤3 ∧ (3,true)∈S.image mix0_1) := by decide +kernel
theorem repair_mix0_1_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix0_1 a).1,(mix0_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix0_1 e p fit (2,true) 0 1 false (by decide) 3 true guard dichotomy_mix0_1_0
theorem dichotomy_mix0_1_1 : ∀ S, Obstruction mix0_1 (3,true) S →
    (S.card=4 ∧ (0,false)∈S.image mix0_1 ∧ (1,false)∈S.image mix0_1) ∨
    (S.card≤3 ∧ (2,true)∈S.image mix0_1) := by decide +kernel
theorem repair_mix0_1_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix0_1 a).1,(mix0_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 2).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix0_1 e p fit (3,true) 0 1 false (by decide) 2 true guard dichotomy_mix0_1_1
def mix1_0 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,false)]
theorem dichotomy_mix1_0_0 : ∀ S, Obstruction mix1_0 (1,true) S →
    (S.card=4 ∧ (0,true)∈S.image mix1_0 ∧ (2,true)∈S.image mix1_0) ∨
    (S.card≤3 ∧ (2,true)∈S.image mix1_0) := by decide +kernel
theorem repair_mix1_0_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_0 a).1,(mix1_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 2).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_0 e p fit (1,true) 0 2 true (by decide) 2 true guard dichotomy_mix1_0_0
theorem dichotomy_mix1_0_1 : ∀ S, Obstruction mix1_0 (1,true) S →
    (S.card=4 ∧ (0,true)∈S.image mix1_0 ∧ (2,true)∈S.image mix1_0) ∨
    (S.card≤3 ∧ (3,false)∈S.image mix1_0) := by decide +kernel
theorem repair_mix1_0_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_0 a).1,(mix1_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_0 e p fit (1,true) 0 2 true (by decide) 3 false guard dichotomy_mix1_0_1
theorem dichotomy_mix1_0_2 : ∀ S, Obstruction mix1_0 (2,true) S →
    (S.card=4 ∧ (0,true)∈S.image mix1_0 ∧ (1,true)∈S.image mix1_0) ∨
    (S.card≤3 ∧ (1,true)∈S.image mix1_0) := by decide +kernel
theorem repair_mix1_0_2 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_0 a).1,(mix1_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 1).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_0 e p fit (2,true) 0 1 true (by decide) 1 true guard dichotomy_mix1_0_2
theorem dichotomy_mix1_0_3 : ∀ S, Obstruction mix1_0 (2,true) S →
    (S.card=4 ∧ (0,true)∈S.image mix1_0 ∧ (1,true)∈S.image mix1_0) ∨
    (S.card≤3 ∧ (3,false)∈S.image mix1_0) := by decide +kernel
theorem repair_mix1_0_3 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_0 a).1,(mix1_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_0 e p fit (2,true) 0 1 true (by decide) 3 false guard dichotomy_mix1_0_3
def mix1_1 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (1,false), (2,false), (2,false), (3,true)]
theorem dichotomy_mix1_1_0 : ∀ S, Obstruction mix1_1 (1,false) S →
    (S.card=4 ∧ (0,false)∈S.image mix1_1 ∧ (2,false)∈S.image mix1_1) ∨
    (S.card≤3 ∧ (2,false)∈S.image mix1_1) := by decide +kernel
theorem repair_mix1_1_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_1 a).1,(mix1_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 2).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_1 e p fit (1,false) 0 2 false (by decide) 2 false guard dichotomy_mix1_1_0
theorem dichotomy_mix1_1_1 : ∀ S, Obstruction mix1_1 (1,false) S →
    (S.card=4 ∧ (0,false)∈S.image mix1_1 ∧ (2,false)∈S.image mix1_1) ∨
    (S.card≤3 ∧ (3,true)∈S.image mix1_1) := by decide +kernel
theorem repair_mix1_1_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_1 a).1,(mix1_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_1 e p fit (1,false) 0 2 false (by decide) 3 true guard dichotomy_mix1_1_1
theorem dichotomy_mix1_1_2 : ∀ S, Obstruction mix1_1 (2,false) S →
    (S.card=4 ∧ (0,false)∈S.image mix1_1 ∧ (1,false)∈S.image mix1_1) ∨
    (S.card≤3 ∧ (1,false)∈S.image mix1_1) := by decide +kernel
theorem repair_mix1_1_2 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_1 a).1,(mix1_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 1).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_1 e p fit (2,false) 0 1 false (by decide) 1 false guard dichotomy_mix1_1_2
theorem dichotomy_mix1_1_3 : ∀ S, Obstruction mix1_1 (2,false) S →
    (S.card=4 ∧ (0,false)∈S.image mix1_1 ∧ (1,false)∈S.image mix1_1) ∨
    (S.card≤3 ∧ (3,true)∈S.image mix1_1) := by decide +kernel
theorem repair_mix1_1_3 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_1 a).1,(mix1_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix1_1 e p fit (2,false) 0 1 false (by decide) 3 true guard dichotomy_mix1_1_3
def mix2_0 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,false)]
theorem dichotomy_mix2_0_0 : ∀ S, Obstruction mix2_0 (1,true) S →
    (S.card=4 ∧ (2,false)∈S.image mix2_0 ∧ (3,false)∈S.image mix2_0) ∨
    (S.card≤3 ∧ (0,true)∈S.image mix2_0) := by decide +kernel
theorem repair_mix2_0_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_0 a).1,(mix2_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 0).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_0 e p fit (1,true) 2 3 false (by decide) 0 true guard dichotomy_mix2_0_0
theorem dichotomy_mix2_0_1 : ∀ S, Obstruction mix2_0 (1,true) S →
    (S.card=4 ∧ (2,false)∈S.image mix2_0 ∧ (3,false)∈S.image mix2_0) ∨
    (S.card≤3 ∧ (3,false)∈S.image mix2_0) := by decide +kernel
theorem repair_mix2_0_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_0 a).1,(mix2_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_0 e p fit (1,true) 2 3 false (by decide) 3 false guard dichotomy_mix2_0_1
theorem dichotomy_mix2_0_2 : ∀ S, Obstruction mix2_0 (3,false) S →
    (S.card=4 ∧ (0,true)∈S.image mix2_0 ∧ (1,true)∈S.image mix2_0) ∨
    (S.card≤3 ∧ (1,true)∈S.image mix2_0) := by decide +kernel
theorem repair_mix2_0_2 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_0 a).1,(mix2_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 1).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_0 e p fit (3,false) 0 1 true (by decide) 1 true guard dichotomy_mix2_0_2
theorem dichotomy_mix2_0_3 : ∀ S, Obstruction mix2_0 (3,false) S →
    (S.card=4 ∧ (0,true)∈S.image mix2_0 ∧ (1,true)∈S.image mix2_0) ∨
    (S.card≤3 ∧ (2,false)∈S.image mix2_0) := by decide +kernel
theorem repair_mix2_0_3 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_0 a).1,(mix2_0 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 2).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_0 e p fit (3,false) 0 1 true (by decide) 2 false guard dichotomy_mix2_0_3
def mix2_1 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (1,false), (2,true), (3,true), (3,true)]
theorem dichotomy_mix2_1_0 : ∀ S, Obstruction mix2_1 (1,false) S →
    (S.card=4 ∧ (2,true)∈S.image mix2_1 ∧ (3,true)∈S.image mix2_1) ∨
    (S.card≤3 ∧ (0,false)∈S.image mix2_1) := by decide +kernel
theorem repair_mix2_1_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_1 a).1,(mix2_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 0).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_1 e p fit (1,false) 2 3 true (by decide) 0 false guard dichotomy_mix2_1_0
theorem dichotomy_mix2_1_1 : ∀ S, Obstruction mix2_1 (1,false) S →
    (S.card=4 ∧ (2,true)∈S.image mix2_1 ∧ (3,true)∈S.image mix2_1) ∨
    (S.card≤3 ∧ (3,true)∈S.image mix2_1) := by decide +kernel
theorem repair_mix2_1_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_1 a).1,(mix2_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 3).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_1 e p fit (1,false) 2 3 true (by decide) 3 true guard dichotomy_mix2_1_1
theorem dichotomy_mix2_1_2 : ∀ S, Obstruction mix2_1 (3,true) S →
    (S.card=4 ∧ (0,false)∈S.image mix2_1 ∧ (1,false)∈S.image mix2_1) ∨
    (S.card≤3 ∧ (1,false)∈S.image mix2_1) := by decide +kernel
theorem repair_mix2_1_2 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_1 a).1,(mix2_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 1).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G false).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_1 e p fit (3,true) 0 1 false (by decide) 1 false guard dichotomy_mix2_1_2
theorem dichotomy_mix2_1_3 : ∀ S, Obstruction mix2_1 (3,true) S →
    (S.card=4 ∧ (0,false)∈S.image mix2_1 ∧ (1,false)∈S.image mix2_1) ∨
    (S.card≤3 ∧ (2,true)∈S.image mix2_1) := by decide +kernel
theorem repair_mix2_1_3 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix2_1 a).1,(mix2_1 a).2))
    (guard : (∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 2).val) ∨
       (∀ v, n-4 ≤ (univ.filter ((signed G true).Adj v)).card)) :
    Embeds D G :=
  embeds_mixed_six hW T hT hO hV t hc hk hs parent adj mix2_1 e p fit (3,true) 0 1 false (by decide) 2 true guard dichotomy_mix2_1_3
end Sumner.Round48
