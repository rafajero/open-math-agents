import BudgetHall
import CopyBridge
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open Sumner.Repeated Sumner.Short Sumner.Round49 Sumner.Eight
namespace Sumner.Round53
variable {P L V W : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {n : ℕ}
theorem pathIn (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (hc : Fintype.card W+5=n) (hn : n≤11) (hs : semi G (n-5)) (H : Finset V)
    (large : 6≤H.card) {i j : W} (p : T.Walk i j)
    (ip : p.IsPath) (len : p.length=T.dist i j) :
    ∃ f : Copy D G, ∀ w∈p.support, f.val w∈H := by
  classical
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  have sz := ip.length_lt
  obtain ⟨g,mem,inj,edges⟩ := tailSix (fun A _ ta bs => Routes.finiteRoute A ta bs) t _ large bits
  have semiCore : semi G (Fintype.card W) := by simpa [show n-5=Fintype.card W by omega] using hs
  obtain ⟨f,fi,ext⟩ := growPath ht ho semiCore i j p len g
    (fun k hk l hl e => inj k (by omega) l (by omega) e) (fun k hk => edges k (by omega))
  refine ⟨⟨f,fi⟩,fun w hw => ?_⟩
  obtain ⟨k,e,bound⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  change f w∈_
  rw [ext w hw,←e,radial ht.connected p len bound]
  exact mem k (by omega)

theorem wholeIn (tree : IsOrientedTree C) (t : G.IsTournament)
    (hc : Fintype.card P+5=n) (hn : 10≤n) (H : Finset V) (enough : 3*Fintype.card P-3≤Fintype.card ↥H) :
    ∃ f : Copy C G, ∀ w, f.val w∈H := by
  classical
  let A : Digraph ↥H := ⟨fun x y => G.Adj x.val y.val⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y ne => t.2 _ _ (fun h => ne (Subtype.ext h))⟩
  obtain ⟨T,ht,ho⟩ := tree
  obtain ⟨g,gi⟩ := OMAPort_Sumner.SumnerFC.q31 C ht ho (by omega) A enough atour
  exact ⟨⟨⟨fun x => (g x).val,fun {_ _} e => g.map_adj' e⟩,fun _ _ eq => gi (Subtype.ext eq)⟩,fun w => (g w).property⟩

end Sumner.Round53
