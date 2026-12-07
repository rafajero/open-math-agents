import TwoEnds
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open Sumner.Repeated Sumner.Round49
namespace Sumner.Round50
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj] {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {n : ℕ}
theorem selectSame (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (m : Fintype.card W+6=n) (hn : 11≤n) (cap : n≤14) (host : Fintype.card V=2*n-2)
    (hs : semi G (n-5)) (i j : W) (ij : i≠j) (b : Bool)
    (ai : ∀ q, T.Adj i q → (signed D b).Adj i q) (aj : ∀ q, T.Adj j q → (signed D b).Adj j q) :
    ∃ F : D →g G, Function.Injective F ∧ n-1≤degreeS G b (F i) ∧ n-3≤degreeS G b (F j) := by
  classical
  have sem : semi G (Fintype.card W) := by
    intro v
    obtain ⟨a,b⟩ := hs v
    exact ⟨(by omega : Fintype.card W≤n-5).trans a,(by omega : Fintype.card W≤n-5).trans b⟩
  by_cases many : 6≤(highSet G n b).card
  · obtain ⟨R,H,sub,dis,sz,s⟩ := reserveSix b hn host t many
    obtain ⟨F,inj,fi,fj⟩ := growTwoEnds ht ho t sem (by omega) i j ij b ai aj R H dis sz s
    exact ⟨F,inj,(mem_filter.mp (sub fi)).2,(by omega : n-3≤n-1).trans (mem_filter.mp (sub fj)).2⟩
  · obtain ⟨x,H,hi,count,_,fan⟩ := countHigh b hn cap host t hs
    have sz := count (by omega)
    obtain ⟨p,path,len⟩ := ht.connected.exists_path_of_dist i j
    have dist := path.length_lt
    have choose : ∃ F : D →g G, Function.Injective F ∧ F i=x ∧ F j∈H := by
      by_cases big : 13≤n
      · exact growLongFan (fun A _ t bs => Routes.finiteRoute A t bs) ht ho t sem i j ij (by omega) b ai x H
          (by simpa [big] using sz) (fun y hy => (fan y hy).1)
      · exact growFan ht ho t sem i j ij (by omega) b ai x H
          (by simpa [big] using sz) (fun y hy => (fan y hy).1)
    obtain ⟨F,inj,root,last⟩ := choose
    exact ⟨F,inj,root ▸ hi,(fan _ last).2⟩
end Sumner.Round50
