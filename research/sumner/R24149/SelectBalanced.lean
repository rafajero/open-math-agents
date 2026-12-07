import LongFan
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Short
namespace Sumner.Round49
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj] {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {n : ℕ}

theorem selectBalanced (route6 : SixSupply) (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (m : Fintype.card W+6=n) (hn : 11≤n) (cap : n≤14) (host : Fintype.card V=2*n-2)
    (hs : semi G (n-5)) (i j : W) (ij : i≠j)
    (src : ∀ q, T.Adj i q → D.Adj i q) (snk : ∀ q, T.Adj j q → D.Adj q j) :
    ∃ F : D →g G, Function.Injective F ∧
      ((n-1≤degreeS G true (F i) ∧ n-3≤degreeS G false (F j)) ∨
       (n-1≤degreeS G false (F j) ∧ n-3≤degreeS G true (F i))) := by
  classical
  obtain ⟨b,x,H,hi,sz,fan⟩ := moderateStar hn host t
  have sem : semi G (Fintype.card W) := by
    intro v
    obtain ⟨a,b⟩ := hs v
    exact ⟨(by omega : Fintype.card W≤n-5).trans a,(by omega : Fintype.card W≤n-5).trans b⟩
  have choose (a z : W) (az : a≠z) (al : ∀ q, T.Adj a q → (signed D b).Adj a q) :
      ∃ F : D →g G, Function.Injective F ∧ F a=x ∧ F z∈H := by
    obtain ⟨p,path,len⟩ := ht.connected.exists_path_of_dist a z
    have short := path.length_lt
    by_cases big : 13≤n
    · exact growLongFan route6 ht ho t sem a z az (by omega) b al x H (by simpa [big] using sz) (fun y h => (fan y h).1)
    · exact growFan ht ho t sem a z az (by omega) b al x H (by simpa [big] using sz) (fun y h => (fan y h).1)
  cases b
  · obtain ⟨F,inj,root,last⟩ := choose j i ij.symm snk
    exact ⟨F,inj,Or.inr ⟨root ▸ hi,(fan _ last).2⟩⟩
  · obtain ⟨F,inj,root,last⟩ := choose i j ij src
    exact ⟨F,inj,Or.inl ⟨root ▸ hi,(fan _ last).2⟩⟩
end Sumner.Round49
