import Bank00
import Bank01
import Bank02
import Bank03
import RouteBank1
import RouteBank2
import RouteBank3
open Finset Digraph SumnerUniversalTournamentConjecture
namespace Sumner.Round49.Routes
private theorem startsFalse (A : Digraph (Fin 6)) [DecidableRel A.Adj] (t : A.IsTournament) (b : ℕ → Bool) (h0 : b 0=false) :
    ∃ f : Path6, ∀ k : Fin 5, Sumner.Short.step A (b k.val) (f k.castSucc) (f k.succ) := by
  let u (i j : Fin 6) := decide (A.Adj i j)
  have any : ∃ bank : List Path6, bank.any (test u b)=true := by
    cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;> cases h4 : b 4
    · exact hit00000 u b h0 h1 h2 h3 h4
    · exact hit00001 u b h0 h1 h2 h3 h4
    · exact hit00010 u b h0 h1 h2 h3 h4
    · exact hit00011 u b h0 h1 h2 h3 h4
    · exact hit00100 u b h0 h1 h2 h3 h4
    · exact hit00101 u b h0 h1 h2 h3 h4
    · exact hit00110 u b h0 h1 h2 h3 h4
    · exact hit00111 u b h0 h1 h2 h3 h4
    · exact hit01000 u b h0 h1 h2 h3 h4
    · exact hit01001 u b h0 h1 h2 h3 h4
    · exact hit01010 u b h0 h1 h2 h3 h4
    · exact hit01011 u b h0 h1 h2 h3 h4
    · exact hit01100 u b h0 h1 h2 h3 h4
    · exact hit01101 u b h0 h1 h2 h3 h4
    · exact hit01110 u b h0 h1 h2 h3 h4
    · exact hit01111 u b h0 h1 h2 h3 h4
  obtain ⟨bank,good⟩ := any
  obtain ⟨f,_,ok⟩ := List.any_eq_true.mp good
  have sound {i j : Fin 6} (ne : i≠j) (yes : arc u i j=true) : A.Adj i j := by
    by_cases h : i<j
    · exact of_decide_eq_true (by simpa [arc,h,u] using yes)
    · exact (t.2 i j ne).mpr (by simpa [arc,h,u] using yes)
  refine ⟨f,fun k => ?_⟩
  have ne : f k.castSucc ≠ f k.succ := f.injective.ne (fun h => by have := congrArg Fin.val h; simp at this)
  have each : (if b k.val then arc u (f k.castSucc) (f k.succ) else arc u (f k.succ) (f k.castSucc))=true := by
    simp only [test,Bool.and_eq_true] at ok
    fin_cases k <;> tauto
  cases h : b k.val <;> simp only [Sumner.Short.step,h,Bool.false_eq_true,if_false,if_true] at each ⊢
  · exact sound ne.symm each
  · exact sound ne each
theorem finiteRoute (A : Digraph (Fin 6)) [DecidableRel A.Adj] (t : A.IsTournament) (b : ℕ → Bool) :
    ∃ f : Path6, ∀ k : Fin 5, Sumner.Short.step A (b k.val) (f k.castSucc) (f k.succ) := by
  cases h : b 0
  · exact startsFalse A t b h
  · let B : Digraph (Fin 6) := ⟨fun x y => A.Adj y x⟩
    let _ : DecidableRel B.Adj := fun x y => inferInstanceAs (Decidable (A.Adj y x))
    have rev : B.IsTournament := ⟨t.1, fun x y ne => t.2 y x ne.symm⟩
    obtain ⟨f,steps⟩ := startsFalse B rev (fun k => !(b k)) (by simp [h])
    exact ⟨f,fun k => by have z := steps k; cases q : b k.val <;> simpa [q,Sumner.Short.step,B] using z⟩
end Sumner.Round49.Routes
