import SeedCore
open Finset Digraph SumnerUniversalTournamentConjecture
namespace Sumner.Round49.Routes
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev Path6 := Fin 6 ↪ Fin 6
def path (a b c d e f : Fin 6) (h : Function.Injective (![a,b,c,d,e,f] : Fin 6 → Fin 6)) : Path6 :=
  ⟨![a,b,c,d,e,f],h⟩
def arc (u : Fin 6 → Fin 6 → Bool) (i j : Fin 6) := if i<j then u i j else !(u j i)
def test (u : Fin 6 → Fin 6 → Bool) (b : Nat → Bool) (f : Path6) : Bool :=
  let e (k : Fin 5) := if b k.val then arc u (f k.castSucc) (f k.succ) else arc u (f k.succ) (f k.castSucc)
  e 0 && e 1 && e 2 && e 3 && e 4
end Sumner.Round49.Routes
