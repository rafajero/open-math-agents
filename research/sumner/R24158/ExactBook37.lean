import Rows20
import Table37
import Forest013
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H18 : Forest := ⟨3,0,3,B18⟩
private def H255 : Forest := ⟨6,141012366264324,6,B255⟩
private def H270 : Forest := ⟨6,703687441778692,6,B270⟩
private def H429 : Forest := ⟨6,703687441786880,6,B429⟩
private theorem r419466 : InPolar b37.arcs 419466 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=0) p0 sz tour dx dy arc false false B18 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=141012366264324) p1 sz tour dx dy arc true true B255 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 2),(Sum.inr 5),(Sum.inl (Sum.inl false)),(Sum.inr 0),(Sum.inr 3)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inr 1),(Sum.inr 4)]
  exact finish (D:=(attach (attach rootGraph (graph 3 0) (center false true false) false) (graph 6 141012366264324) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b37.arcs) (v:=419466) f (by decide +kernel) (by decide +kernel) p2
private theorem r419467 : InPolar b37.arcs 419467 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=0) p0 sz tour dx dy arc false false B18 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=703687441778692) p1 sz tour dx dy arc true true B270 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 2),(Sum.inr 3),(Sum.inl (Sum.inl false)),(Sum.inr 0),(Sum.inr 4)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inr 1),(Sum.inr 5)]
  exact finish (D:=(attach (attach rootGraph (graph 3 0) (center false true false) false) (graph 6 703687441778692) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b37.arcs) (v:=419467) f (by decide +kernel) (by decide +kernel) p2
private theorem r419483 : InPolar b37.arcs 419483 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=0) p0 sz tour dx dy arc false false B18 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=703687441786880) p1 sz tour dx dy arc true true B429 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 0),(Sum.inr 3),(Sum.inl (Sum.inl false)),(Sum.inr 1),(Sum.inr 4)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inr 2),(Sum.inr 5)]
  exact finish (D:=(attach (attach rootGraph (graph 3 0) (center false true false) false) (graph 6 703687441786880) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b37.arcs) (v:=419483) f (by decide +kernel) (by decide +kernel) p2
private theorem r489354 : InPolar b37.arcs 489354 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=0) p0 sz tour dx dy arc false true B18 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=141012366264324) p1 sz tour dx dy arc true true B255 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 2),(Sum.inr 5),(Sum.inl (Sum.inl false)),(Sum.inr 0),(Sum.inr 3)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inr 1),(Sum.inr 4)]
  exact finish (D:=(attach (attach rootGraph (graph 3 0) (center false true false) true) (graph 6 141012366264324) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b37.arcs) (v:=489354) f (by decide +kernel) (by decide +kernel) p2
private theorem r489355 : InPolar b37.arcs 489355 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=0) p0 sz tour dx dy arc false true B18 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=703687441778692) p1 sz tour dx dy arc true true B270 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 2),(Sum.inr 3),(Sum.inl (Sum.inl false)),(Sum.inr 0),(Sum.inr 4)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inr 1),(Sum.inr 5)]
  exact finish (D:=(attach (attach rootGraph (graph 3 0) (center false true false) true) (graph 6 703687441778692) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b37.arcs) (v:=489355) f (by decide +kernel) (by decide +kernel) p2
private theorem r489371 : InPolar b37.arcs 489371 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=0) p0 sz tour dx dy arc false true B18 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=703687441786880) p1 sz tour dx dy arc true true B429 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 0),(Sum.inr 3),(Sum.inl (Sum.inl false)),(Sum.inr 1),(Sum.inr 4)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inr 2),(Sum.inr 5)]
  exact finish (D:=(attach (attach rootGraph (graph 3 0) (center false true false) true) (graph 6 703687441786880) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b37.arcs) (v:=489371) f (by decide +kernel) (by decide +kernel) p2
private def additional := [419466,419467,419483,489354,489355,489371] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b37.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r419466 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419467 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419483 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489354 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489355 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489371 G sz t pol
open private ev checked from Table37
private theorem checked20 : check20 additional ev b37.rows=true := by decide +kernel
theorem rowBook37 (v : Nat) (hit : b37.rows.find v=some v) : AtFive b37.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b37.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
