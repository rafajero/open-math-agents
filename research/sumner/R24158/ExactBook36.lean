import Rows20
import Table36
import Forest033
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H12 : Forest := ⟨2,2048,2,B12⟩
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private def H259 : Forest := ⟨4,8594130944,6,B259⟩
private def H1071 : Forest := ⟨8,4081421522044932,12,B1071⟩
private def H1072 : Forest := ⟨8,9518519942034371905536,12,B1072⟩
private theorem r419466 : InPolar b36.arcs 419466 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=2052) p0 sz tour dx dy arc false true B13 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inl (Sum.inr 0)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 0)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 1)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 2052) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b36.arcs) (v:=419466) f (by decide +kernel) (by decide +kernel) p3
private theorem r419467 : InPolar b36.arcs 419467 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=10240) p0 sz tour dx dy arc false true B78 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 0)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 1)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 2)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 10240) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b36.arcs) (v:=419467) f (by decide +kernel) (by decide +kernel) p3
private theorem r419482 : InPolar b36.arcs 419482 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=2052) p0 sz tour dx dy arc false true B13 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inl (Sum.inr 0)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 0)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 1)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 2052) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b36.arcs) (v:=419482) f (by decide +kernel) (by decide +kernel) p3
private theorem r419483 : InPolar b36.arcs 419483 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=10240) p0 sz tour dx dy arc false true B78 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 0)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 1)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 2)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 10240) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b36.arcs) (v:=419483) f (by decide +kernel) (by decide +kernel) p3
private theorem r489354 : InPolar b36.arcs 489354 := by
  apply extraCut ⟨H1071,H12,2858977243335684⟩ false
  decide +kernel
private theorem r489355 : InPolar b36.arcs 489355 := by
  apply extraCut ⟨H1072,H12,9612106995434498⟩ false
  decide +kernel
private theorem r489370 : InPolar b36.arcs 489370 := by
  apply extraCut ⟨H1071,H12,2823792872295428⟩ false
  decide +kernel
private theorem r489371 : InPolar b36.arcs 489371 := by
  apply extraCut ⟨H1072,H12,9576922624394242⟩ false
  decide +kernel
private def additional := [419466,419467,419482,419483,489354,489355,489370,489371] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b36.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r419466 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419467 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419482 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419483 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489354 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489355 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489370 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489371 G sz t pol
open private ev checked from Table36
private theorem checked20 : check20 additional ev b36.rows=true := by decide +kernel
theorem rowBook36 (v : Nat) (hit : b36.rows.find v=some v) : AtFive b36.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b36.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
