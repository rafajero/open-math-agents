import Rows20
import Table35
import Forest030
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H12 : Forest := ⟨2,2048,2,B12⟩
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H259 : Forest := ⟨4,8594130944,6,B259⟩
private def H974 : Forest := ⟨8,4081421526239232,12,B974⟩
private def H975 : Forest := ⟨8,4081421530433536,12,B975⟩
private theorem r419466 : InPolar b35.arcs 419466 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=4196352) p0 sz tour dx dy arc false true B53 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 0)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 0)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 2)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 4196352) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b35.arcs) (v:=419466) f (by decide +kernel) (by decide +kernel) p3
private theorem r419467 : InPolar b35.arcs 419467 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=2052) p0 sz tour dx dy arc false true B13 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 0)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 0)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 2)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 2052) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b35.arcs) (v:=419467) f (by decide +kernel) (by decide +kernel) p3
private theorem r419483 : InPolar b35.arcs 419483 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=2052) p0 sz tour dx dy arc false true B13 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 0)),(Sum.inr 1),(Sum.inl (Sum.inl (Sum.inr 0)))] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3)),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 2)))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 2052) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b35.arcs) (v:=419483) f (by decide +kernel) (by decide +kernel) p3
private theorem r489354 : InPolar b35.arcs 489354 := by
  apply extraCut ⟨H974,H12,2858977243335684⟩ false
  decide +kernel
private theorem r489355 : InPolar b35.arcs 489355 := by
  apply extraCut ⟨H975,H12,1733077370047492⟩ false
  decide +kernel
private theorem r489371 : InPolar b35.arcs 489371 := by
  apply extraCut ⟨H975,H12,1697892999007236⟩ false
  decide +kernel
private def additional := [419466,419467,419483,489354,489355,489371] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b35.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r419466 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419467 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419483 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489354 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489355 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489371 G sz t pol
open private ev checked from Table35
private theorem checked20 : check20 additional ev b35.rows=true := by decide +kernel
theorem rowBook35 (v : Nat) (hit : b35.rows.find v=some v) : AtFive b35.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b35.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
