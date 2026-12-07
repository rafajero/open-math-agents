import Rows20
import Table25
import Forest002
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H9 : Forest := ⟨6,576460786663163904,6,B9⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private theorem r288955 : InPolar b25.arcs 288955 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=10240) p0 sz tour dx dy arc true false B78 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=576460786663163904) p1 sz tour dx dy arc false false B9 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inr 0),(Sum.inr 2),(Sum.inr 4),(Sum.inl (Sum.inr 1))] ![(Sum.inr 1),(Sum.inr 3),(Sum.inr 5),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2))]
  exact finish (D:=(attach (attach rootGraph (graph 3 10240) (center false true true) false) (graph 6 576460786663163904) (center (Sum.inl false) (Sum.inl true) false) false)) (E:=b25.arcs) (v:=288955) f (by decide +kernel) (by decide +kernel) p2
private theorem r289211 : InPolar b25.arcs 289211 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=10240) p0 sz tour dx dy arc true false B78 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=576460786663163904) p1 sz tour dx dy arc false false B9 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inr 0),(Sum.inr 2),(Sum.inr 5),(Sum.inl (Sum.inr 1))] ![(Sum.inr 1),(Sum.inr 3),(Sum.inr 4),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2))]
  exact finish (D:=(attach (attach rootGraph (graph 3 10240) (center false true true) false) (graph 6 576460786663163904) (center (Sum.inl false) (Sum.inl true) false) false)) (E:=b25.arcs) (v:=289211) f (by decide +kernel) (by decide +kernel) p2
private theorem r293307 : InPolar b25.arcs 293307 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=10240) p0 sz tour dx dy arc true false B78 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=576460786663163904) p1 sz tour dx dy arc false false B9 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inr 0),(Sum.inr 3),(Sum.inr 5),(Sum.inl (Sum.inr 1))] ![(Sum.inr 1),(Sum.inr 2),(Sum.inr 4),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2))]
  exact finish (D:=(attach (attach rootGraph (graph 3 10240) (center false true true) false) (graph 6 576460786663163904) (center (Sum.inl false) (Sum.inl true) false) false)) (E:=b25.arcs) (v:=293307) f (by decide +kernel) (by decide +kernel) p2
private theorem r358843 : InPolar b25.arcs 358843 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=10240) p0 sz tour dx dy arc true false B78 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=576460786663163904) p1 sz tour dx dy arc false false B9 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inr 1),(Sum.inr 3),(Sum.inr 5),(Sum.inl (Sum.inr 1))] ![(Sum.inr 0),(Sum.inr 2),(Sum.inr 4),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2))]
  exact finish (D:=(attach (attach rootGraph (graph 3 10240) (center false true true) false) (graph 6 576460786663163904) (center (Sum.inl false) (Sum.inl true) false) false)) (E:=b25.arcs) (v:=358843) f (by decide +kernel) (by decide +kernel) p2
private def additional := [288955,289211,293307,358843] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b25.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r288955 G sz t pol
  · intro V _ _ G _ sz t pol; exact r289211 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293307 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358843 G sz t pol
open private ev checked from Table25
private theorem checked20 : check20 additional ev b25.rows=true := by decide +kernel
theorem rowBook25 (v : Nat) (hit : b25.rows.find v=some v) : AtFive b25.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b25.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
