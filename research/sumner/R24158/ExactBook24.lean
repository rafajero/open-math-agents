import Rows20
import Table24
import Forest001
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H9 : Forest := ⟨6,576460786663163904,6,B9⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private theorem r288938 : InPolar b24.arcs 288938 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=6) (bits:=576460786663163904) p0 sz tour dx dy arc false false B9 (by decide)
  obtain ⟨p2⟩ := extend (k:=3) (bits:=4196352) p1 sz tour dx dy arc true true B53 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 6) ⊕ Fin 3) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 4)),(Sum.inr 0)] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 3)),(Sum.inl (Sum.inr 5)),(Sum.inr 1),(Sum.inr 2)]
  exact finish (D:=(attach (attach rootGraph (graph 6 576460786663163904) (center false true false) false) (graph 3 4196352) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b24.arcs) (v:=288938) f (by decide +kernel) (by decide +kernel) p2
private theorem r289194 : InPolar b24.arcs 289194 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=6) (bits:=576460786663163904) p0 sz tour dx dy arc false false B9 (by decide)
  obtain ⟨p2⟩ := extend (k:=3) (bits:=4196352) p1 sz tour dx dy arc true true B53 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 6) ⊕ Fin 3) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 5)),(Sum.inr 0)] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 3)),(Sum.inl (Sum.inr 4)),(Sum.inr 1),(Sum.inr 2)]
  exact finish (D:=(attach (attach rootGraph (graph 6 576460786663163904) (center false true false) false) (graph 3 4196352) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b24.arcs) (v:=289194) f (by decide +kernel) (by decide +kernel) p2
private theorem r293290 : InPolar b24.arcs 293290 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=6) (bits:=576460786663163904) p0 sz tour dx dy arc false false B9 (by decide)
  obtain ⟨p2⟩ := extend (k:=3) (bits:=4196352) p1 sz tour dx dy arc true true B53 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 6) ⊕ Fin 3) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 3)),(Sum.inl (Sum.inr 5)),(Sum.inr 0)] ![(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 4)),(Sum.inr 1),(Sum.inr 2)]
  exact finish (D:=(attach (attach rootGraph (graph 6 576460786663163904) (center false true false) false) (graph 3 4196352) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b24.arcs) (v:=293290) f (by decide +kernel) (by decide +kernel) p2
private theorem r358826 : InPolar b24.arcs 358826 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=6) (bits:=576460786663163904) p0 sz tour dx dy arc false false B9 (by decide)
  obtain ⟨p2⟩ := extend (k:=3) (bits:=4196352) p1 sz tour dx dy arc true true B53 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 6) ⊕ Fin 3) := Sum.elim ![(Sum.inl (Sum.inl false)),(Sum.inl (Sum.inl true)),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 3)),(Sum.inl (Sum.inr 5)),(Sum.inr 0)] ![(Sum.inl (Sum.inr 0)),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 4)),(Sum.inr 1),(Sum.inr 2)]
  exact finish (D:=(attach (attach rootGraph (graph 6 576460786663163904) (center false true false) false) (graph 3 4196352) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b24.arcs) (v:=358826) f (by decide +kernel) (by decide +kernel) p2
private def additional := [288938,289194,293290,358826] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b24.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r288938 G sz t pol
  · intro V _ _ G _ sz t pol; exact r289194 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293290 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358826 G sz t pol
open private ev checked from Table24
private theorem checked20 : check20 additional ev b24.rows=true := by decide +kernel
theorem rowBook24 (v : Nat) (hit : b24.rows.find v=some v) : AtFive b24.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b24.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
