import Rows20
import Table38
import Forest073
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H12 : Forest := ⟨2,2048,2,B12⟩
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private def H88 : Forest := ⟨3,8388608,3,B88⟩
private def H259 : Forest := ⟨4,8594130944,6,B259⟩
private def H2270 : Forest := ⟨7,2361183804530809112576,9,B2270⟩
private def H2271 : Forest := ⟨8,9671408863358194125111296,9,B2271⟩
private def H2273 : Forest := ⟨7,2306406105200199680,9,B2273⟩
private def H2274 : Forest := ⟨8,9447039406900017889280,9,B2274⟩
private def H2350 : Forest := ⟨8,6918092123627587584,11,B2350⟩
private theorem r92330 : InPolar b38.arcs 92330 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=8388608) p0 sz tour dx dy arc false true B88 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inr 0),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 1),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 8388608) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=92330) f (by decide +kernel) (by decide +kernel) p3
private theorem r92586 : InPolar b38.arcs 92586 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=8388608) p0 sz tour dx dy arc false true B88 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inr 1),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 0),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 8388608) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=92586) f (by decide +kernel) (by decide +kernel) p3
private theorem r96426 : InPolar b38.arcs 96426 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=8388608) p0 sz tour dx dy arc false true B88 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 0),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inr 1),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 8388608) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=96426) f (by decide +kernel) (by decide +kernel) p3
private theorem r96682 : InPolar b38.arcs 96682 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=8388608) p0 sz tour dx dy arc false true B88 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 1),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inr 0),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 8388608) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=96682) f (by decide +kernel) (by decide +kernel) p3
private theorem r157866 : InPolar b38.arcs 157866 := by
  apply extraCut ⟨H2271,H12,4628120477078534⟩ false
  decide +kernel
private theorem r158122 : InPolar b38.arcs 158122 := by
  apply extraCut ⟨H2271,H12,4627020966499334⟩ false
  decide +kernel
private theorem r161962 : InPolar b38.arcs 161962 := by
  apply extraCut ⟨H2274,H12,4628120477078534⟩ false
  decide +kernel
private theorem r162218 : InPolar b38.arcs 162218 := by
  apply extraCut ⟨H2274,H12,4627020966499334⟩ false
  decide +kernel
private theorem r223402 : InPolar b38.arcs 223402 := by
  apply extraCut ⟨H2270,H88,3468117423624197⟩ false
  decide +kernel
private theorem r223658 : InPolar b38.arcs 223658 := by
  apply extraCut ⟨H2270,H88,3467017913044997⟩ false
  decide +kernel
private theorem r227498 : InPolar b38.arcs 227498 := by
  apply extraCut ⟨H2273,H88,3468117423624197⟩ false
  decide +kernel
private theorem r227754 : InPolar b38.arcs 227754 := by
  apply extraCut ⟨H2273,H88,3467017913044997⟩ false
  decide +kernel
private theorem r420010 : InPolar b38.arcs 420010 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=4196352) p0 sz tour dx dy arc false true B53 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inr 0),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 1),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 4196352) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=420010) f (by decide +kernel) (by decide +kernel) p3
private theorem r420266 : InPolar b38.arcs 420266 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=4196352) p0 sz tour dx dy arc false true B53 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inr 1),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 0),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 4196352) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=420266) f (by decide +kernel) (by decide +kernel) p3
private theorem r424106 : InPolar b38.arcs 424106 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=2052) p0 sz tour dx dy arc false true B13 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inr 0),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 1),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 2052) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=424106) f (by decide +kernel) (by decide +kernel) p3
private theorem r424362 : InPolar b38.arcs 424362 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=2052) p0 sz tour dx dy arc false true B13 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=2) (bits:=2048) p2 sz tour dx dy arc true true B12 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 2) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inr 1),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inr 0),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 3 2052) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 2 2048) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b38.arcs) (v:=424362) f (by decide +kernel) (by decide +kernel) p3
private theorem r428202 : InPolar b38.arcs 428202 := by
  apply extraCut ⟨H2270,H53,3468451356282885⟩ false
  decide +kernel
private theorem r428458 : InPolar b38.arcs 428458 := by
  apply extraCut ⟨H2270,H13,3468451356282885⟩ false
  decide +kernel
private theorem r432554 : InPolar b38.arcs 432554 := by
  apply extraCut ⟨H2270,H78,3468416997593093⟩ false
  decide +kernel
private theorem r489642 : InPolar b38.arcs 489642 := by
  apply extraCut ⟨H2350,H12,3467042607009797⟩ false
  decide +kernel
private theorem r489898 : InPolar b38.arcs 489898 := by
  apply extraCut ⟨H2350,H12,3465943096430597⟩ false
  decide +kernel
private theorem r493738 : InPolar b38.arcs 493738 := by
  apply extraCut ⟨H2273,H53,3468451356282885⟩ false
  decide +kernel
private theorem r493994 : InPolar b38.arcs 493994 := by
  apply extraCut ⟨H2273,H13,3468451356282885⟩ false
  decide +kernel
private theorem r498090 : InPolar b38.arcs 498090 := by
  apply extraCut ⟨H2273,H78,3468416997593093⟩ false
  decide +kernel
private def additional := [92330,92586,96426,96682,157866,158122,161962,162218,223402,223658,227498,227754,420010,420266,424106,424362,428202,428458,432554,489642,489898,493738,493994,498090] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b38.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r92330 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92586 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96426 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96682 G sz t pol
  · intro V _ _ G _ sz t pol; exact r157866 G sz t pol
  · intro V _ _ G _ sz t pol; exact r158122 G sz t pol
  · intro V _ _ G _ sz t pol; exact r161962 G sz t pol
  · intro V _ _ G _ sz t pol; exact r162218 G sz t pol
  · intro V _ _ G _ sz t pol; exact r223402 G sz t pol
  · intro V _ _ G _ sz t pol; exact r223658 G sz t pol
  · intro V _ _ G _ sz t pol; exact r227498 G sz t pol
  · intro V _ _ G _ sz t pol; exact r227754 G sz t pol
  · intro V _ _ G _ sz t pol; exact r420010 G sz t pol
  · intro V _ _ G _ sz t pol; exact r420266 G sz t pol
  · intro V _ _ G _ sz t pol; exact r424106 G sz t pol
  · intro V _ _ G _ sz t pol; exact r424362 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428202 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428458 G sz t pol
  · intro V _ _ G _ sz t pol; exact r432554 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489642 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489898 G sz t pol
  · intro V _ _ G _ sz t pol; exact r493738 G sz t pol
  · intro V _ _ G _ sz t pol; exact r493994 G sz t pol
  · intro V _ _ G _ sz t pol; exact r498090 G sz t pol
open private ev checked from Table38
private theorem checked20 : check20 additional ev b38.rows=true := by decide +kernel
theorem rowBook38 (v : Nat) (hit : b38.rows.find v=some v) : AtFive b38.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b38.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
