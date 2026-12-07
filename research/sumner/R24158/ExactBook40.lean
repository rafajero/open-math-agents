import Rows20
import Table40
import Forest087
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
private def H0 : Forest := ⟨1,0,1,B0⟩
private def H1 : Forest := ⟨4,34363934720,4,B1⟩
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H5 : Forest := ⟨4,37750784,4,B5⟩
private def H12 : Forest := ⟨2,2048,2,B12⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H237 : Forest := ⟨6,576531155407341568,6,B237⟩
private def H241 : Forest := ⟨6,633353057339392,6,B241⟩
private def H259 : Forest := ⟨4,8594130944,6,B259⟩
private def H2648 : Forest := ⟨10,162298890910477701460516067608576,11,B2648⟩
private def H2649 : Forest := ⟨10,198070406292866744125145221120,11,B2649⟩
private def H2658 : Forest := ⟨10,158456355723910954852152248320,11,B2658⟩
private def H2659 : Forest := ⟨10,198070406293154974501296932864,11,B2659⟩
private def H2744 : Forest := ⟨10,162298890920505812707586422605824,11,B2744⟩
private def H2745 : Forest := ⟨10,198070416320977991195500218368,11,B2745⟩
private def H2752 : Forest := ⟨10,39623752666283304351074093056,11,B2752⟩
private def H2753 : Forest := ⟨10,48357035378803687892715520,11,B2753⟩
private def H2762 : Forest := ⟨10,162259325186246436348408398612480,11,B2762⟩
private def H2763 : Forest := ⟨10,39701123918738636220208777216,11,B2763⟩
private def H2764 : Forest := ⟨10,125728287834135557027399680,11,B2764⟩
private def H2777 : Forest := ⟨10,116068684599352587255285760,11,B2777⟩
private def H2778 : Forest := ⟨10,48357035676036865252657152,11,B2778⟩
private def H2787 : Forest := ⟨10,158504682061601632017476225024,11,B2787⟩
private def H2788 : Forest := ⟨10,158504682061313401916202420224,11,B2788⟩
private def H2789 : Forest := ⟨10,125728288122365933179111424,11,B2789⟩
private theorem r92330 : InPolar b40.arcs 92330 := by
  apply extraCut ⟨H3,H2648,20892531819119349⟩ true
  decide +kernel
private theorem r92586 : InPolar b40.arcs 92586 := by
  apply extraCut ⟨H3,H2649,20892531819119349⟩ true
  decide +kernel
private theorem r96426 : InPolar b40.arcs 96426 := by
  apply extraCut ⟨H3,H2658,20887207128335030⟩ true
  decide +kernel
private theorem r96682 : InPolar b40.arcs 96682 := by
  apply extraCut ⟨H3,H2659,20892497459413749⟩ true
  decide +kernel
private theorem r157866 : InPolar b40.arcs 157866 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=4196352) p0 sz tour dx dy arc false true B53 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=576531155407341568) p1 sz tour dx dy arc true true B237 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 2),(Sum.inl (Sum.inl false)),(Sum.inr 0),(Sum.inr 4),(Sum.inl (Sum.inr 0))] ![(Sum.inr 3),(Sum.inr 1),(Sum.inr 5),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2))]
  exact finish (D:=(attach (attach rootGraph (graph 3 4196352) (center false true false) true) (graph 6 576531155407341568) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b40.arcs) (v:=157866) f (by decide +kernel) (by decide +kernel) p2
private theorem r158122 : InPolar b40.arcs 158122 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=3) (bits:=4196352) p0 sz tour dx dy arc false true B53 (by decide)
  obtain ⟨p2⟩ := extend (k:=6) (bits:=633353057339392) p1 sz tour dx dy arc true true B241 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((Bool ⊕ Fin 3) ⊕ Fin 6) := Sum.elim ![(Sum.inl (Sum.inl true)),(Sum.inr 2),(Sum.inl (Sum.inl false)),(Sum.inr 0),(Sum.inr 4),(Sum.inl (Sum.inr 0))] ![(Sum.inr 3),(Sum.inr 1),(Sum.inr 5),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inr 2))]
  exact finish (D:=(attach (attach rootGraph (graph 3 4196352) (center false true false) true) (graph 6 633353057339392) (center (Sum.inl false) (Sum.inl true) true) true)) (E:=b40.arcs) (v:=158122) f (by decide +kernel) (by decide +kernel) p2
private theorem r161962 : InPolar b40.arcs 161962 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=4) (bits:=34363934720) p0 sz tour dx dy arc false true B1 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=1) (bits:=0) p2 sz tour dx dy arc true true B0 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 4) ⊕ Fin 4) ⊕ Fin 1) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 3))),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 4 34363934720) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 1 0) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b40.arcs) (v:=161962) f (by decide +kernel) (by decide +kernel) p3
private theorem r162218 : InPolar b40.arcs 162218 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=4) (bits:=37750784) p0 sz tour dx dy arc false true B5 (by decide)
  obtain ⟨p2⟩ := extend (k:=4) (bits:=8594130944) p1 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p3⟩ := extend (k:=1) (bits:=0) p2 sz tour dx dy arc true true B0 (by decide)
  let f : Fin 6 ⊕ Fin 5 → (((Bool ⊕ Fin 4) ⊕ Fin 4) ⊕ Fin 1) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl false))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inl true))),(Sum.inl (Sum.inl (Sum.inr 2))),(Sum.inl (Sum.inr 0))] ![(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inr 3))),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach rootGraph (graph 4 37750784) (center false true false) true) (graph 4 8594130944) (center (Sum.inl false) (Sum.inl true) false) false) (graph 1 0) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) true) true)) (E:=b40.arcs) (v:=162218) f (by decide +kernel) (by decide +kernel) p3
private theorem r223402 : InPolar b40.arcs 223402 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=2) (bits:=2048) p0 sz tour dx dy arc false true B12 (by decide)
  obtain ⟨p2⟩ := extend (k:=2) (bits:=2048) p1 sz tour dx dy arc true false B12 (by decide)
  obtain ⟨p3⟩ := extend (k:=4) (bits:=8594130944) p2 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p4⟩ := extend (k:=1) (bits:=0) p3 sz tour dx dy arc true true B0 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((((Bool ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 1) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl (Sum.inl false)))),(Sum.inl (Sum.inl (Sum.inl (Sum.inl true)))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 0))] ![(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 1)))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach (attach rootGraph (graph 2 2048) (center false true false) true) (graph 2 2048) (center (Sum.inl false) (Sum.inl true) true) false) (graph 4 8594130944) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) false) false) (graph 1 0) (center (Sum.inl (Sum.inl (Sum.inl false))) (Sum.inl (Sum.inl (Sum.inl true))) true) true)) (E:=b40.arcs) (v:=223402) f (by decide +kernel) (by decide +kernel) p4
private theorem r223658 : InPolar b40.arcs 223658 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=2) (bits:=2048) p0 sz tour dx dy arc false true B12 (by decide)
  obtain ⟨p2⟩ := extend (k:=2) (bits:=2048) p1 sz tour dx dy arc true false B12 (by decide)
  obtain ⟨p3⟩ := extend (k:=4) (bits:=8594130944) p2 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p4⟩ := extend (k:=1) (bits:=0) p3 sz tour dx dy arc true true B0 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((((Bool ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 1) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl (Sum.inl false)))),(Sum.inl (Sum.inl (Sum.inl (Sum.inl true)))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 0))] ![(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 1)))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach (attach rootGraph (graph 2 2048) (center false true false) true) (graph 2 2048) (center (Sum.inl false) (Sum.inl true) true) false) (graph 4 8594130944) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) false) false) (graph 1 0) (center (Sum.inl (Sum.inl (Sum.inl false))) (Sum.inl (Sum.inl (Sum.inl true))) true) true)) (E:=b40.arcs) (v:=223658) f (by decide +kernel) (by decide +kernel) p4
private theorem r227498 : InPolar b40.arcs 227498 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=2) (bits:=2048) p0 sz tour dx dy arc false true B12 (by decide)
  obtain ⟨p2⟩ := extend (k:=2) (bits:=2048) p1 sz tour dx dy arc true false B12 (by decide)
  obtain ⟨p3⟩ := extend (k:=4) (bits:=8594130944) p2 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p4⟩ := extend (k:=1) (bits:=0) p3 sz tour dx dy arc true true B0 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((((Bool ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 1) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl (Sum.inl false)))),(Sum.inl (Sum.inl (Sum.inl (Sum.inl true)))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 1)))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 0))] ![(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach (attach rootGraph (graph 2 2048) (center false true false) true) (graph 2 2048) (center (Sum.inl false) (Sum.inl true) true) false) (graph 4 8594130944) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) false) false) (graph 1 0) (center (Sum.inl (Sum.inl (Sum.inl false))) (Sum.inl (Sum.inl (Sum.inl true))) true) true)) (E:=b40.arcs) (v:=227498) f (by decide +kernel) (by decide +kernel) p4
private theorem r227754 : InPolar b40.arcs 227754 := by
  intro V _ _ G _ sz tour pol
  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol
  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))
  obtain ⟨p1⟩ := extend (k:=2) (bits:=2048) p0 sz tour dx dy arc false true B12 (by decide)
  obtain ⟨p2⟩ := extend (k:=2) (bits:=2048) p1 sz tour dx dy arc true false B12 (by decide)
  obtain ⟨p3⟩ := extend (k:=4) (bits:=8594130944) p2 sz tour dx dy arc false false B259 (by decide)
  obtain ⟨p4⟩ := extend (k:=1) (bits:=0) p3 sz tour dx dy arc true true B0 (by decide)
  let f : Fin 6 ⊕ Fin 5 → ((((Bool ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 1) := Sum.elim ![(Sum.inl (Sum.inl (Sum.inl (Sum.inl false)))),(Sum.inl (Sum.inl (Sum.inl (Sum.inl true)))),(Sum.inl (Sum.inr 1)),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 1)))),(Sum.inl (Sum.inl (Sum.inr 1))),(Sum.inl (Sum.inr 0))] ![(Sum.inr 0),(Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))),(Sum.inl (Sum.inl (Sum.inr 0))),(Sum.inl (Sum.inr 2)),(Sum.inl (Sum.inr 3))]
  exact finish (D:=(attach (attach (attach (attach rootGraph (graph 2 2048) (center false true false) true) (graph 2 2048) (center (Sum.inl false) (Sum.inl true) true) false) (graph 4 8594130944) (center (Sum.inl (Sum.inl false)) (Sum.inl (Sum.inl true)) false) false) (graph 1 0) (center (Sum.inl (Sum.inl (Sum.inl false))) (Sum.inl (Sum.inl (Sum.inl true))) true) true)) (E:=b40.arcs) (v:=227754) f (by decide +kernel) (by decide +kernel) p4
private theorem r420010 : InPolar b40.arcs 420010 := by
  apply extraCut ⟨H3,H2744,20892564031374070⟩ true
  decide +kernel
private theorem r420266 : InPolar b40.arcs 420266 := by
  apply extraCut ⟨H3,H2745,20892564031374070⟩ true
  decide +kernel
private theorem r424106 : InPolar b40.arcs 424106 := by
  apply extraCut ⟨H3,H2752,20891601957651157⟩ true
  decide +kernel
private theorem r424362 : InPolar b40.arcs 424362 := by
  apply extraCut ⟨H3,H2753,20891601957651157⟩ true
  decide +kernel
private theorem r428202 : InPolar b40.arcs 428202 := by
  apply extraCut ⟨H3,H2762,20888136988754647⟩ true
  decide +kernel
private theorem r428458 : InPolar b40.arcs 428458 := by
  apply extraCut ⟨H3,H2763,20892667109540565⟩ true
  decide +kernel
private theorem r432554 : InPolar b40.arcs 432554 := by
  apply extraCut ⟨H3,H2764,20892667109540565⟩ true
  decide +kernel
private theorem r489642 : InPolar b40.arcs 489642 := by
  apply extraCut ⟨H3,H2777,20887208202044086⟩ true
  decide +kernel
private theorem r489898 : InPolar b40.arcs 489898 := by
  apply extraCut ⟨H3,H2778,20891600883942101⟩ true
  decide +kernel
private theorem r493738 : InPolar b40.arcs 493738 := by
  apply extraCut ⟨H3,H2787,20888136988754647⟩ true
  decide +kernel
private theorem r493994 : InPolar b40.arcs 493994 := by
  apply extraCut ⟨H3,H2788,20888136988754647⟩ true
  decide +kernel
private theorem r498090 : InPolar b40.arcs 498090 := by
  apply extraCut ⟨H3,H2789,20892666035831509⟩ true
  decide +kernel
private def additional := [92330,92586,96426,96682,157866,158122,161962,162218,223402,223658,227498,227754,420010,420266,424106,424362,428202,428458,432554,489642,489898,493738,493994,498090] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b40.arcs j := by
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
open private ev checked from Table40
private theorem checked20 : check20 additional ev b40.rows=true := by decide +kernel
theorem rowBook40 (v : Nat) (hit : b40.rows.find v=some v) : AtFive b40.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b40.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
