import Rows20
import Table39
import Forest089
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H12 : Forest := ⟨2,2048,2,B12⟩
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private def H88 : Forest := ⟨3,8388608,3,B88⟩
private def H933 : Forest := ⟨7,1829621716748288,9,B933⟩
private def H960 : Forest := ⟨7,1829621712553984,9,B960⟩
private def H969 : Forest := ⟨8,7494130534621118464,9,B969⟩
private def H970 : Forest := ⟨8,7494130551800987648,9,B970⟩
private def H1876 : Forest := ⟨7,2361183241881503401984,8,B1876⟩
private def H1880 : Forest := ⟨7,2306405959271974912,8,B1880⟩
private def H1884 : Forest := ⟨7,2305843455894489088,8,B1884⟩
private def H1887 : Forest := ⟨7,2305843455898683392,8,B1887⟩
private def H2270 : Forest := ⟨7,2361183804530809112576,9,B2270⟩
private def H2273 : Forest := ⟨7,2306406105200199680,9,B2273⟩
private def H2278 : Forest := ⟨7,577586824013154304,9,B2278⟩
private def H2280 : Forest := ⟨7,563087430125632,9,B2280⟩
private def H2851 : Forest := ⟨8,1829621717010432,10,B2851⟩
private theorem r92347 : InPolar b39.arcs 92347 := by
  apply extraCut ⟨H78,H1876,3432353263944275⟩ true
  decide +kernel
private theorem r92603 : InPolar b39.arcs 92603 := by
  apply extraCut ⟨H78,H1880,3437677954728594⟩ true
  decide +kernel
private theorem r96443 : InPolar b39.arcs 96443 := by
  apply extraCut ⟨H78,H1884,3432353263944275⟩ true
  decide +kernel
private theorem r96699 : InPolar b39.arcs 96699 := by
  apply extraCut ⟨H78,H1887,3431253753365075⟩ true
  decide +kernel
private theorem r157883 : InPolar b39.arcs 157883 := by
  apply extraCut ⟨H969,H12,9272285928166404⟩ false
  decide +kernel
private theorem r158139 : InPolar b39.arcs 158139 := by
  apply extraCut ⟨H969,H12,9271186417587204⟩ false
  decide +kernel
private theorem r161979 : InPolar b39.arcs 161979 := by
  apply extraCut ⟨H970,H12,9272251568460804⟩ false
  decide +kernel
private theorem r162235 : InPolar b39.arcs 162235 := by
  apply extraCut ⟨H970,H12,9271152057881604⟩ false
  decide +kernel
private theorem r223419 : InPolar b39.arcs 223419 := by
  apply extraCut ⟨H960,H88,8112282874712067⟩ false
  decide +kernel
private theorem r223675 : InPolar b39.arcs 223675 := by
  apply extraCut ⟨H960,H88,8111183364132867⟩ false
  decide +kernel
private theorem r227515 : InPolar b39.arcs 227515 := by
  apply extraCut ⟨H933,H88,8112248515006467⟩ false
  decide +kernel
private theorem r227771 : InPolar b39.arcs 227771 := by
  apply extraCut ⟨H933,H88,8111149004427267⟩ false
  decide +kernel
private theorem r420027 : InPolar b39.arcs 420027 := by
  apply extraCut ⟨H78,H2270,3437710166983315⟩ true
  decide +kernel
private theorem r420283 : InPolar b39.arcs 420283 := by
  apply extraCut ⟨H78,H2273,3437710166983315⟩ true
  decide +kernel
private theorem r424123 : InPolar b39.arcs 424123 := by
  apply extraCut ⟨H78,H2278,3432354337653331⟩ true
  decide +kernel
private theorem r424379 : InPolar b39.arcs 424379 := by
  apply extraCut ⟨H78,H2280,3436748093260402⟩ true
  decide +kernel
private theorem r428219 : InPolar b39.arcs 428219 := by
  apply extraCut ⟨H960,H53,8112783237353475⟩ false
  decide +kernel
private theorem r428475 : InPolar b39.arcs 428475 := by
  apply extraCut ⟨H960,H13,8112783237353475⟩ false
  decide +kernel
private theorem r432571 : InPolar b39.arcs 432571 := by
  apply extraCut ⟨H960,H78,8112748878663683⟩ false
  decide +kernel
private theorem r489659 : InPolar b39.arcs 489659 := by
  apply extraCut ⟨H2851,H12,8111373414371331⟩ false
  decide +kernel
private theorem r489915 : InPolar b39.arcs 489915 := by
  apply extraCut ⟨H2851,H12,8110273903792131⟩ false
  decide +kernel
private theorem r493755 : InPolar b39.arcs 493755 := by
  apply extraCut ⟨H933,H53,8112782163644419⟩ false
  decide +kernel
private theorem r494011 : InPolar b39.arcs 494011 := by
  apply extraCut ⟨H933,H13,8112782163644419⟩ false
  decide +kernel
private theorem r498107 : InPolar b39.arcs 498107 := by
  apply extraCut ⟨H933,H78,8112747804954627⟩ false
  decide +kernel
private def additional := [92347,92603,96443,96699,157883,158139,161979,162235,223419,223675,227515,227771,420027,420283,424123,424379,428219,428475,432571,489659,489915,493755,494011,498107] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b39.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r92347 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92603 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96443 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96699 G sz t pol
  · intro V _ _ G _ sz t pol; exact r157883 G sz t pol
  · intro V _ _ G _ sz t pol; exact r158139 G sz t pol
  · intro V _ _ G _ sz t pol; exact r161979 G sz t pol
  · intro V _ _ G _ sz t pol; exact r162235 G sz t pol
  · intro V _ _ G _ sz t pol; exact r223419 G sz t pol
  · intro V _ _ G _ sz t pol; exact r223675 G sz t pol
  · intro V _ _ G _ sz t pol; exact r227515 G sz t pol
  · intro V _ _ G _ sz t pol; exact r227771 G sz t pol
  · intro V _ _ G _ sz t pol; exact r420027 G sz t pol
  · intro V _ _ G _ sz t pol; exact r420283 G sz t pol
  · intro V _ _ G _ sz t pol; exact r424123 G sz t pol
  · intro V _ _ G _ sz t pol; exact r424379 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428219 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428475 G sz t pol
  · intro V _ _ G _ sz t pol; exact r432571 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489659 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489915 G sz t pol
  · intro V _ _ G _ sz t pol; exact r493755 G sz t pol
  · intro V _ _ G _ sz t pol; exact r494011 G sz t pol
  · intro V _ _ G _ sz t pol; exact r498107 G sz t pol
open private ev checked from Table39
private theorem checked20 : check20 additional ev b39.rows=true := by decide +kernel
theorem rowBook39 (v : Nat) (hit : b39.rows.find v=some v) : AtFive b39.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire ev checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show b39.rows.find v=some v from hit) G sz t lo ex
end Sumner.Round58
