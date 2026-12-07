import Rows20
import Table63
import Forest036
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H1 : Forest := ⟨4,34363934720,4,B1⟩
private def H5 : Forest := ⟨4,37750784,4,B5⟩
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H14 : Forest := ⟨4,2060,5,B14⟩
private def H16 : Forest := ⟨4,34359738368,4,B16⟩
private def H26 : Forest := ⟨4,33556484,4,B26⟩
private def H28 : Forest := ⟨4,41945088,4,B28⟩
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H71 : Forest := ⟨4,41943040,4,B71⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private def H88 : Forest := ⟨3,8388608,3,B88⟩
private def H89 : Forest := ⟨4,8404992,4,B89⟩
private def H110 : Forest := ⟨6,37750832,7,B110⟩
private def H138 : Forest := ⟨4,4196360,5,B138⟩
private def H156 : Forest := ⟨7,2305843009448577028,9,B156⟩
private def H188 : Forest := ⟨6,412316862476,7,B188⟩
private def H257 : Forest := ⟨6,34431043616,8,B257⟩
private def H373 : Forest := ⟨6,146033084448,8,B373⟩
private def H405 : Forest := ⟨6,234883076,8,B405⟩
private def H588 : Forest := ⟨6,412321056776,8,B588⟩
private def H611 : Forest := ⟨6,109119488,8,B611⟩
private def H620 : Forest := ⟨6,576601498385909760,8,B620⟩
private def H621 : Forest := ⟨7,2361759737388686376960,8,B621⟩
private def H626 : Forest := ⟨6,446680795136,8,B626⟩
private def H628 : Forest := ⟨6,446684989440,8,B628⟩
private def H629 : Forest := ⟨7,1829621716746240,8,B629⟩
private def H644 : Forest := ⟨6,34363934768,7,B644⟩
private def H651 : Forest := ⟨7,2361759842933208516608,9,B651⟩
private def H667 : Forest := ⟨7,2882444507599603712,9,B667⟩
private def H683 : Forest := ⟨7,446685120512,9,B683⟩
private def H907 : Forest := ⟨6,140746082486304,8,B907⟩
private def H917 : Forest := ⟨6,562958547552272,8,B917⟩
private def H918 : Forest := ⟨7,2306405967761246224,9,B918⟩
private def H929 : Forest := ⟨6,104859680,8,B929⟩
private def H1171 : Forest := ⟨7,996440803328,11,B1171⟩
private theorem r27035 : InPolar b63.arcs 27035 := by
  apply extraCut ⟨H626,H26,21609288892419073⟩ false
  decide +kernel
private theorem r31130 : InPolar b63.arcs 31130 := by
  apply extraCut ⟨H626,H5,19357557731167233⟩ false
  decide +kernel
private theorem r31131 : InPolar b63.arcs 31131 := by
  apply extraCut ⟨H626,H28,18231657857879041⟩ false
  decide +kernel
private theorem r39338 : InPolar b63.arcs 39338 := by
  apply extraCut ⟨H78,H651,20867689705210517⟩ true
  decide +kernel
private theorem r39339 : InPolar b63.arcs 39339 := by
  apply extraCut ⟨H626,H138,22032188485176321⟩ false
  decide +kernel
private theorem r39355 : InPolar b63.arcs 39355 := by
  apply extraCut ⟨H626,H14,22032188485176321⟩ false
  decide +kernel
private theorem r72090 : InPolar b63.arcs 72090 := by
  apply extraCut ⟨H683,H53,20483044247374850⟩ false
  decide +kernel
private theorem r72091 : InPolar b63.arcs 72091 := by
  apply extraCut ⟨H683,H13,20483044247374850⟩ false
  decide +kernel
private theorem r76186 : InPolar b63.arcs 76186 := by
  apply extraCut ⟨H629,H53,20519123047452675⟩ false
  decide +kernel
private theorem r92570 : InPolar b63.arcs 92570 := by
  apply extraCut ⟨H628,H1,19357556657425410⟩ false
  decide +kernel
private theorem r92571 : InPolar b63.arcs 92571 := by
  apply extraCut ⟨H628,H26,21609287818677250⟩ false
  decide +kernel
private theorem r96666 : InPolar b63.arcs 96666 := by
  apply extraCut ⟨H628,H5,19357556657425410⟩ false
  decide +kernel
private theorem r96667 : InPolar b63.arcs 96667 := by
  apply extraCut ⟨H628,H28,18231656784137218⟩ false
  decide +kernel
private theorem r104874 : InPolar b63.arcs 104874 := by
  apply extraCut ⟨H78,H667,20867689705210517⟩ true
  decide +kernel
private theorem r104875 : InPolar b63.arcs 104875 := by
  apply extraCut ⟨H628,H138,22032187411434498⟩ false
  decide +kernel
private theorem r104891 : InPolar b63.arcs 104891 := by
  apply extraCut ⟨H628,H14,22032187411434498⟩ false
  decide +kernel
private theorem r280203 : InPolar b63.arcs 280203 := by
  apply extraCut ⟨H907,H26,21586817623524358⟩ false
  decide +kernel
private theorem r280219 : InPolar b63.arcs 280219 := by
  apply extraCut ⟨H373,H26,21586817623524358⟩ false
  decide +kernel
private theorem r280458 : InPolar b63.arcs 280458 := by
  apply extraCut ⟨H907,H5,19337216766051334⟩ false
  decide +kernel
private theorem r280459 : InPolar b63.arcs 280459 := by
  apply extraCut ⟨H907,H28,18211316892763142⟩ false
  decide +kernel
private theorem r280474 : InPolar b63.arcs 280474 := by
  apply extraCut ⟨H373,H5,19337216766051334⟩ false
  decide +kernel
private theorem r280475 : InPolar b63.arcs 280475 := by
  apply extraCut ⟨H373,H28,18211316892763142⟩ false
  decide +kernel
private theorem r280746 : InPolar b63.arcs 280746 := by
  apply extraCut ⟨H16,H620,20868801029046933⟩ true
  decide +kernel
private theorem r280747 : InPolar b63.arcs 280747 := by
  apply extraCut ⟨H907,H138,22031020254069766⟩ false
  decide +kernel
private theorem r280763 : InPolar b63.arcs 280763 := by
  apply extraCut ⟨H907,H14,22031020254069766⟩ false
  decide +kernel
private theorem r281002 : InPolar b63.arcs 281002 := by
  apply extraCut ⟨H16,H620,20867701518467733⟩ true
  decide +kernel
private theorem r281003 : InPolar b63.arcs 281003 := by
  apply extraCut ⟨H373,H138,22031020254069766⟩ false
  decide +kernel
private theorem r281019 : InPolar b63.arcs 281019 := by
  apply extraCut ⟨H373,H14,22031020254069766⟩ false
  decide +kernel
private theorem r284299 : InPolar b63.arcs 284299 := by
  apply extraCut ⟨H644,H26,21551736329602053⟩ false
  decide +kernel
private theorem r284315 : InPolar b63.arcs 284315 := by
  apply extraCut ⟨H110,H26,21551736329602053⟩ false
  decide +kernel
private theorem r284554 : InPolar b63.arcs 284554 := by
  apply extraCut ⟨H644,H5,19302135472129029⟩ false
  decide +kernel
private theorem r284555 : InPolar b63.arcs 284555 := by
  apply extraCut ⟨H644,H28,18176235598840837⟩ false
  decide +kernel
private theorem r284570 : InPolar b63.arcs 284570 := by
  apply extraCut ⟨H110,H5,19302135472129029⟩ false
  decide +kernel
private theorem r284571 : InPolar b63.arcs 284571 := by
  apply extraCut ⟨H110,H28,18176235598840837⟩ false
  decide +kernel
private theorem r284842 : InPolar b63.arcs 284842 := by
  apply extraCut ⟨H88,H621,22029266865226422⟩ true
  decide +kernel
private theorem r284843 : InPolar b63.arcs 284843 := by
  apply extraCut ⟨H644,H138,22030023820608517⟩ false
  decide +kernel
private theorem r284859 : InPolar b63.arcs 284859 := by
  apply extraCut ⟨H644,H14,22030023820608517⟩ false
  decide +kernel
private theorem r285098 : InPolar b63.arcs 285098 := by
  apply extraCut ⟨H88,H621,22028167354647222⟩ true
  decide +kernel
private theorem r285099 : InPolar b63.arcs 285099 := by
  apply extraCut ⟨H110,H138,22030023820608517⟩ false
  decide +kernel
private theorem r285115 : InPolar b63.arcs 285115 := by
  apply extraCut ⟨H110,H14,22030023820608517⟩ false
  decide +kernel
private theorem r288923 : InPolar b63.arcs 288923 := by
  apply extraCut ⟨H257,H26,21573005007651846⟩ false
  decide +kernel
private theorem r289179 : InPolar b63.arcs 289179 := by
  apply extraCut ⟨H929,H26,21573005007651846⟩ false
  decide +kernel
private theorem r293018 : InPolar b63.arcs 293018 := by
  apply extraCut ⟨H257,H5,19321273846400006⟩ false
  decide +kernel
private theorem r293019 : InPolar b63.arcs 293019 := by
  apply extraCut ⟨H257,H28,18195373973111814⟩ false
  decide +kernel
private theorem r293274 : InPolar b63.arcs 293274 := by
  apply extraCut ⟨H929,H5,19321273846400006⟩ false
  decide +kernel
private theorem r297386 : InPolar b63.arcs 297386 := by
  apply extraCut ⟨H89,H620,20868835387736725⟩ true
  decide +kernel
private theorem r297387 : InPolar b63.arcs 297387 := by
  apply extraCut ⟨H257,H138,22031054612759558⟩ false
  decide +kernel
private theorem r297403 : InPolar b63.arcs 297403 := by
  apply extraCut ⟨H257,H14,22031054612759558⟩ false
  decide +kernel
private theorem r301482 : InPolar b63.arcs 301482 := by
  apply extraCut ⟨H71,H620,20868801029046933⟩ true
  decide +kernel
private theorem r301483 : InPolar b63.arcs 301483 := by
  apply extraCut ⟨H929,H138,22031054612759558⟩ false
  decide +kernel
private theorem r301499 : InPolar b63.arcs 301499 := by
  apply extraCut ⟨H929,H14,22031054612759558⟩ false
  decide +kernel
private theorem r349835 : InPolar b63.arcs 349835 := by
  apply extraCut ⟨H405,H26,21481370804554756⟩ false
  decide +kernel
private theorem r350378 : InPolar b63.arcs 350378 := by
  apply extraCut ⟨H156,H53,20866708303514854⟩ false
  decide +kernel
private theorem r350379 : InPolar b63.arcs 350379 := by
  apply extraCut ⟨H405,H138,22027828016483332⟩ false
  decide +kernel
private theorem r350395 : InPolar b63.arcs 350395 := by
  apply extraCut ⟨H405,H14,22027828016483332⟩ false
  decide +kernel
private theorem r354443 : InPolar b63.arcs 354443 := by
  apply extraCut ⟨H588,H26,21500441533091845⟩ false
  decide +kernel
private theorem r354459 : InPolar b63.arcs 354459 := by
  apply extraCut ⟨H188,H26,21500441533091845⟩ false
  decide +kernel
private theorem r362666 : InPolar b63.arcs 362666 := by
  apply extraCut ⟨H53,H621,22028801933968054⟩ true
  decide +kernel
private theorem r362667 : InPolar b63.arcs 362667 := by
  apply extraCut ⟨H588,H138,22028791162900485⟩ false
  decide +kernel
private theorem r362683 : InPolar b63.arcs 362683 := by
  apply extraCut ⟨H588,H14,22028791162900485⟩ false
  decide +kernel
private theorem r362922 : InPolar b63.arcs 362922 := by
  apply extraCut ⟨H13,H621,22028801933968054⟩ true
  decide +kernel
private theorem r362923 : InPolar b63.arcs 362923 := by
  apply extraCut ⟨H188,H138,22028791162900485⟩ false
  decide +kernel
private theorem r362939 : InPolar b63.arcs 362939 := by
  apply extraCut ⟨H188,H14,22028791162900485⟩ false
  decide +kernel
private theorem r367018 : InPolar b63.arcs 367018 := by
  apply extraCut ⟨H78,H621,22028767575278262⟩ true
  decide +kernel
private theorem r367019 : InPolar b63.arcs 367019 := by
  apply extraCut ⟨H611,H138,22031058907727873⟩ false
  decide +kernel
private theorem r367035 : InPolar b63.arcs 367035 := by
  apply extraCut ⟨H611,H14,22031058907727873⟩ false
  decide +kernel
private theorem r559274 : InPolar b63.arcs 559274 := by
  apply extraCut ⟨H918,H53,20868836459812070⟩ false
  decide +kernel
private theorem r559275 : InPolar b63.arcs 559275 := by
  apply extraCut ⟨H917,H138,22029920739300358⟩ false
  decide +kernel
private theorem r559291 : InPolar b63.arcs 559291 := by
  apply extraCut ⟨H917,H14,22029920739300358⟩ false
  decide +kernel
private theorem r629162 : InPolar b63.arcs 629162 := by
  apply extraCut ⟨H1171,H53,20872241298279458⟩ false
  decide +kernel
private def additional := [27035,31130,31131,39338,39339,39355,72090,72091,76186,92570,92571,96666,96667,104874,104875,104891,280203,280219,280458,280459,280474,280475,280746,280747,280763,281002,281003,281019,284299,284315,284554,284555,284570,284571,284842,284843,284859,285098,285099,285115,288923,289179,293018,293019,293274,297386,297387,297403,301482,301483,301499,349835,350378,350379,350395,354443,354459,362666,362667,362683,362922,362923,362939,367018,367019,367035,559274,559275,559291,629162] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b63.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r27035 G sz t pol
  · intro V _ _ G _ sz t pol; exact r31130 G sz t pol
  · intro V _ _ G _ sz t pol; exact r31131 G sz t pol
  · intro V _ _ G _ sz t pol; exact r39338 G sz t pol
  · intro V _ _ G _ sz t pol; exact r39339 G sz t pol
  · intro V _ _ G _ sz t pol; exact r39355 G sz t pol
  · intro V _ _ G _ sz t pol; exact r72090 G sz t pol
  · intro V _ _ G _ sz t pol; exact r72091 G sz t pol
  · intro V _ _ G _ sz t pol; exact r76186 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92570 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92571 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96666 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96667 G sz t pol
  · intro V _ _ G _ sz t pol; exact r104874 G sz t pol
  · intro V _ _ G _ sz t pol; exact r104875 G sz t pol
  · intro V _ _ G _ sz t pol; exact r104891 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280203 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280219 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280458 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280459 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280474 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280475 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280746 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280747 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280763 G sz t pol
  · intro V _ _ G _ sz t pol; exact r281002 G sz t pol
  · intro V _ _ G _ sz t pol; exact r281003 G sz t pol
  · intro V _ _ G _ sz t pol; exact r281019 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284299 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284315 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284554 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284555 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284570 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284571 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284842 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284843 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284859 G sz t pol
  · intro V _ _ G _ sz t pol; exact r285098 G sz t pol
  · intro V _ _ G _ sz t pol; exact r285099 G sz t pol
  · intro V _ _ G _ sz t pol; exact r285115 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288923 G sz t pol
  · intro V _ _ G _ sz t pol; exact r289179 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293018 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293019 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293274 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297386 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297387 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297403 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301482 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301483 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301499 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349835 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350378 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350379 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350395 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354443 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354459 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362666 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362667 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362683 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362922 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362923 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362939 G sz t pol
  · intro V _ _ G _ sz t pol; exact r367018 G sz t pol
  · intro V _ _ G _ sz t pol; exact r367019 G sz t pol
  · intro V _ _ G _ sz t pol; exact r367035 G sz t pol
  · intro V _ _ G _ sz t pol; exact r559274 G sz t pol
  · intro V _ _ G _ sz t pol; exact r559275 G sz t pol
  · intro V _ _ G _ sz t pol; exact r559291 G sz t pol
  · intro V _ _ G _ sz t pol; exact r629162 G sz t pol
open private part30 from Table63
private theorem checked20 : check20 additional part30.evidence part30.keys=true := by decide +kernel
theorem rowBook63 (v : Nat) (hit : b63.rows.find v=some v) : AtFive b63.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire part30.evidence part30.checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show part30.keys.find v=some v from hit) G sz t lo ex
end Sumner.Round58
