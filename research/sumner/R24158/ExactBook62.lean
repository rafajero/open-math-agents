import Rows20
import Table62
import Forest158
open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56
namespace Sumner.Round58
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def H0 : Forest := ⟨1,0,1,B0⟩
private def H1 : Forest := ⟨4,34363934720,4,B1⟩
private def H3 : Forest := ⟨0,0,0,B3⟩
private def H5 : Forest := ⟨4,37750784,4,B5⟩
private def H13 : Forest := ⟨3,2052,3,B13⟩
private def H14 : Forest := ⟨4,2060,5,B14⟩
private def H17 : Forest := ⟨2,0,2,B17⟩
private def H21 : Forest := ⟨6,34565261312,8,B21⟩
private def H26 : Forest := ⟨4,33556484,4,B26⟩
private def H28 : Forest := ⟨4,41945088,4,B28⟩
private def H34 : Forest := ⟨6,562949953423388,8,B34⟩
private def H71 : Forest := ⟨4,41943040,4,B71⟩
private def H78 : Forest := ⟨3,10240,4,B78⟩
private def H89 : Forest := ⟨4,8404992,4,B89⟩
private def H138 : Forest := ⟨4,4196360,5,B138⟩
private def H139 : Forest := ⟨6,562949957617688,7,B139⟩
private def H188 : Forest := ⟨6,412316862476,7,B188⟩
private def H257 : Forest := ⟨6,34431043616,8,B257⟩
private def H272 : Forest := ⟨6,239077376,9,B272⟩
private def H311 : Forest := ⟨6,576460898336507904,9,B311⟩
private def H312 : Forest := ⟨7,2361183839586336374784,9,B312⟩
private def H317 : Forest := ⟨6,563095986505728,9,B317⟩
private def H318 : Forest := ⟨7,2306441160727461888,9,B318⟩
private def H382 : Forest := ⟨7,1688995893348352,11,B382⟩
private def H929 : Forest := ⟨6,104859680,8,B929⟩
private def H1073 : Forest := ⟨9,48357032784585613664847876,10,B1073⟩
private def H1298 : Forest := ⟨6,141020960393216,8,B1298⟩
private def H1372 : Forest := ⟨6,243271680,9,B1372⟩
private def H1379 : Forest := ⟨6,420910991360,9,B1379⟩
private def H1717 : Forest := ⟨9,30695382279665068539904,9,B1717⟩
private def H1718 : Forest := ⟨8,7493989814371354624,9,B1718⟩
private def H1719 : Forest := ⟨9,30695382279665064347648,10,B1719⟩
private def H1720 : Forest := ⟨9,30695382279665060153348,9,B1720⟩
private def H3133 : Forest := ⟨10,125728287545905455753594880,11,B3133⟩
private def H3153 : Forest := ⟨10,117265807385063528956168192,11,B3153⟩
private def H3829 : Forest := ⟨10,198070406287966686993312647168,11,B3829⟩
private def H3830 : Forest := ⟨10,198070406287966686993316841472,11,B3830⟩
private def H5056 : Forest := ⟨10,125728285817508103567966208,10,B5056⟩
private def H5057 : Forest := ⟨10,125728285817508086388113408,10,B5057⟩
private theorem r10378 : InPolar b62.arcs 10378 := by
  apply extraCut ⟨H312,H13,19284376855057414⟩ false
  decide +kernel
private theorem r10379 : InPolar b62.arcs 10379 := by
  apply extraCut ⟨H312,H78,20410276795388934⟩ false
  decide +kernel
private theorem r14474 : InPolar b62.arcs 14474 := by
  apply extraCut ⟨H311,H89,20374507233054725⟩ false
  decide +kernel
private theorem r14475 : InPolar b62.arcs 14475 := by
  apply extraCut ⟨H311,H71,21500407173386245⟩ false
  decide +kernel
private theorem r26762 : InPolar b62.arcs 26762 := by
  apply extraCut ⟨H311,H1,21500441533091845⟩ false
  decide +kernel
private theorem r26763 : InPolar b62.arcs 26763 := by
  apply extraCut ⟨H311,H5,21500441533091845⟩ false
  decide +kernel
private theorem r30858 : InPolar b62.arcs 30858 := by
  apply extraCut ⟨H311,H26,19248710371840005⟩ false
  decide +kernel
private theorem r30859 : InPolar b62.arcs 30859 := by
  apply extraCut ⟨H311,H28,21500407173386245⟩ false
  decide +kernel
private theorem r34987 : InPolar b62.arcs 34987 := by
  apply extraCut ⟨H311,H14,21993606790844421⟩ false
  decide +kernel
private theorem r35003 : InPolar b62.arcs 35003 := by
  apply extraCut ⟨H3,H3133,29012320190137011⟩ true
  decide +kernel
private theorem r71818 : InPolar b62.arcs 71818 := by
  apply extraCut ⟨H382,H13,19248298054979589⟩ false
  decide +kernel
private theorem r71819 : InPolar b62.arcs 71819 := by
  apply extraCut ⟨H382,H78,20374197995311109⟩ false
  decide +kernel
private theorem r75914 : InPolar b62.arcs 75914 := by
  apply extraCut ⟨H318,H13,19284376855057414⟩ false
  decide +kernel
private theorem r75915 : InPolar b62.arcs 75915 := by
  apply extraCut ⟨H318,H78,20410276795388934⟩ false
  decide +kernel
private theorem r92298 : InPolar b62.arcs 92298 := by
  apply extraCut ⟨H317,H1,21500441533091845⟩ false
  decide +kernel
private theorem r92299 : InPolar b62.arcs 92299 := by
  apply extraCut ⟨H317,H5,21500441533091845⟩ false
  decide +kernel
private theorem r96394 : InPolar b62.arcs 96394 := by
  apply extraCut ⟨H317,H26,19248710371840005⟩ false
  decide +kernel
private theorem r96395 : InPolar b62.arcs 96395 := by
  apply extraCut ⟨H317,H28,21500407173386245⟩ false
  decide +kernel
private theorem r100522 : InPolar b62.arcs 100522 := by
  apply extraCut ⟨H317,H138,20867706884034565⟩ false
  decide +kernel
private theorem r100523 : InPolar b62.arcs 100523 := by
  apply extraCut ⟨H317,H14,21993606790844421⟩ false
  decide +kernel
private theorem r100539 : InPolar b62.arcs 100539 := by
  apply extraCut ⟨H3,H3153,29012322337522325⟩ true
  decide +kernel
private theorem r280218 : InPolar b62.arcs 280218 := by
  apply extraCut ⟨H139,H1,21622001996661764⟩ false
  decide +kernel
private theorem r280219 : InPolar b62.arcs 280219 := by
  apply extraCut ⟨H139,H5,21622001996661764⟩ false
  decide +kernel
private theorem r280474 : InPolar b62.arcs 280474 := by
  apply extraCut ⟨H139,H26,19372401139188740⟩ false
  decide +kernel
private theorem r280475 : InPolar b62.arcs 280475 := by
  apply extraCut ⟨H139,H28,21620902485066756⟩ false
  decide +kernel
private theorem r281003 : InPolar b62.arcs 281003 := by
  apply extraCut ⟨H139,H14,21996935394690052⟩ false
  decide +kernel
private theorem r281019 : InPolar b62.arcs 281019 := by
  apply extraCut ⟨H17,H1718,26687416745722451⟩ true
  decide +kernel
private theorem r284298 : InPolar b62.arcs 284298 := by
  apply extraCut ⟨H21,H1,21481369730812933⟩ false
  decide +kernel
private theorem r284299 : InPolar b62.arcs 284299 := by
  apply extraCut ⟨H21,H5,21481369730812933⟩ false
  decide +kernel
private theorem r284314 : InPolar b62.arcs 284314 := by
  apply extraCut ⟨H34,H1,21622036356400131⟩ false
  decide +kernel
private theorem r284315 : InPolar b62.arcs 284315 := by
  apply extraCut ⟨H34,H5,21622036356400131⟩ false
  decide +kernel
private theorem r284554 : InPolar b62.arcs 284554 := by
  apply extraCut ⟨H21,H26,19231768873339909⟩ false
  decide +kernel
private theorem r284555 : InPolar b62.arcs 284555 := by
  apply extraCut ⟨H21,H28,21480270219217925⟩ false
  decide +kernel
private theorem r284570 : InPolar b62.arcs 284570 := by
  apply extraCut ⟨H34,H26,19372435498927107⟩ false
  decide +kernel
private theorem r284571 : InPolar b62.arcs 284571 := by
  apply extraCut ⟨H34,H28,21620936844805123⟩ false
  decide +kernel
private theorem r284843 : InPolar b62.arcs 284843 := by
  apply extraCut ⟨H21,H14,21992642570685445⟩ false
  decide +kernel
private theorem r284859 : InPolar b62.arcs 284859 := by
  apply extraCut ⟨H0,H1717,27851181117833844⟩ true
  decide +kernel
private theorem r285099 : InPolar b62.arcs 285099 := by
  apply extraCut ⟨H34,H14,21996969754428419⟩ false
  decide +kernel
private theorem r285115 : InPolar b62.arcs 285115 := by
  apply extraCut ⟨H0,H1717,27850081607254644⟩ true
  decide +kernel
private theorem r288906 : InPolar b62.arcs 288906 := by
  apply extraCut ⟨H1298,H1,21500440459350022⟩ false
  decide +kernel
private theorem r288907 : InPolar b62.arcs 288907 := by
  apply extraCut ⟨H1298,H5,21500440459350022⟩ false
  decide +kernel
private theorem r288922 : InPolar b62.arcs 288922 := by
  apply extraCut ⟨H257,H1,21605992501873669⟩ false
  decide +kernel
private theorem r288923 : InPolar b62.arcs 288923 := by
  apply extraCut ⟨H257,H5,21605992501873669⟩ false
  decide +kernel
private theorem r289178 : InPolar b62.arcs 289178 := by
  apply extraCut ⟨H188,H1,21609288892417027⟩ false
  decide +kernel
private theorem r289179 : InPolar b62.arcs 289179 := by
  apply extraCut ⟨H188,H5,21609288892417027⟩ false
  decide +kernel
private theorem r293002 : InPolar b62.arcs 293002 := by
  apply extraCut ⟨H1298,H26,19248709298098182⟩ false
  decide +kernel
private theorem r293003 : InPolar b62.arcs 293003 := by
  apply extraCut ⟨H1298,H28,21500406099644422⟩ false
  decide +kernel
private theorem r293018 : InPolar b62.arcs 293018 := by
  apply extraCut ⟨H257,H26,19354261340621829⟩ false
  decide +kernel
private theorem r293019 : InPolar b62.arcs 293019 := by
  apply extraCut ⟨H257,H28,21605958142168069⟩ false
  decide +kernel
private theorem r293274 : InPolar b62.arcs 293274 := by
  apply extraCut ⟨H188,H26,19357557731165187⟩ false
  decide +kernel
private theorem r297131 : InPolar b62.arcs 297131 := by
  apply extraCut ⟨H1298,H14,21993605717102598⟩ false
  decide +kernel
private theorem r297147 : InPolar b62.arcs 297147 := by
  apply extraCut ⟨H0,H1719,27851215476523636⟩ true
  decide +kernel
private theorem r297387 : InPolar b62.arcs 297387 := by
  apply extraCut ⟨H257,H14,21996903178243077⟩ false
  decide +kernel
private theorem r297403 : InPolar b62.arcs 297403 := by
  apply extraCut ⟨H0,H1720,27851215476523636⟩ true
  decide +kernel
private theorem r301483 : InPolar b62.arcs 301483 := by
  apply extraCut ⟨H188,H14,21997004113118211⟩ false
  decide +kernel
private theorem r301499 : InPolar b62.arcs 301499 := by
  apply extraCut ⟨H0,H1073,24374731414766097⟩ true
  decide +kernel
private theorem r349834 : InPolar b62.arcs 349834 := by
  apply extraCut ⟨H272,H1,21481370804554756⟩ false
  decide +kernel
private theorem r349835 : InPolar b62.arcs 349835 := by
  apply extraCut ⟨H272,H5,21481370804554756⟩ false
  decide +kernel
private theorem r349850 : InPolar b62.arcs 349850 := by
  apply extraCut ⟨H1372,H1,21446186433514500⟩ false
  decide +kernel
private theorem r349851 : InPolar b62.arcs 349851 := by
  apply extraCut ⟨H1372,H5,21446186433514500⟩ false
  decide +kernel
private theorem r350379 : InPolar b62.arcs 350379 := by
  apply extraCut ⟨H272,H14,21992643644427268⟩ false
  decide +kernel
private theorem r350395 : InPolar b62.arcs 350395 := by
  apply extraCut ⟨H3829,H3,11542849465093350⟩ false
  decide +kernel
private theorem r350635 : InPolar b62.arcs 350635 := by
  apply extraCut ⟨H1372,H14,21991544133848068⟩ false
  decide +kernel
private theorem r350651 : InPolar b62.arcs 350651 := by
  apply extraCut ⟨H3830,H3,11548347028474914⟩ false
  decide +kernel
private theorem r354442 : InPolar b62.arcs 354442 := by
  apply extraCut ⟨H1379,H1,21500441533091845⟩ false
  decide +kernel
private theorem r354443 : InPolar b62.arcs 354443 := by
  apply extraCut ⟨H1379,H5,21500441533091845⟩ false
  decide +kernel
private theorem r354458 : InPolar b62.arcs 354458 := by
  apply extraCut ⟨H929,H1,21605993575615492⟩ false
  decide +kernel
private theorem r354459 : InPolar b62.arcs 354459 := by
  apply extraCut ⟨H929,H5,21605993575615492⟩ false
  decide +kernel
private theorem r362667 : InPolar b62.arcs 362667 := by
  apply extraCut ⟨H1379,H14,21993606790844421⟩ false
  decide +kernel
private theorem r362683 : InPolar b62.arcs 362683 := by
  apply extraCut ⟨H3,H5056,29013449767584405⟩ true
  decide +kernel
private theorem r362923 : InPolar b62.arcs 362923 := by
  apply extraCut ⟨H929,H14,21996904251984900⟩ false
  decide +kernel
private theorem r362939 : InPolar b62.arcs 362939 := by
  apply extraCut ⟨H3,H5057,29013449767584405⟩ true
  decide +kernel
private def additional := [10378,10379,14474,14475,26762,26763,30858,30859,34987,35003,71818,71819,75914,75915,92298,92299,96394,96395,100522,100523,100539,280218,280219,280474,280475,281003,281019,284298,284299,284314,284315,284554,284555,284570,284571,284843,284859,285099,285115,288906,288907,288922,288923,289178,289179,293002,293003,293018,293019,293274,297131,297147,297387,297403,301483,301499,349834,349835,349850,349851,350379,350395,350635,350651,354442,354443,354458,354459,362667,362683,362923,362939] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b62.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r10378 G sz t pol
  · intro V _ _ G _ sz t pol; exact r10379 G sz t pol
  · intro V _ _ G _ sz t pol; exact r14474 G sz t pol
  · intro V _ _ G _ sz t pol; exact r14475 G sz t pol
  · intro V _ _ G _ sz t pol; exact r26762 G sz t pol
  · intro V _ _ G _ sz t pol; exact r26763 G sz t pol
  · intro V _ _ G _ sz t pol; exact r30858 G sz t pol
  · intro V _ _ G _ sz t pol; exact r30859 G sz t pol
  · intro V _ _ G _ sz t pol; exact r34987 G sz t pol
  · intro V _ _ G _ sz t pol; exact r35003 G sz t pol
  · intro V _ _ G _ sz t pol; exact r71818 G sz t pol
  · intro V _ _ G _ sz t pol; exact r71819 G sz t pol
  · intro V _ _ G _ sz t pol; exact r75914 G sz t pol
  · intro V _ _ G _ sz t pol; exact r75915 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92298 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92299 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96394 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96395 G sz t pol
  · intro V _ _ G _ sz t pol; exact r100522 G sz t pol
  · intro V _ _ G _ sz t pol; exact r100523 G sz t pol
  · intro V _ _ G _ sz t pol; exact r100539 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280218 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280219 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280474 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280475 G sz t pol
  · intro V _ _ G _ sz t pol; exact r281003 G sz t pol
  · intro V _ _ G _ sz t pol; exact r281019 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284298 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284299 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284314 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284315 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284554 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284555 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284570 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284571 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284843 G sz t pol
  · intro V _ _ G _ sz t pol; exact r284859 G sz t pol
  · intro V _ _ G _ sz t pol; exact r285099 G sz t pol
  · intro V _ _ G _ sz t pol; exact r285115 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288906 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288907 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288922 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288923 G sz t pol
  · intro V _ _ G _ sz t pol; exact r289178 G sz t pol
  · intro V _ _ G _ sz t pol; exact r289179 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293002 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293003 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293018 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293019 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293274 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297131 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297147 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297387 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297403 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301483 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301499 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349834 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349835 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349850 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349851 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350379 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350395 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350635 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350651 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354442 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354443 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354458 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354459 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362667 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362683 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362923 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362939 G sz t pol
open private part30 from Table62
private theorem checked20 : check20 additional part30.evidence part30.keys=true := by decide +kernel
theorem rowBook62 (v : Nat) (hit : b62.rows.find v=some v) : AtFive b62.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire part30.evidence part30.checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show part30.keys.find v=some v from hit) G sz t lo ex
end Sumner.Round58
