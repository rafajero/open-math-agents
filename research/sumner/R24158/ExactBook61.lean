import Rows20
import Table61
import Forest145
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
private def H53 : Forest := ⟨3,4196352,4,B53⟩
private def H57 : Forest := ⟨5,171807080448,5,B57⟩
private def H89 : Forest := ⟨4,8404992,4,B89⟩
private def H138 : Forest := ⟨4,4196360,5,B138⟩
private def H139 : Forest := ⟨6,562949957617688,7,B139⟩
private def H185 : Forest := ⟨4,17188257792,4,B185⟩
private def H188 : Forest := ⟨6,412316862476,7,B188⟩
private def H257 : Forest := ⟨6,34431043616,8,B257⟩
private def H272 : Forest := ⟨6,239077376,9,B272⟩
private def H276 : Forest := ⟨7,2305843009452771328,11,B276⟩
private def H277 : Forest := ⟨7,2305843009456965632,11,B277⟩
private def H288 : Forest := ⟨5,17188290560,5,B288⟩
private def H311 : Forest := ⟨6,576460898336507904,9,B311⟩
private def H317 : Forest := ⟨6,563095986505728,9,B317⟩
private def H318 : Forest := ⟨7,2306441160727461888,9,B318⟩
private def H350 : Forest := ⟨5,146033084416,6,B350⟩
private def H382 : Forest := ⟨7,1688995893348352,11,B382⟩
private def H602 : Forest := ⟨6,598151513767936,6,B602⟩
private def H771 : Forest := ⟨8,9673767884344059400030208,8,B771⟩
private def H772 : Forest := ⟨9,39623753254273267302523731968,9,B772⟩
private def H825 : Forest := ⟨9,39623753254273267302519539712,10,B825⟩
private def H826 : Forest := ⟨9,9690296599450010364413952,9,B826⟩
private def H827 : Forest := ⟨9,48357033361186665374156800,10,B827⟩
private def H929 : Forest := ⟨6,104859680,8,B929⟩
private def H1298 : Forest := ⟨6,141020960393216,8,B1298⟩
private def H1372 : Forest := ⟨6,243271680,9,B1372⟩
private def H1379 : Forest := ⟨6,420910991360,9,B1379⟩
private def H3393 : Forest := ⟨10,162298900582467636658880529827840,11,B3393⟩
private def H3394 : Forest := ⟨10,198080078282801942489607440384,11,B3394⟩
private def H3927 : Forest := ⟨10,162259276831574835007425012041728,11,B3927⟩
private def H3931 : Forest := ⟨10,158456327390000291034089654272,11,B3931⟩
private def H3943 : Forest := ⟨10,162279093541839070574482143840256,11,B3943⟩
private def H3947 : Forest := ⟨10,39691454871059118711931668480,11,B3947⟩
private def H3965 : Forest := ⟨10,116059240154618048750290944,11,B3965⟩
private def H3983 : Forest := ⟨10,9673795698645692428847104,11,B3983⟩
private def H3987 : Forest := ⟨10,158456325044669717263954216960,11,B3987⟩
private def H3999 : Forest := ⟨10,39623791033205130259681249280,11,B3999⟩
private def H4003 : Forest := ⟨10,9673777251906016765806592,11,B4003⟩
private def H4059 : Forest := ⟨10,162298893329503302871120034660352,10,B4059⟩
private def H4060 : Forest := ⟨10,39691454871347242452639547392,10,B4060⟩
private def H4127 : Forest := ⟨10,162298892119986899356476306884608,11,B4127⟩
private def H4135 : Forest := ⟨10,81169262167860954963091524683776,11,B4135⟩
private def H4137 : Forest := ⟨10,39701124506728603569700734976,11,B4137⟩
private def H4233 : Forest := ⟨10,66115436744196617144320,11,B4233⟩
private def H4666 : Forest := ⟨10,158465997025669775891858720768,11,B4666⟩
private theorem r26763 : InPolar b61.arcs 26763 := by
  apply extraCut ⟨H311,H26,21500441533091845⟩ false
  decide +kernel
private theorem r30858 : InPolar b61.arcs 30858 := by
  apply extraCut ⟨H311,H5,19248710371840005⟩ false
  decide +kernel
private theorem r30859 : InPolar b61.arcs 30859 := by
  apply extraCut ⟨H311,H28,18122810498551813⟩ false
  decide +kernel
private theorem r34986 : InPolar b61.arcs 34986 := by
  apply extraCut ⟨H3,H3393,24367988308902648⟩ true
  decide +kernel
private theorem r34987 : InPolar b61.arcs 34987 := by
  apply extraCut ⟨H311,H138,22028791162900485⟩ false
  decide +kernel
private theorem r35003 : InPolar b61.arcs 35003 := by
  apply extraCut ⟨H311,H14,22028791162900485⟩ false
  decide +kernel
private theorem r71818 : InPolar b61.arcs 71818 := by
  apply extraCut ⟨H382,H53,20374197961789445⟩ false
  decide +kernel
private theorem r71819 : InPolar b61.arcs 71819 := by
  apply extraCut ⟨H382,H13,20374197961789445⟩ false
  decide +kernel
private theorem r75914 : InPolar b61.arcs 75914 := by
  apply extraCut ⟨H318,H53,20410276761867270⟩ false
  decide +kernel
private theorem r75915 : InPolar b61.arcs 75915 := by
  apply extraCut ⟨H318,H13,20410276761867270⟩ false
  decide +kernel
private theorem r80010 : InPolar b61.arcs 80010 := by
  apply extraCut ⟨H317,H185,21500407139864581⟩ false
  decide +kernel
private theorem r80011 : InPolar b61.arcs 80011 := by
  apply extraCut ⟨H317,H89,21500407139864581⟩ false
  decide +kernel
private theorem r92298 : InPolar b61.arcs 92298 := by
  apply extraCut ⟨H317,H1,19248710371840005⟩ false
  decide +kernel
private theorem r92299 : InPolar b61.arcs 92299 := by
  apply extraCut ⟨H317,H26,21500441533091845⟩ false
  decide +kernel
private theorem r96394 : InPolar b61.arcs 96394 := by
  apply extraCut ⟨H317,H5,19248710371840005⟩ false
  decide +kernel
private theorem r96395 : InPolar b61.arcs 96395 := by
  apply extraCut ⟨H317,H28,18122810498551813⟩ false
  decide +kernel
private theorem r100522 : InPolar b61.arcs 100522 := by
  apply extraCut ⟨H3,H3394,24367988308902648⟩ true
  decide +kernel
private theorem r100523 : InPolar b61.arcs 100523 := by
  apply extraCut ⟨H317,H138,22028791162900485⟩ false
  decide +kernel
private theorem r100539 : InPolar b61.arcs 100539 := by
  apply extraCut ⟨H317,H14,22028791162900485⟩ false
  decide +kernel
private theorem r145546 : InPolar b61.arcs 145546 := by
  apply extraCut ⟨H602,H185,21536685655921670⟩ false
  decide +kernel
private theorem r145547 : InPolar b61.arcs 145547 := by
  apply extraCut ⟨H602,H89,21536685655921670⟩ false
  decide +kernel
private theorem r157834 : InPolar b61.arcs 157834 := by
  apply extraCut ⟨H602,H1,19284988887897094⟩ false
  decide +kernel
private theorem r166058 : InPolar b61.arcs 166058 := by
  apply extraCut ⟨H3,H4135,24367988308902648⟩ true
  decide +kernel
private theorem r166059 : InPolar b61.arcs 166059 := by
  apply extraCut ⟨H602,H138,22029919666607110⟩ false
  decide +kernel
private theorem r227467 : InPolar b61.arcs 227467 := by
  apply extraCut ⟨H350,H57,19248755536138245⟩ false
  decide +kernel
private theorem r231594 : InPolar b61.arcs 231594 := by
  apply extraCut ⟨H3,H4137,24367988308902648⟩ true
  decide +kernel
private theorem r231595 : InPolar b61.arcs 231595 := by
  apply extraCut ⟨H350,H288,23189886212837381⟩ false
  decide +kernel
private theorem r280219 : InPolar b61.arcs 280219 := by
  apply extraCut ⟨H139,H26,21622001996661764⟩ false
  decide +kernel
private theorem r280474 : InPolar b61.arcs 280474 := by
  apply extraCut ⟨H139,H5,19372401139188740⟩ false
  decide +kernel
private theorem r280475 : InPolar b61.arcs 280475 := by
  apply extraCut ⟨H139,H28,18246501265900548⟩ false
  decide +kernel
private theorem r281002 : InPolar b61.arcs 281002 := by
  apply extraCut ⟨H17,H771,23204163808297687⟩ true
  decide +kernel
private theorem r281003 : InPolar b61.arcs 281003 := by
  apply extraCut ⟨H139,H138,22032119766746116⟩ false
  decide +kernel
private theorem r281019 : InPolar b61.arcs 281019 := by
  apply extraCut ⟨H139,H14,22032119766746116⟩ false
  decide +kernel
private theorem r284299 : InPolar b61.arcs 284299 := by
  apply extraCut ⟨H21,H26,21481369730812933⟩ false
  decide +kernel
private theorem r284315 : InPolar b61.arcs 284315 := by
  apply extraCut ⟨H34,H26,21622036356400131⟩ false
  decide +kernel
private theorem r284554 : InPolar b61.arcs 284554 := by
  apply extraCut ⟨H21,H5,19231768873339909⟩ false
  decide +kernel
private theorem r284555 : InPolar b61.arcs 284555 := by
  apply extraCut ⟨H21,H28,18105869000051717⟩ false
  decide +kernel
private theorem r284570 : InPolar b61.arcs 284570 := by
  apply extraCut ⟨H34,H5,19372435498927107⟩ false
  decide +kernel
private theorem r284571 : InPolar b61.arcs 284571 := by
  apply extraCut ⟨H34,H28,18246535625638915⟩ false
  decide +kernel
private theorem r284842 : InPolar b61.arcs 284842 := by
  apply extraCut ⟨H0,H772,24367928180409080⟩ true
  decide +kernel
private theorem r284843 : InPolar b61.arcs 284843 := by
  apply extraCut ⟨H21,H138,22027826942741509⟩ false
  decide +kernel
private theorem r284859 : InPolar b61.arcs 284859 := by
  apply extraCut ⟨H21,H14,22027826942741509⟩ false
  decide +kernel
private theorem r285098 : InPolar b61.arcs 285098 := by
  apply extraCut ⟨H0,H772,24366828669829880⟩ true
  decide +kernel
private theorem r285099 : InPolar b61.arcs 285099 := by
  apply extraCut ⟨H34,H138,22032154126484483⟩ false
  decide +kernel
private theorem r285115 : InPolar b61.arcs 285115 := by
  apply extraCut ⟨H34,H14,22032154126484483⟩ false
  decide +kernel
private theorem r288907 : InPolar b61.arcs 288907 := by
  apply extraCut ⟨H1298,H26,21500440459350022⟩ false
  decide +kernel
private theorem r288923 : InPolar b61.arcs 288923 := by
  apply extraCut ⟨H257,H26,21605992501873669⟩ false
  decide +kernel
private theorem r289179 : InPolar b61.arcs 289179 := by
  apply extraCut ⟨H188,H26,21609288892417027⟩ false
  decide +kernel
private theorem r293002 : InPolar b61.arcs 293002 := by
  apply extraCut ⟨H1298,H5,19248709298098182⟩ false
  decide +kernel
private theorem r293003 : InPolar b61.arcs 293003 := by
  apply extraCut ⟨H1298,H28,18122809424809990⟩ false
  decide +kernel
private theorem r293018 : InPolar b61.arcs 293018 := by
  apply extraCut ⟨H257,H5,19354261340621829⟩ false
  decide +kernel
private theorem r293019 : InPolar b61.arcs 293019 := by
  apply extraCut ⟨H257,H28,18228361467333637⟩ false
  decide +kernel
private theorem r293274 : InPolar b61.arcs 293274 := by
  apply extraCut ⟨H188,H5,19357557731165187⟩ false
  decide +kernel
private theorem r293275 : InPolar b61.arcs 293275 := by
  apply extraCut ⟨H188,H28,18231657857876995⟩ false
  decide +kernel
private theorem r297130 : InPolar b61.arcs 297130 := by
  apply extraCut ⟨H0,H825,24367962539098872⟩ true
  decide +kernel
private theorem r297131 : InPolar b61.arcs 297131 := by
  apply extraCut ⟨H1298,H138,22028790089158662⟩ false
  decide +kernel
private theorem r297147 : InPolar b61.arcs 297147 := by
  apply extraCut ⟨H1298,H14,22028790089158662⟩ false
  decide +kernel
private theorem r297386 : InPolar b61.arcs 297386 := by
  apply extraCut ⟨H0,H826,20891512836031125⟩ true
  decide +kernel
private theorem r297387 : InPolar b61.arcs 297387 := by
  apply extraCut ⟨H257,H138,22032087550299141⟩ false
  decide +kernel
private theorem r297403 : InPolar b61.arcs 297403 := by
  apply extraCut ⟨H257,H14,22032087550299141⟩ false
  decide +kernel
private theorem r301482 : InPolar b61.arcs 301482 := by
  apply extraCut ⟨H0,H827,20891478477341333⟩ true
  decide +kernel
private theorem r301483 : InPolar b61.arcs 301483 := by
  apply extraCut ⟨H188,H138,22032188485174275⟩ false
  decide +kernel
private theorem r301499 : InPolar b61.arcs 301499 := by
  apply extraCut ⟨H188,H14,22032188485174275⟩ false
  decide +kernel
private theorem r349835 : InPolar b61.arcs 349835 := by
  apply extraCut ⟨H272,H26,21481370804554756⟩ false
  decide +kernel
private theorem r349851 : InPolar b61.arcs 349851 := by
  apply extraCut ⟨H1372,H26,21446186433514500⟩ false
  decide +kernel
private theorem r350090 : InPolar b61.arcs 350090 := by
  apply extraCut ⟨H272,H5,19231769947081732⟩ false
  decide +kernel
private theorem r350091 : InPolar b61.arcs 350091 := by
  apply extraCut ⟨H272,H28,18105870073793540⟩ false
  decide +kernel
private theorem r350106 : InPolar b61.arcs 350106 := by
  apply extraCut ⟨H1372,H5,19196585576041476⟩ false
  decide +kernel
private theorem r350107 : InPolar b61.arcs 350107 := by
  apply extraCut ⟨H1372,H28,18070685702753284⟩ false
  decide +kernel
private theorem r350378 : InPolar b61.arcs 350378 := by
  apply extraCut ⟨H276,H53,20866708303514854⟩ false
  decide +kernel
private theorem r350379 : InPolar b61.arcs 350379 := by
  apply extraCut ⟨H272,H138,22027828016483332⟩ false
  decide +kernel
private theorem r350395 : InPolar b61.arcs 350395 := by
  apply extraCut ⟨H272,H14,22027828016483332⟩ false
  decide +kernel
private theorem r350634 : InPolar b61.arcs 350634 := by
  apply extraCut ⟨H277,H53,20872205866896418⟩ false
  decide +kernel
private theorem r350635 : InPolar b61.arcs 350635 := by
  apply extraCut ⟨H1372,H138,22026728505904132⟩ false
  decide +kernel
private theorem r350651 : InPolar b61.arcs 350651 := by
  apply extraCut ⟨H1372,H14,22026728505904132⟩ false
  decide +kernel
private theorem r354443 : InPolar b61.arcs 354443 := by
  apply extraCut ⟨H1379,H26,21500441533091845⟩ false
  decide +kernel
private theorem r354459 : InPolar b61.arcs 354459 := by
  apply extraCut ⟨H929,H26,21605993575615492⟩ false
  decide +kernel
private theorem r358538 : InPolar b61.arcs 358538 := by
  apply extraCut ⟨H1379,H5,19248710371840005⟩ false
  decide +kernel
private theorem r358539 : InPolar b61.arcs 358539 := by
  apply extraCut ⟨H1379,H28,18122810498551813⟩ false
  decide +kernel
private theorem r358554 : InPolar b61.arcs 358554 := by
  apply extraCut ⟨H929,H5,19354262414363652⟩ false
  decide +kernel
private theorem r358555 : InPolar b61.arcs 358555 := by
  apply extraCut ⟨H929,H28,18228362541075460⟩ false
  decide +kernel
private theorem r362666 : InPolar b61.arcs 362666 := by
  apply extraCut ⟨H3,H4059,25530196830159641⟩ true
  decide +kernel
private theorem r362667 : InPolar b61.arcs 362667 := by
  apply extraCut ⟨H1379,H138,22028791162900485⟩ false
  decide +kernel
private theorem r362683 : InPolar b61.arcs 362683 := by
  apply extraCut ⟨H1379,H14,22028791162900485⟩ false
  decide +kernel
private theorem r362922 : InPolar b61.arcs 362922 := by
  apply extraCut ⟨H3,H4060,22053747127091894⟩ true
  decide +kernel
private theorem r362923 : InPolar b61.arcs 362923 := by
  apply extraCut ⟨H929,H138,22032088624040964⟩ false
  decide +kernel
private theorem r362939 : InPolar b61.arcs 362939 := by
  apply extraCut ⟨H929,H14,22032088624040964⟩ false
  decide +kernel
private theorem r419979 : InPolar b61.arcs 419979 := by
  apply extraCut ⟨H3,H4666,28800251918385879⟩ true
  decide +kernel
private theorem r424074 : InPolar b61.arcs 424074 := by
  apply extraCut ⟨H3,H3927,28800320637862582⟩ true
  decide +kernel
private theorem r424075 : InPolar b61.arcs 424075 := by
  apply extraCut ⟨H3,H3931,28800320637862582⟩ true
  decide +kernel
private theorem r428202 : InPolar b61.arcs 428202 := by
  apply extraCut ⟨H3,H3943,24367986161419033⟩ true
  decide +kernel
private theorem r428203 : InPolar b61.arcs 428203 := by
  apply extraCut ⟨H3,H3947,29012320190038710⟩ true
  decide +kernel
private theorem r428219 : InPolar b61.arcs 428219 := by
  apply extraCut ⟨H3,H3965,29012320190038710⟩ true
  decide +kernel
private theorem r489610 : InPolar b61.arcs 489610 := by
  apply extraCut ⟨H3,H3983,23170893950386903⟩ true
  decide +kernel
private theorem r489611 : InPolar b61.arcs 489611 := by
  apply extraCut ⟨H3,H3987,28800322785411700⟩ true
  decide +kernel
private theorem r493738 : InPolar b61.arcs 493738 := by
  apply extraCut ⟨H3,H3999,24367988308902648⟩ true
  decide +kernel
private theorem r493739 : InPolar b61.arcs 493739 := by
  apply extraCut ⟨H3,H4003,28871586862498519⟩ true
  decide +kernel
private theorem r559786 : InPolar b61.arcs 559786 := by
  apply extraCut ⟨H3,H4127,25531297380926233⟩ true
  decide +kernel
private theorem r560059 : InPolar b61.arcs 560059 := by
  apply extraCut ⟨H3,H4233,29017848853201524⟩ true
  decide +kernel
private def additional := [26763,30858,30859,34986,34987,35003,71818,71819,75914,75915,80010,80011,92298,92299,96394,96395,100522,100523,100539,145546,145547,157834,166058,166059,227467,231594,231595,280219,280474,280475,281002,281003,281019,284299,284315,284554,284555,284570,284571,284842,284843,284859,285098,285099,285115,288907,288923,289179,293002,293003,293018,293019,293274,293275,297130,297131,297147,297386,297387,297403,301482,301483,301499,349835,349851,350090,350091,350106,350107,350378,350379,350395,350634,350635,350651,354443,354459,358538,358539,358554,358555,362666,362667,362683,362922,362923,362939,419979,424074,424075,428202,428203,428219,489610,489611,493738,493739,559786,560059] ++ ([] : List Nat)
private theorem extra (j : Nat) (h : j∈additional) : InPolar b61.arcs j := by
  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro V _ _ G _ sz t pol; exact r26763 G sz t pol
  · intro V _ _ G _ sz t pol; exact r30858 G sz t pol
  · intro V _ _ G _ sz t pol; exact r30859 G sz t pol
  · intro V _ _ G _ sz t pol; exact r34986 G sz t pol
  · intro V _ _ G _ sz t pol; exact r34987 G sz t pol
  · intro V _ _ G _ sz t pol; exact r35003 G sz t pol
  · intro V _ _ G _ sz t pol; exact r71818 G sz t pol
  · intro V _ _ G _ sz t pol; exact r71819 G sz t pol
  · intro V _ _ G _ sz t pol; exact r75914 G sz t pol
  · intro V _ _ G _ sz t pol; exact r75915 G sz t pol
  · intro V _ _ G _ sz t pol; exact r80010 G sz t pol
  · intro V _ _ G _ sz t pol; exact r80011 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92298 G sz t pol
  · intro V _ _ G _ sz t pol; exact r92299 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96394 G sz t pol
  · intro V _ _ G _ sz t pol; exact r96395 G sz t pol
  · intro V _ _ G _ sz t pol; exact r100522 G sz t pol
  · intro V _ _ G _ sz t pol; exact r100523 G sz t pol
  · intro V _ _ G _ sz t pol; exact r100539 G sz t pol
  · intro V _ _ G _ sz t pol; exact r145546 G sz t pol
  · intro V _ _ G _ sz t pol; exact r145547 G sz t pol
  · intro V _ _ G _ sz t pol; exact r157834 G sz t pol
  · intro V _ _ G _ sz t pol; exact r166058 G sz t pol
  · intro V _ _ G _ sz t pol; exact r166059 G sz t pol
  · intro V _ _ G _ sz t pol; exact r227467 G sz t pol
  · intro V _ _ G _ sz t pol; exact r231594 G sz t pol
  · intro V _ _ G _ sz t pol; exact r231595 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280219 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280474 G sz t pol
  · intro V _ _ G _ sz t pol; exact r280475 G sz t pol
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
  · intro V _ _ G _ sz t pol; exact r288907 G sz t pol
  · intro V _ _ G _ sz t pol; exact r288923 G sz t pol
  · intro V _ _ G _ sz t pol; exact r289179 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293002 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293003 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293018 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293019 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293274 G sz t pol
  · intro V _ _ G _ sz t pol; exact r293275 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297130 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297131 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297147 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297386 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297387 G sz t pol
  · intro V _ _ G _ sz t pol; exact r297403 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301482 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301483 G sz t pol
  · intro V _ _ G _ sz t pol; exact r301499 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349835 G sz t pol
  · intro V _ _ G _ sz t pol; exact r349851 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350090 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350091 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350106 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350107 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350378 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350379 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350395 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350634 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350635 G sz t pol
  · intro V _ _ G _ sz t pol; exact r350651 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354443 G sz t pol
  · intro V _ _ G _ sz t pol; exact r354459 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358538 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358539 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358554 G sz t pol
  · intro V _ _ G _ sz t pol; exact r358555 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362666 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362667 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362683 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362922 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362923 G sz t pol
  · intro V _ _ G _ sz t pol; exact r362939 G sz t pol
  · intro V _ _ G _ sz t pol; exact r419979 G sz t pol
  · intro V _ _ G _ sz t pol; exact r424074 G sz t pol
  · intro V _ _ G _ sz t pol; exact r424075 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428202 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428203 G sz t pol
  · intro V _ _ G _ sz t pol; exact r428219 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489610 G sz t pol
  · intro V _ _ G _ sz t pol; exact r489611 G sz t pol
  · intro V _ _ G _ sz t pol; exact r493738 G sz t pol
  · intro V _ _ G _ sz t pol; exact r493739 G sz t pol
  · intro V _ _ G _ sz t pol; exact r559786 G sz t pol
  · intro V _ _ G _ sz t pol; exact r560059 G sz t pol
open private part62 from Table61
private theorem checked20 : check20 additional part62.evidence part62.keys=true := by decide +kernel
theorem rowBook61 (v : Nat) (hit : b61.rows.find v=some v) : AtFive b61.arcs v := by
  intro V _ _ G _ sz t lo ex
  exact entire part62.evidence part62.checked checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show part62.keys.find v=some v from hit) G sz t lo ex
end Sumner.Round58
