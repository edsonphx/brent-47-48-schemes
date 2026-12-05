import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C5

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_96_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4448072162320514895949814174048778434482425469867822464011199160485547224579543217913346900073628551051055132690469177055876926715454660696566180048026079284441787616600651998187851589791330945632847346894652219785777234765643530177696326092389654794426872678377662844037182264695948946633230788305749388961668924235263505509687441462339633773087449652792393728, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_96_0 : sourceChunk .c5 96 0 =
    source_96_data.getD 0 zero := by decide +kernel

private theorem source_96_1 : sourceChunk .c5 96 1 =
    source_96_data.getD 1 zero := by decide +kernel

private theorem source_96_2 : sourceChunk .c5 96 2 =
    source_96_data.getD 2 zero := by decide +kernel

private theorem source_96_3 : sourceChunk .c5 96 3 =
    source_96_data.getD 3 zero := by decide +kernel

private theorem source_96_4 : sourceChunk .c5 96 4 =
    source_96_data.getD 4 zero := by decide +kernel

private theorem source_96_5 : sourceChunk .c5 96 5 =
    source_96_data.getD 5 zero := by decide +kernel

private theorem source_96_chunks (b : Fin 6) : sourceChunk .c5 96 b =
    source_96_data.getD b.val zero := by
  fin_cases b
  · exact source_96_0
  · exact source_96_1
  · exact source_96_2
  · exact source_96_3
  · exact source_96_4
  · exact source_96_5

private theorem source_96 : pack 2 (original .c5 96) = (⟨4448072162320514895949814174048778434482425469867822464011199160485547224579543217913346900073628551051055132690469177055876926715454660696566180048026079284441787616600651998187851589791330945632847346894652219785777234765643530177696326092389654794426872678377662844037182264695948946633230788305749388961668924235263505509687441462339633773087449652792393728, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 96 =
    (fun b => source_96_data.getD b.val zero) from funext source_96_chunks]
  decide +kernel

theorem orbit_c5_step_96 : checkStep 2 (original .c5) witness_c5 96 = true := by
  unfold checkStep
  rw [source_96]
  decide +kernel

private def source_97_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4448140170314018791959241670130666874921160748106537350376169793322505594517552430654633651350753949945521125342308017953177748001852940305352143691193194059389957964947494024696671341048235198748014026226932415559969649113643255201290861093729334791016491168211052134746135862111090507421308289726852644341620699527047372795476143878647812829291429978454360064, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_97_0 : sourceChunk .c5 97 0 =
    source_97_data.getD 0 zero := by decide +kernel

private theorem source_97_1 : sourceChunk .c5 97 1 =
    source_97_data.getD 1 zero := by decide +kernel

private theorem source_97_2 : sourceChunk .c5 97 2 =
    source_97_data.getD 2 zero := by decide +kernel

private theorem source_97_3 : sourceChunk .c5 97 3 =
    source_97_data.getD 3 zero := by decide +kernel

private theorem source_97_4 : sourceChunk .c5 97 4 =
    source_97_data.getD 4 zero := by decide +kernel

private theorem source_97_5 : sourceChunk .c5 97 5 =
    source_97_data.getD 5 zero := by decide +kernel

private theorem source_97_chunks (b : Fin 6) : sourceChunk .c5 97 b =
    source_97_data.getD b.val zero := by
  fin_cases b
  · exact source_97_0
  · exact source_97_1
  · exact source_97_2
  · exact source_97_3
  · exact source_97_4
  · exact source_97_5

private theorem source_97 : pack 2 (original .c5 97) = (⟨4448140170314018791959241670130666874921160748106537350376169793322505594517552430654633651350753949945521125342308017953177748001852940305352143691193194059389957964947494024696671341048235198748014026226932415559969649113643255201290861093729334791016491168211052134746135862111090507421308289726852644341620699527047372795476143878647812829291429978454360064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 97 =
    (fun b => source_97_data.getD b.val zero) from funext source_97_chunks]
  decide +kernel

theorem orbit_c5_step_97 : checkStep 2 (original .c5) witness_c5 97 = true := by
  unfold checkStep
  rw [source_97]
  decide +kernel

private def source_98_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1288849505618587709499823427274619657228629385519769242371455110274705004575462640409651040610824603672718080241362483000845462200000942767749239831093337460142009354079396736696676865135952160736547323834167211673162839261812903426933530018593559164514892858011170478958685759140225368902012254783095619608441379989885349223807832083217403696575201830728399890709993595338752, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_98_0 : sourceChunk .c5 98 0 =
    source_98_data.getD 0 zero := by decide +kernel

private theorem source_98_1 : sourceChunk .c5 98 1 =
    source_98_data.getD 1 zero := by decide +kernel

private theorem source_98_2 : sourceChunk .c5 98 2 =
    source_98_data.getD 2 zero := by decide +kernel

private theorem source_98_3 : sourceChunk .c5 98 3 =
    source_98_data.getD 3 zero := by decide +kernel

private theorem source_98_4 : sourceChunk .c5 98 4 =
    source_98_data.getD 4 zero := by decide +kernel

private theorem source_98_5 : sourceChunk .c5 98 5 =
    source_98_data.getD 5 zero := by decide +kernel

private theorem source_98_chunks (b : Fin 6) : sourceChunk .c5 98 b =
    source_98_data.getD b.val zero := by
  fin_cases b
  · exact source_98_0
  · exact source_98_1
  · exact source_98_2
  · exact source_98_3
  · exact source_98_4
  · exact source_98_5

private theorem source_98 : pack 2 (original .c5 98) = (⟨1288849505618587709499823427274619657228629385519769242371455110274705004575462640409651040610824603672718080241362483000845462200000942767749239831093337460142009354079396736696676865135952160736547323834167211673162839261812903426933530018593559164514892858011170478958685759140225368902012254783095619608441379989885349223807832083217403696575201830728399890709993595338752, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 98 =
    (fun b => source_98_data.getD b.val zero) from funext source_98_chunks]
  decide +kernel

theorem orbit_c5_step_98 : checkStep 2 (original .c5) witness_c5 98 = true := by
  unfold checkStep
  rw [source_98]
  decide +kernel

private def source_99_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1288868359430431100776614003863572960606294335892905278142772404652502935386654946893147140514080297156164758062832971292654602719004063038893951935555965243609560798773346242687273801971816957060031126690477415964896329396676720589204534622059513083214154076250953037166320122142889507586676558627268493408453344630247876938497834057908265082524591514846088875614093155762176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_99_0 : sourceChunk .c5 99 0 =
    source_99_data.getD 0 zero := by decide +kernel

private theorem source_99_1 : sourceChunk .c5 99 1 =
    source_99_data.getD 1 zero := by decide +kernel

private theorem source_99_2 : sourceChunk .c5 99 2 =
    source_99_data.getD 2 zero := by decide +kernel

private theorem source_99_3 : sourceChunk .c5 99 3 =
    source_99_data.getD 3 zero := by decide +kernel

private theorem source_99_4 : sourceChunk .c5 99 4 =
    source_99_data.getD 4 zero := by decide +kernel

private theorem source_99_5 : sourceChunk .c5 99 5 =
    source_99_data.getD 5 zero := by decide +kernel

private theorem source_99_chunks (b : Fin 6) : sourceChunk .c5 99 b =
    source_99_data.getD b.val zero := by
  fin_cases b
  · exact source_99_0
  · exact source_99_1
  · exact source_99_2
  · exact source_99_3
  · exact source_99_4
  · exact source_99_5

private theorem source_99 : pack 2 (original .c5 99) = (⟨1288868359430431100776614003863572960606294335892905278142772404652502935386654946893147140514080297156164758062832971292654602719004063038893951935555965243609560798773346242687273801971816957060031126690477415964896329396676720589204534622059513083214154076250953037166320122142889507586676558627268493408453344630247876938497834057908265082524591514846088875614093155762176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 99 =
    (fun b => source_99_data.getD b.val zero) from funext source_99_chunks]
  decide +kernel

theorem orbit_c5_step_99 : checkStep 2 (original .c5) witness_c5 99 = true := by
  unfold checkStep
  rw [source_99]
  decide +kernel

private def source_100_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨354535802485075827956852414777805730031373671939551517328833424571444811927190251398280467869977830045957628023305615984250824063242693432548755496139174965602792543049822859525190953466769990496874299414915382627311796136136563744790253696179534472210194008637553566150461422902256473232479105370095681492792725747873448124338109925633257620883231717187471410475752245472765983130954760192, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_100_0 : sourceChunk .c5 100 0 =
    source_100_data.getD 0 zero := by decide +kernel

private theorem source_100_1 : sourceChunk .c5 100 1 =
    source_100_data.getD 1 zero := by decide +kernel

private theorem source_100_2 : sourceChunk .c5 100 2 =
    source_100_data.getD 2 zero := by decide +kernel

private theorem source_100_3 : sourceChunk .c5 100 3 =
    source_100_data.getD 3 zero := by decide +kernel

private theorem source_100_4 : sourceChunk .c5 100 4 =
    source_100_data.getD 4 zero := by decide +kernel

private theorem source_100_5 : sourceChunk .c5 100 5 =
    source_100_data.getD 5 zero := by decide +kernel

private theorem source_100_chunks (b : Fin 6) : sourceChunk .c5 100 b =
    source_100_data.getD b.val zero := by
  fin_cases b
  · exact source_100_0
  · exact source_100_1
  · exact source_100_2
  · exact source_100_3
  · exact source_100_4
  · exact source_100_5

private theorem source_100 : pack 2 (original .c5 100) = (⟨354535802485075827956852414777805730031373671939551517328833424571444811927190251398280467869977830045957628023305615984250824063242693432548755496139174965602792543049822859525190953466769990496874299414915382627311796136136563744790253696179534472210194008637553566150461422902256473232479105370095681492792725747873448124338109925633257620883231717187471410475752245472765983130954760192, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 100 =
    (fun b => source_100_data.getD b.val zero) from funext source_100_chunks]
  decide +kernel

theorem orbit_c5_step_100 : checkStep 2 (original .c5) witness_c5 100 = true := by
  unfold checkStep
  rw [source_100]
  decide +kernel

private def source_101_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨354535842935033225734510300281800238553349428406761185873955888881931123708807328290552588453480210299363596898448057758315876485774946166144412576037302432895281777780215297910059693299369641678871633736534242243528458464032517741735456221231775931539524997008727215710054609030592284183973738400973007640020101636238021689271115767028963110158819225131579680492926327201247248347803156480, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_101_0 : sourceChunk .c5 101 0 =
    source_101_data.getD 0 zero := by decide +kernel

private theorem source_101_1 : sourceChunk .c5 101 1 =
    source_101_data.getD 1 zero := by decide +kernel

private theorem source_101_2 : sourceChunk .c5 101 2 =
    source_101_data.getD 2 zero := by decide +kernel

private theorem source_101_3 : sourceChunk .c5 101 3 =
    source_101_data.getD 3 zero := by decide +kernel

private theorem source_101_4 : sourceChunk .c5 101 4 =
    source_101_data.getD 4 zero := by decide +kernel

private theorem source_101_5 : sourceChunk .c5 101 5 =
    source_101_data.getD 5 zero := by decide +kernel

private theorem source_101_chunks (b : Fin 6) : sourceChunk .c5 101 b =
    source_101_data.getD b.val zero := by
  fin_cases b
  · exact source_101_0
  · exact source_101_1
  · exact source_101_2
  · exact source_101_3
  · exact source_101_4
  · exact source_101_5

private theorem source_101 : pack 2 (original .c5 101) = (⟨354535842935033225734510300281800238553349428406761185873955888881931123708807328290552588453480210299363596898448057758315876485774946166144412576037302432895281777780215297910059693299369641678871633736534242243528458464032517741735456221231775931539524997008727215710054609030592284183973738400973007640020101636238021689271115767028963110158819225131579680492926327201247248347803156480, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 101 =
    (fun b => source_101_data.getD b.val zero) from funext source_101_chunks]
  decide +kernel

theorem orbit_c5_step_101 : checkStep 2 (original .c5) witness_c5 101 = true := by
  unfold checkStep
  rw [source_101]
  decide +kernel

private def source_102_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨102019431770217699836919082360352953615078024655285459092389136857166141739198992832110276808590013323365856050011907195720714867244701793440066196034655589570156692363895388339574505856715945295660753428516717263008783958336782712313981400650278305637319895311106584638335627624510620779368161543295650827734930779675146719798580457869760141243090702646667280166081402109783811506844940969818718476435456, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_102_0 : sourceChunk .c5 102 0 =
    source_102_data.getD 0 zero := by decide +kernel

private theorem source_102_1 : sourceChunk .c5 102 1 =
    source_102_data.getD 1 zero := by decide +kernel

private theorem source_102_2 : sourceChunk .c5 102 2 =
    source_102_data.getD 2 zero := by decide +kernel

private theorem source_102_3 : sourceChunk .c5 102 3 =
    source_102_data.getD 3 zero := by decide +kernel

private theorem source_102_4 : sourceChunk .c5 102 4 =
    source_102_data.getD 4 zero := by decide +kernel

private theorem source_102_5 : sourceChunk .c5 102 5 =
    source_102_data.getD 5 zero := by decide +kernel

private theorem source_102_chunks (b : Fin 6) : sourceChunk .c5 102 b =
    source_102_data.getD b.val zero := by
  fin_cases b
  · exact source_102_0
  · exact source_102_1
  · exact source_102_2
  · exact source_102_3
  · exact source_102_4
  · exact source_102_5

private theorem source_102 : pack 2 (original .c5 102) = (⟨102019431770217699836919082360352953615078024655285459092389136857166141739198992832110276808590013323365856050011907195720714867244701793440066196034655589570156692363895388339574505856715945295660753428516717263008783958336782712313981400650278305637319895311106584638335627624510620779368161543295650827734930779675146719798580457869760141243090702646667280166081402109783811506844940969818718476435456, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 102 =
    (fun b => source_102_data.getD b.val zero) from funext source_102_chunks]
  decide +kernel

theorem orbit_c5_step_102 : checkStep 2 (original .c5) witness_c5 102 = true := by
  unfold checkStep
  rw [source_102]
  decide +kernel

private def source_103_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨102021206248194601171198846051254522541075220812119110340805760829590531575144815013778050918875674986773289463284744737532488556562926097541843280926918077890424504693423917651573037644831306627437089323921460215196971364088903751612459411661046797675103962789576292055135839484388405265298203916980537240055484247115069112832852338649390458640200816030427640644332278561690829789021144416548260444897280, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_103_0 : sourceChunk .c5 103 0 =
    source_103_data.getD 0 zero := by decide +kernel

private theorem source_103_1 : sourceChunk .c5 103 1 =
    source_103_data.getD 1 zero := by decide +kernel

private theorem source_103_2 : sourceChunk .c5 103 2 =
    source_103_data.getD 2 zero := by decide +kernel

private theorem source_103_3 : sourceChunk .c5 103 3 =
    source_103_data.getD 3 zero := by decide +kernel

private theorem source_103_4 : sourceChunk .c5 103 4 =
    source_103_data.getD 4 zero := by decide +kernel

private theorem source_103_5 : sourceChunk .c5 103 5 =
    source_103_data.getD 5 zero := by decide +kernel

private theorem source_103_chunks (b : Fin 6) : sourceChunk .c5 103 b =
    source_103_data.getD b.val zero := by
  fin_cases b
  · exact source_103_0
  · exact source_103_1
  · exact source_103_2
  · exact source_103_3
  · exact source_103_4
  · exact source_103_5

private theorem source_103 : pack 2 (original .c5 103) = (⟨102021206248194601171198846051254522541075220812119110340805760829590531575144815013778050918875674986773289463284744737532488556562926097541843280926918077890424504693423917651573037644831306627437089323921460215196971364088903751612459411661046797675103962789576292055135839484388405265298203916980537240055484247115069112832852338649390458640200816030427640644332278561690829789021144416548260444897280, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 103 =
    (fun b => source_103_data.getD b.val zero) from funext source_103_chunks]
  decide +kernel

theorem orbit_c5_step_103 : checkStep 2 (original .c5) witness_c5 103 = true := by
  unfold checkStep
  rw [source_103]
  decide +kernel

private def source_104_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨32726778116306563450069281056088353825413159001173778411961939039526692161237703225504266398349511142124115127546456195852887375214161112107982155120085553872624706066911479413573441644467652518415377041525450209603520811194634196836115583737593398440297361857851866936954257067861768138389361557554094559617088547847184193543593939530229053170655498425059250754853223830246508204146050636870640304022053235592685158400, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_104_0 : sourceChunk .c5 104 0 =
    source_104_data.getD 0 zero := by decide +kernel

private theorem source_104_1 : sourceChunk .c5 104 1 =
    source_104_data.getD 1 zero := by decide +kernel

private theorem source_104_2 : sourceChunk .c5 104 2 =
    source_104_data.getD 2 zero := by decide +kernel

private theorem source_104_3 : sourceChunk .c5 104 3 =
    source_104_data.getD 3 zero := by decide +kernel

private theorem source_104_4 : sourceChunk .c5 104 4 =
    source_104_data.getD 4 zero := by decide +kernel

private theorem source_104_5 : sourceChunk .c5 104 5 =
    source_104_data.getD 5 zero := by decide +kernel

private theorem source_104_chunks (b : Fin 6) : sourceChunk .c5 104 b =
    source_104_data.getD b.val zero := by
  fin_cases b
  · exact source_104_0
  · exact source_104_1
  · exact source_104_2
  · exact source_104_3
  · exact source_104_4
  · exact source_104_5

private theorem source_104 : pack 2 (original .c5 104) = (⟨32726778116306563450069281056088353825413159001173778411961939039526692161237703225504266398349511142124115127546456195852887375214161112107982155120085553872624706066911479413573441644467652518415377041525450209603520811194634196836115583737593398440297361857851866936954257067861768138389361557554094559617088547847184193543593939530229053170655498425059250754853223830246508204146050636870640304022053235592685158400, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 104 =
    (fun b => source_104_data.getD b.val zero) from funext source_104_chunks]
  decide +kernel

theorem orbit_c5_step_104 : checkStep 2 (original .c5) witness_c5 104 = true := by
  unfold checkStep
  rw [source_104]
  decide +kernel

private def source_105_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨32726833075127070424864287849749939783589703851055784471237049958445600383683433487474868216092808332793940646374372608956215420171663667647377851370078848515123342763711170637404228322486208189821600335707431868086053700509121533537287336672298098895407031854599381007471234470600381062574876170848075528532725724533498750543496869458590096703193242896934226040563590073492493543326171461262380872838504047432190394368, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_105_0 : sourceChunk .c5 105 0 =
    source_105_data.getD 0 zero := by decide +kernel

private theorem source_105_1 : sourceChunk .c5 105 1 =
    source_105_data.getD 1 zero := by decide +kernel

private theorem source_105_2 : sourceChunk .c5 105 2 =
    source_105_data.getD 2 zero := by decide +kernel

private theorem source_105_3 : sourceChunk .c5 105 3 =
    source_105_data.getD 3 zero := by decide +kernel

private theorem source_105_4 : sourceChunk .c5 105 4 =
    source_105_data.getD 4 zero := by decide +kernel

private theorem source_105_5 : sourceChunk .c5 105 5 =
    source_105_data.getD 5 zero := by decide +kernel

private theorem source_105_chunks (b : Fin 6) : sourceChunk .c5 105 b =
    source_105_data.getD b.val zero := by
  fin_cases b
  · exact source_105_0
  · exact source_105_1
  · exact source_105_2
  · exact source_105_3
  · exact source_105_4
  · exact source_105_5

private theorem source_105 : pack 2 (original .c5 105) = (⟨32726833075127070424864287849749939783589703851055784471237049958445600383683433487474868216092808332793940646374372608956215420171663667647377851370078848515123342763711170637404228322486208189821600335707431868086053700509121533537287336672298098895407031854599381007471234470600381062574876170848075528532725724533498750543496869458590096703193242896934226040563590073492493543326171461262380872838504047432190394368, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 105 =
    (fun b => source_105_data.getD b.val zero) from funext source_105_chunks]
  decide +kernel

theorem orbit_c5_step_105 : checkStep 2 (original .c5) witness_c5 105 = true := by
  unfold checkStep
  rw [source_105]
  decide +kernel

private def source_106_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7904555753581184352505835223910285024846068220222721225755316356065363809652389260643546807371650323349376545481187928379562852312693927515304209939550628704011846271245233462399339033450786482484092988190438045681230697479595105653716358273371920611459759689486103201772995006810245961565299524662875439056399337787482417908136184941294564775883181439685526045678410675890205908689681304325320915173676731261398486374364594479038464, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_106_0 : sourceChunk .c5 106 0 =
    source_106_data.getD 0 zero := by decide +kernel

private theorem source_106_1 : sourceChunk .c5 106 1 =
    source_106_data.getD 1 zero := by decide +kernel

private theorem source_106_2 : sourceChunk .c5 106 2 =
    source_106_data.getD 2 zero := by decide +kernel

private theorem source_106_3 : sourceChunk .c5 106 3 =
    source_106_data.getD 3 zero := by decide +kernel

private theorem source_106_4 : sourceChunk .c5 106 4 =
    source_106_data.getD 4 zero := by decide +kernel

private theorem source_106_5 : sourceChunk .c5 106 5 =
    source_106_data.getD 5 zero := by decide +kernel

private theorem source_106_chunks (b : Fin 6) : sourceChunk .c5 106 b =
    source_106_data.getD b.val zero := by
  fin_cases b
  · exact source_106_0
  · exact source_106_1
  · exact source_106_2
  · exact source_106_3
  · exact source_106_4
  · exact source_106_5

private theorem source_106 : pack 2 (original .c5 106) = (⟨7904555753581184352505835223910285024846068220222721225755316356065363809652389260643546807371650323349376545481187928379562852312693927515304209939550628704011846271245233462399339033450786482484092988190438045681230697479595105653716358273371920611459759689486103201772995006810245961565299524662875439056399337787482417908136184941294564775883181439685526045678410675890205908689681304325320915173676731261398486374364594479038464, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 106 =
    (fun b => source_106_data.getD b.val zero) from funext source_106_chunks]
  decide +kernel

theorem orbit_c5_step_106 : checkStep 2 (original .c5) witness_c5 106 = true := by
  unfold checkStep
  rw [source_106]
  decide +kernel

private def source_107_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7904671805552308099641007284104395154722433379555059527312382997766741851979019149434476179800753810264408526876773805837929050389042972579871885357164417238696632684580352664670073023558492267087828657084722335399765393333560293075409800686042193485134710964136272832816266711976136544706315854519134096711237987501740133812082945633266980635495420903255149510084523017734326034515330292546464758436465999465607969752386579151716352, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_107_0 : sourceChunk .c5 107 0 =
    source_107_data.getD 0 zero := by decide +kernel

private theorem source_107_1 : sourceChunk .c5 107 1 =
    source_107_data.getD 1 zero := by decide +kernel

private theorem source_107_2 : sourceChunk .c5 107 2 =
    source_107_data.getD 2 zero := by decide +kernel

private theorem source_107_3 : sourceChunk .c5 107 3 =
    source_107_data.getD 3 zero := by decide +kernel

private theorem source_107_4 : sourceChunk .c5 107 4 =
    source_107_data.getD 4 zero := by decide +kernel

private theorem source_107_5 : sourceChunk .c5 107 5 =
    source_107_data.getD 5 zero := by decide +kernel

private theorem source_107_chunks (b : Fin 6) : sourceChunk .c5 107 b =
    source_107_data.getD b.val zero := by
  fin_cases b
  · exact source_107_0
  · exact source_107_1
  · exact source_107_2
  · exact source_107_3
  · exact source_107_4
  · exact source_107_5

private theorem source_107 : pack 2 (original .c5 107) = (⟨7904671805552308099641007284104395154722433379555059527312382997766741851979019149434476179800753810264408526876773805837929050389042972579871885357164417238696632684580352664670073023558492267087828657084722335399765393333560293075409800686042193485134710964136272832816266711976136544706315854519134096711237987501740133812082945633266980635495420903255149510084523017734326034515330292546464758436465999465607969752386579151716352, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 107 =
    (fun b => source_107_data.getD b.val zero) from funext source_107_chunks]
  decide +kernel

theorem orbit_c5_step_107 : checkStep 2 (original .c5) witness_c5 107 = true := by
  unfold checkStep
  rw [source_107]
  decide +kernel

private def source_108_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4566943609097654529505026205272597596956551664159125610487992945090065280010599034449247394743934929168519331620256225150472415538484095484475245681068691409391025076969460717032713867663363385369902183395600918142091491744166670067662630554164304391465118596669521959966152263710181599267731640799715162046154937759743854335607107155657112443375234106897799397030835521818869459111012231620676890066755751588208658298441004483788896793195995725824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_108_0 : sourceChunk .c5 108 0 =
    source_108_data.getD 0 zero := by decide +kernel

private theorem source_108_1 : sourceChunk .c5 108 1 =
    source_108_data.getD 1 zero := by decide +kernel

private theorem source_108_2 : sourceChunk .c5 108 2 =
    source_108_data.getD 2 zero := by decide +kernel

private theorem source_108_3 : sourceChunk .c5 108 3 =
    source_108_data.getD 3 zero := by decide +kernel

private theorem source_108_4 : sourceChunk .c5 108 4 =
    source_108_data.getD 4 zero := by decide +kernel

private theorem source_108_5 : sourceChunk .c5 108 5 =
    source_108_data.getD 5 zero := by decide +kernel

private theorem source_108_chunks (b : Fin 6) : sourceChunk .c5 108 b =
    source_108_data.getD b.val zero := by
  fin_cases b
  · exact source_108_0
  · exact source_108_1
  · exact source_108_2
  · exact source_108_3
  · exact source_108_4
  · exact source_108_5

private theorem source_108 : pack 2 (original .c5 108) = (⟨4566943609097654529505026205272597596956551664159125610487992945090065280010599034449247394743934929168519331620256225150472415538484095484475245681068691409391025076969460717032713867663363385369902183395600918142091491744166670067662630554164304391465118596669521959966152263710181599267731640799715162046154937759743854335607107155657112443375234106897799397030835521818869459111012231620676890066755751588208658298441004483788896793195995725824, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 108 =
    (fun b => source_108_data.getD b.val zero) from funext source_108_chunks]
  decide +kernel

theorem orbit_c5_step_108 : checkStep 2 (original .c5) witness_c5 108 = true := by
  unfold checkStep
  rw [source_108]
  decide +kernel

private def source_109_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4567013294566091483400161121278932238562901147909286118485059618175691531775153519485517238931668762760957743948964279978280305651890568283886473242364517524582155991794983494487338327276674772844956153965845459402156105069409689230463310881102965395956092741447984123323920429344429676420259204926894113919312072994592359652816462684921305553781211558251747191313251100955847237000934857883352458133315294266651632985594737250189034519180202737664, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_109_0 : sourceChunk .c5 109 0 =
    source_109_data.getD 0 zero := by decide +kernel

private theorem source_109_1 : sourceChunk .c5 109 1 =
    source_109_data.getD 1 zero := by decide +kernel

private theorem source_109_2 : sourceChunk .c5 109 2 =
    source_109_data.getD 2 zero := by decide +kernel

private theorem source_109_3 : sourceChunk .c5 109 3 =
    source_109_data.getD 3 zero := by decide +kernel

private theorem source_109_4 : sourceChunk .c5 109 4 =
    source_109_data.getD 4 zero := by decide +kernel

private theorem source_109_5 : sourceChunk .c5 109 5 =
    source_109_data.getD 5 zero := by decide +kernel

private theorem source_109_chunks (b : Fin 6) : sourceChunk .c5 109 b =
    source_109_data.getD b.val zero := by
  fin_cases b
  · exact source_109_0
  · exact source_109_1
  · exact source_109_2
  · exact source_109_3
  · exact source_109_4
  · exact source_109_5

private theorem source_109 : pack 2 (original .c5 109) = (⟨4567013294566091483400161121278932238562901147909286118485059618175691531775153519485517238931668762760957743948964279978280305651890568283886473242364517524582155991794983494487338327276674772844956153965845459402156105069409689230463310881102965395956092741447984123323920429344429676420259204926894113919312072994592359652816462684921305553781211558251747191313251100955847237000934857883352458133315294266651632985594737250189034519180202737664, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 109 =
    (fun b => source_109_data.getD b.val zero) from funext source_109_chunks]
  decide +kernel

theorem orbit_c5_step_109 : checkStep 2 (original .c5) witness_c5 109 = true := by
  unfold checkStep
  rw [source_109]
  decide +kernel

private def source_110_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨17126299858610370482240033183730887692150398379067787511755760754292462817657872169754434026652817022291577347068084725292624291475327128786216327596681982835883767815102098273675196636515362766863614347822333315161794657355930831311222470404938945627277857691284883952885375572930239431541069194280068688629860454207840745816712285514162477185213472721520851349303116844258785755396808268392827125000085475271254423281462003192571638439298688090112, 0⟩ : Row), (⟨625785307984334861674357361626766428088367715664610252493055279383779213225319388723518092120155228195550243503865194724509872816378726438894011916945824137794654159081700946036908829586324321243309431709024868137817670284610698758659141569252367065802579240988758026578758074037425545416666835020627999639157531881613241377427181361034245834779679285999802862671797061208421973107200299234617927226656532498055772962135041759920154177317611378042174316363120640, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_110_0 : sourceChunk .c5 110 0 =
    source_110_data.getD 0 zero := by decide +kernel

private theorem source_110_1 : sourceChunk .c5 110 1 =
    source_110_data.getD 1 zero := by decide +kernel

private theorem source_110_2 : sourceChunk .c5 110 2 =
    source_110_data.getD 2 zero := by decide +kernel

private theorem source_110_3 : sourceChunk .c5 110 3 =
    source_110_data.getD 3 zero := by decide +kernel

private theorem source_110_4 : sourceChunk .c5 110 4 =
    source_110_data.getD 4 zero := by decide +kernel

private theorem source_110_5 : sourceChunk .c5 110 5 =
    source_110_data.getD 5 zero := by decide +kernel

private theorem source_110_chunks (b : Fin 6) : sourceChunk .c5 110 b =
    source_110_data.getD b.val zero := by
  fin_cases b
  · exact source_110_0
  · exact source_110_1
  · exact source_110_2
  · exact source_110_3
  · exact source_110_4
  · exact source_110_5

private theorem source_110 : pack 2 (original .c5 110) = (⟨625785307984351987974215971997248668121551446552302402891434347171290968986073681186335749992324982629576896320887486301856940901104019063185487244074610354122250841064536829804723931684597996439945947071791731752165492617925860553316497500083678288272984179934385304436449358921378430792239765260059540708351811950301871237881389201780062547065193448476988076144518582059771276224044558020373324034924925325180773047610313014343435639320803949680613615051210752, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 110 =
    (fun b => source_110_data.getD b.val zero) from funext source_110_chunks]
  decide +kernel

theorem orbit_c5_step_110 : checkStep 2 (original .c5) witness_c5 110 = true := by
  unfold checkStep
  rw [source_110]
  decide +kernel

private def source_111_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨625785316963448361945471281019428945920267362006758317857747458347183507571806134467728576256367935161302374487071698864141877270598130967910321614013610100803857576141529806281157729294945815408675946022415507328893159424157696074485405255750573629467209166023011479827127311927793333797116206104432085369866184505985519193147590303786696582428896124481004048892521173431854497149950565360099740645795080210100586621150480833311304907144610552105204897751760896, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_111_0 : sourceChunk .c5 111 0 =
    source_111_data.getD 0 zero := by decide +kernel

private theorem source_111_1 : sourceChunk .c5 111 1 =
    source_111_data.getD 1 zero := by decide +kernel

private theorem source_111_2 : sourceChunk .c5 111 2 =
    source_111_data.getD 2 zero := by decide +kernel

private theorem source_111_3 : sourceChunk .c5 111 3 =
    source_111_data.getD 3 zero := by decide +kernel

private theorem source_111_4 : sourceChunk .c5 111 4 =
    source_111_data.getD 4 zero := by decide +kernel

private theorem source_111_5 : sourceChunk .c5 111 5 =
    source_111_data.getD 5 zero := by decide +kernel

private theorem source_111_chunks (b : Fin 6) : sourceChunk .c5 111 b =
    source_111_data.getD b.val zero := by
  fin_cases b
  · exact source_111_0
  · exact source_111_1
  · exact source_111_2
  · exact source_111_3
  · exact source_111_4
  · exact source_111_5

private theorem source_111 : pack 2 (original .c5 111) = (⟨625785316963448361945471281019428945920267362006758317857747458347183507571806134467728576256367935161302374487071698864141877270598130967910321614013610100803857576141529806281157729294945815408675946022415507328893159424157696074485405255750573629467209166023011479827127311927793333797116206104432085369866184505985519193147590303786696582428896124481004048892521173431854497149950565360099740645795080210100586621150480833311304907144610552105204897751760896, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 111 =
    (fun b => source_111_data.getD b.val zero) from funext source_111_chunks]
  decide +kernel

theorem orbit_c5_step_111 : checkStep 2 (original .c5) witness_c5 111 = true := by
  unfold checkStep
  rw [source_111]
  decide +kernel

private def source_112_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨176132552777835094793072083442899754192746794379260817722352944635469252406701211896590549442323625074686769943806989916583208724635264288872142007512974488263269003616891115539046837531921749186750337077164345082339023404651747662193744504993192125239119200377765523220285412942859312093122964385319676418066904321550198042319311084237961332089046694460288893647451682541179767864067334525247737756887946458165723287491961648700279971961784662999331808576133896953227361910784, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_112_0 : sourceChunk .c5 112 0 =
    source_112_data.getD 0 zero := by decide +kernel

private theorem source_112_1 : sourceChunk .c5 112 1 =
    source_112_data.getD 1 zero := by decide +kernel

private theorem source_112_2 : sourceChunk .c5 112 2 =
    source_112_data.getD 2 zero := by decide +kernel

private theorem source_112_3 : sourceChunk .c5 112 3 =
    source_112_data.getD 3 zero := by decide +kernel

private theorem source_112_4 : sourceChunk .c5 112 4 =
    source_112_data.getD 4 zero := by decide +kernel

private theorem source_112_5 : sourceChunk .c5 112 5 =
    source_112_data.getD 5 zero := by decide +kernel

private theorem source_112_chunks (b : Fin 6) : sourceChunk .c5 112 b =
    source_112_data.getD b.val zero := by
  fin_cases b
  · exact source_112_0
  · exact source_112_1
  · exact source_112_2
  · exact source_112_3
  · exact source_112_4
  · exact source_112_5

private theorem source_112 : pack 2 (original .c5 112) = (⟨176132552777835094793072083442899754192746794379260817722352944635469252406701211896590549442323625074686769943806989916583208724635264288872142007512974488263269003616891115539046837531921749186750337077164345082339023404651747662193744504993192125239119200377765523220285412942859312093122964385319676418066904321550198042319311084237961332089046694460288893647451682541179767864067334525247737756887946458165723287491961648700279971961784662999331808576133896953227361910784, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 112 =
    (fun b => source_112_data.getD b.val zero) from funext source_112_chunks]
  decide +kernel

theorem orbit_c5_step_112 : checkStep 2 (original .c5) witness_c5 112 = true := by
  unfold checkStep
  rw [source_112]
  decide +kernel

private def source_113_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨176135240347184453966940444136954230276940655244945071690526033046485678769320927969104266944632735065589915235968613068745822484251895274944101051135110967422340252763726379749318846324337242724609867651426751897327008477668851450720473616609908962484819080543251281785637093964548959303020403272253485804819532308839602440537340358797373574233288021695202738582620112514954281642582251789364224880010015071248489635505145753326444608480027559651026070531327893502422237052928, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_113_0 : sourceChunk .c5 113 0 =
    source_113_data.getD 0 zero := by decide +kernel

private theorem source_113_1 : sourceChunk .c5 113 1 =
    source_113_data.getD 1 zero := by decide +kernel

private theorem source_113_2 : sourceChunk .c5 113 2 =
    source_113_data.getD 2 zero := by decide +kernel

private theorem source_113_3 : sourceChunk .c5 113 3 =
    source_113_data.getD 3 zero := by decide +kernel

private theorem source_113_4 : sourceChunk .c5 113 4 =
    source_113_data.getD 4 zero := by decide +kernel

private theorem source_113_5 : sourceChunk .c5 113 5 =
    source_113_data.getD 5 zero := by decide +kernel

private theorem source_113_chunks (b : Fin 6) : sourceChunk .c5 113 b =
    source_113_data.getD b.val zero := by
  fin_cases b
  · exact source_113_0
  · exact source_113_1
  · exact source_113_2
  · exact source_113_3
  · exact source_113_4
  · exact source_113_5

private theorem source_113 : pack 2 (original .c5 113) = (⟨176135240347184453966940444136954230276940655244945071690526033046485678769320927969104266944632735065589915235968613068745822484251895274944101051135110967422340252763726379749318846324337242724609867651426751897327008477668851450720473616609908962484819080543251281785637093964548959303020403272253485804819532308839602440537340358797373574233288021695202738582620112514954281642582251789364224880010015071248489635505145753326444608480027559651026070531327893502422237052928, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 113 =
    (fun b => source_113_data.getD b.val zero) from funext source_113_chunks]
  decide +kernel

theorem orbit_c5_step_113 : checkStep 2 (original .c5) witness_c5 113 = true := by
  unfold checkStep
  rw [source_113]
  decide +kernel

private def source_114_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨49565250635457115970933181205631175606544857520985340026679540569952578846151056704797975479144698390126326109734296737203065406113961175747232412617997404607314841361438976107749134355058813044644847294858676925042128067325482909737824445252432258821014739922851589172033385288202754399205559391879546381023145508641714942710153872255770637662076385452063129957931685953586276270181689201467048486149764322942454631789172412973193214218573101257478252068529724774447625877086860312552931328, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_114_0 : sourceChunk .c5 114 0 =
    source_114_data.getD 0 zero := by decide +kernel

private theorem source_114_1 : sourceChunk .c5 114 1 =
    source_114_data.getD 1 zero := by decide +kernel

private theorem source_114_2 : sourceChunk .c5 114 2 =
    source_114_data.getD 2 zero := by decide +kernel

private theorem source_114_3 : sourceChunk .c5 114 3 =
    source_114_data.getD 3 zero := by decide +kernel

private theorem source_114_4 : sourceChunk .c5 114 4 =
    source_114_data.getD 4 zero := by decide +kernel

private theorem source_114_5 : sourceChunk .c5 114 5 =
    source_114_data.getD 5 zero := by decide +kernel

private theorem source_114_chunks (b : Fin 6) : sourceChunk .c5 114 b =
    source_114_data.getD b.val zero := by
  fin_cases b
  · exact source_114_0
  · exact source_114_1
  · exact source_114_2
  · exact source_114_3
  · exact source_114_4
  · exact source_114_5

private theorem source_114 : pack 2 (original .c5 114) = (⟨49565250635457115970933181205631175606544857520985340026679540569952578846151056704797975479144698390126326109734296737203065406113961175747232412617997404607314841361438976107749134355058813044644847294858676925042128067325482909737824445252432258821014739922851589172033385288202754399205559391879546381023145508641714942710153872255770637662076385452063129957931685953586276270181689201467048486149764322942454631789172412973193214218573101257478252068529724774447625877086860312552931328, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 114 =
    (fun b => source_114_data.getD b.val zero) from funext source_114_chunks]
  decide +kernel

theorem orbit_c5_step_114 : checkStep 2 (original .c5) witness_c5 114 = true := by
  unfold checkStep
  rw [source_114]
  decide +kernel

private def source_115_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨49565982131066509744000435488052665144181738152362980785944532362721164201557117492983790930258398002396410722752441621691621280743320682004848842978307595013118154366518787023565559395851258220848267699022299929578478386107939072998618188232104266795196530330083162882067623544125256621935125197053086663432209886684455142106717873607060349524979410198007214128925979018597747708000007471086078209106687761637030019413134566682580718653629859365208890256438739006331903156023087074285453312, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_115_0 : sourceChunk .c5 115 0 =
    source_115_data.getD 0 zero := by decide +kernel

private theorem source_115_1 : sourceChunk .c5 115 1 =
    source_115_data.getD 1 zero := by decide +kernel

private theorem source_115_2 : sourceChunk .c5 115 2 =
    source_115_data.getD 2 zero := by decide +kernel

private theorem source_115_3 : sourceChunk .c5 115 3 =
    source_115_data.getD 3 zero := by decide +kernel

private theorem source_115_4 : sourceChunk .c5 115 4 =
    source_115_data.getD 4 zero := by decide +kernel

private theorem source_115_5 : sourceChunk .c5 115 5 =
    source_115_data.getD 5 zero := by decide +kernel

private theorem source_115_chunks (b : Fin 6) : sourceChunk .c5 115 b =
    source_115_data.getD b.val zero := by
  fin_cases b
  · exact source_115_0
  · exact source_115_1
  · exact source_115_2
  · exact source_115_3
  · exact source_115_4
  · exact source_115_5

private theorem source_115 : pack 2 (original .c5 115) = (⟨49565982131066509744000435488052665144181738152362980785944532362721164201557117492983790930258398002396410722752441621691621280743320682004848842978307595013118154366518787023565559395851258220848267699022299929578478386107939072998618188232104266795196530330083162882067623544125256621935125197053086663432209886684455142106717873607060349524979410198007214128925979018597747708000007471086078209106687761637030019413134566682580718653629859365208890256438739006331903156023087074285453312, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 115 =
    (fun b => source_115_data.getD b.val zero) from funext source_115_chunks]
  decide +kernel

theorem orbit_c5_step_115 : checkStep 2 (original .c5) witness_c5 115 = true := by
  unfold checkStep
  rw [source_115]
  decide +kernel

private def source_116_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨37488278874405059470954532604692974555190948518514608655271974428952279742185443468181512338558294946590357034710801922010153522558807859167029270191708227355536719537092886644631090137032175871388530506357385602493706861732464946870871016565387955130408171731174169847198405818869494691064205827320579418086199026941970950759750053904984946828391658314112591301761001293688355039708405732552782911118986736160833055753390188680209797440250883885045778469632481461851337052844473884112030393494756267130880, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_116_0 : sourceChunk .c5 116 0 =
    source_116_data.getD 0 zero := by decide +kernel

private theorem source_116_1 : sourceChunk .c5 116 1 =
    source_116_data.getD 1 zero := by decide +kernel

private theorem source_116_2 : sourceChunk .c5 116 2 =
    source_116_data.getD 2 zero := by decide +kernel

private theorem source_116_3 : sourceChunk .c5 116 3 =
    source_116_data.getD 3 zero := by decide +kernel

private theorem source_116_4 : sourceChunk .c5 116 4 =
    source_116_data.getD 4 zero := by decide +kernel

private theorem source_116_5 : sourceChunk .c5 116 5 =
    source_116_data.getD 5 zero := by decide +kernel

private theorem source_116_chunks (b : Fin 6) : sourceChunk .c5 116 b =
    source_116_data.getD b.val zero := by
  fin_cases b
  · exact source_116_0
  · exact source_116_1
  · exact source_116_2
  · exact source_116_3
  · exact source_116_4
  · exact source_116_5

private theorem source_116 : pack 2 (original .c5 116) = (⟨37488278874405059470954532604692974555190948518514608655271974428952279742185443468181512338558294946590357034710801922010153522558807859167029270191708227355536719537092886644631090137032175871388530506357385602493706861732464946870871016565387955130408171731174169847198405818869494691064205827320579418086199026941970950759750053904984946828391658314112591301761001293688355039708405732552782911118986736160833055753390188680209797440250883885045778469632481461851337052844473884112030393494756267130880, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 116 =
    (fun b => source_116_data.getD b.val zero) from funext source_116_chunks]
  decide +kernel

theorem orbit_c5_step_116 : checkStep 2 (original .c5) witness_c5 116 = true := by
  unfold checkStep
  rw [source_116]
  decide +kernel

private def source_117_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨37488330136079634981487628131042922830390786363187412574925945116350172129734024711471190606507221415083109158663588457149720534425025571477255502730555142526222202606357096101170617700344736135667922805332423564992939768856234547705831348070050693086706091410186306130983147877423965272575793605469557696984455751154804612604613701036517853191999447062380913241290265660756782355285389119350403214755128474403866862079232929462609388731270844816320522678072159176296333514505443598441429445493095544127488, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_117_0 : sourceChunk .c5 117 0 =
    source_117_data.getD 0 zero := by decide +kernel

private theorem source_117_1 : sourceChunk .c5 117 1 =
    source_117_data.getD 1 zero := by decide +kernel

private theorem source_117_2 : sourceChunk .c5 117 2 =
    source_117_data.getD 2 zero := by decide +kernel

private theorem source_117_3 : sourceChunk .c5 117 3 =
    source_117_data.getD 3 zero := by decide +kernel

private theorem source_117_4 : sourceChunk .c5 117 4 =
    source_117_data.getD 4 zero := by decide +kernel

private theorem source_117_5 : sourceChunk .c5 117 5 =
    source_117_data.getD 5 zero := by decide +kernel

private theorem source_117_chunks (b : Fin 6) : sourceChunk .c5 117 b =
    source_117_data.getD b.val zero := by
  fin_cases b
  · exact source_117_0
  · exact source_117_1
  · exact source_117_2
  · exact source_117_3
  · exact source_117_4
  · exact source_117_5

private theorem source_117 : pack 2 (original .c5 117) = (⟨37488330136079634981487628131042922830390786363187412574925945116350172129734024711471190606507221415083109158663588457149720534425025571477255502730555142526222202606357096101170617700344736135667922805332423564992939768856234547705831348070050693086706091410186306130983147877423965272575793605469557696984455751154804612604613701036517853191999447062380913241290265660756782355285389119350403214755128474403866862079232929462609388731270844816320522678072159176296333514505443598441429445493095544127488, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 117 =
    (fun b => source_117_data.getD b.val zero) from funext source_117_chunks]
  decide +kernel

theorem orbit_c5_step_117 : checkStep 2 (original .c5) witness_c5 117 = true := by
  unfold checkStep
  rw [source_117]
  decide +kernel

private def source_118_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4049320627229885730524302111249307317849098352052555146276220320363840727145517051797367088297596539270795577004553622488426602438833139590803338762429663304061704151851069323937504736459848096552605470188870677772285229512204635351548943364039530102187499832859262025811565061413900075259587562038271288608830335033026864381304947133327464225322643572549128609694927642057650143815498406992826499525465644861205933038620749028825631349320470173660157605338977792883733333086360079648678160494571293784641351616902987776, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_118_0 : sourceChunk .c5 118 0 =
    source_118_data.getD 0 zero := by decide +kernel

private theorem source_118_1 : sourceChunk .c5 118 1 =
    source_118_data.getD 1 zero := by decide +kernel

private theorem source_118_2 : sourceChunk .c5 118 2 =
    source_118_data.getD 2 zero := by decide +kernel

private theorem source_118_3 : sourceChunk .c5 118 3 =
    source_118_data.getD 3 zero := by decide +kernel

private theorem source_118_4 : sourceChunk .c5 118 4 =
    source_118_data.getD 4 zero := by decide +kernel

private theorem source_118_5 : sourceChunk .c5 118 5 =
    source_118_data.getD 5 zero := by decide +kernel

private theorem source_118_chunks (b : Fin 6) : sourceChunk .c5 118 b =
    source_118_data.getD b.val zero := by
  fin_cases b
  · exact source_118_0
  · exact source_118_1
  · exact source_118_2
  · exact source_118_3
  · exact source_118_4
  · exact source_118_5

private theorem source_118 : pack 2 (original .c5 118) = (⟨4049320627229885730524302111249307317849098352052555146276220320363840727145517051797367088297596539270795577004553622488426602438833139590803338762429663304061704151851069323937504736459848096552605470188870677772285229512204635351548943364039530102187499832859262025811565061413900075259587562038271288608830335033026864381304947133327464225322643572549128609694927642057650143815498406992826499525465644861205933038620749028825631349320470173660157605338977792883733333086360079648678160494571293784641351616902987776, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 118 =
    (fun b => source_118_data.getD b.val zero) from funext source_118_chunks]
  decide +kernel

theorem orbit_c5_step_118 : checkStep 2 (original .c5) witness_c5 118 = true := by
  unfold checkStep
  rw [source_118]
  decide +kernel

private def source_119_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4049386036101089019773879613034627518028817595131559092447369580711196127015760835083941444765583297932011845774363980414424525676410356685719128583275959116566352954473597527866639322740479987924906003675964510390032302778533951565579320323870125695708240316564839365065853488368938364278232151839693663006221518349391171300900492485410820816776169337906664113640534233395265693079331623815877706966485665035195718267579599656846149790444251708817155328104962344312077479381238016056052425639817103177453145414527090688, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_119_0 : sourceChunk .c5 119 0 =
    source_119_data.getD 0 zero := by decide +kernel

private theorem source_119_1 : sourceChunk .c5 119 1 =
    source_119_data.getD 1 zero := by decide +kernel

private theorem source_119_2 : sourceChunk .c5 119 2 =
    source_119_data.getD 2 zero := by decide +kernel

private theorem source_119_3 : sourceChunk .c5 119 3 =
    source_119_data.getD 3 zero := by decide +kernel

private theorem source_119_4 : sourceChunk .c5 119 4 =
    source_119_data.getD 4 zero := by decide +kernel

private theorem source_119_5 : sourceChunk .c5 119 5 =
    source_119_data.getD 5 zero := by decide +kernel

private theorem source_119_chunks (b : Fin 6) : sourceChunk .c5 119 b =
    source_119_data.getD b.val zero := by
  fin_cases b
  · exact source_119_0
  · exact source_119_1
  · exact source_119_2
  · exact source_119_3
  · exact source_119_4
  · exact source_119_5

private theorem source_119 : pack 2 (original .c5 119) = (⟨4049386036101089019773879613034627518028817595131559092447369580711196127015760835083941444765583297932011845774363980414424525676410356685719128583275959116566352954473597527866639322740479987924906003675964510390032302778533951565579320323870125695708240316564839365065853488368938364278232151839693663006221518349391171300900492485410820816776169337906664113640534233395265693079331623815877706966485665035195718267579599656846149790444251708817155328104962344312077479381238016056052425639817103177453145414527090688, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 119 =
    (fun b => source_119_data.getD b.val zero) from funext source_119_chunks]
  decide +kernel

theorem orbit_c5_step_119 : checkStep 2 (original .c5) witness_c5 119 = true := by
  unfold checkStep
  rw [source_119]
  decide +kernel

end Brent.Paper2.Orbit
