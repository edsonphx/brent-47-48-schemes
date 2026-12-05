import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.KM47

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_96_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨16143900890490951729135488264098404954797713272248023906999120788885958611128197796057077813504943297352931385010988868620004834240248880700251260391678404740624159870579740284343577444975237919896395113123610675252882519018039056250927952820781298972158407044011964399291977693465518832517977977845310528779902220013340138745484919902436419144176567699304873984, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_96_0 : sourceChunk .km47 96 0 =
    source_96_data.getD 0 zero := by decide +kernel

private theorem source_96_1 : sourceChunk .km47 96 1 =
    source_96_data.getD 1 zero := by decide +kernel

private theorem source_96_2 : sourceChunk .km47 96 2 =
    source_96_data.getD 2 zero := by decide +kernel

private theorem source_96_3 : sourceChunk .km47 96 3 =
    source_96_data.getD 3 zero := by decide +kernel

private theorem source_96_4 : sourceChunk .km47 96 4 =
    source_96_data.getD 4 zero := by decide +kernel

private theorem source_96_5 : sourceChunk .km47 96 5 =
    source_96_data.getD 5 zero := by decide +kernel

private theorem source_96_chunks (b : Fin 6) : sourceChunk .km47 96 b =
    source_96_data.getD b.val zero := by
  fin_cases b
  · exact source_96_0
  · exact source_96_1
  · exact source_96_2
  · exact source_96_3
  · exact source_96_4
  · exact source_96_5

private theorem source_96 : pack 2 (original .km47 96) = (⟨16143900890490951729135488264098404954797713272248023906999120788885958611128197796057077813504943297352931385010988868620004834240248880700251260391678404740624159870579740284343577444975237919896395113123610675252882519018039056250927952820781298972158407044011964399291977693465518832517977977845310528779902220013340138745484919902436419144176567699304873984, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 96 =
    (fun b => source_96_data.getD b.val zero) from funext source_96_chunks]
  decide +kernel

theorem orbit_km47_step_96 : checkStep 2 (original .km47) witness_km47 96 = true := by
  unfold checkStep
  rw [source_96]
  decide +kernel

private def source_97_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨16143950356161000837814036261714832325729519927113592973814158362884747794656905909029107506370661844767987983694840995145362801347101491962228376278190835499110272636670580192937866821396476669684124808768968255282334136119712738787616139564489542653279040874615875181048030626682669465534981288832828176136075499160467483580188439193919122787841001758256005120, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_97_0 : sourceChunk .km47 97 0 =
    source_97_data.getD 0 zero := by decide +kernel

private theorem source_97_1 : sourceChunk .km47 97 1 =
    source_97_data.getD 1 zero := by decide +kernel

private theorem source_97_2 : sourceChunk .km47 97 2 =
    source_97_data.getD 2 zero := by decide +kernel

private theorem source_97_3 : sourceChunk .km47 97 3 =
    source_97_data.getD 3 zero := by decide +kernel

private theorem source_97_4 : sourceChunk .km47 97 4 =
    source_97_data.getD 4 zero := by decide +kernel

private theorem source_97_5 : sourceChunk .km47 97 5 =
    source_97_data.getD 5 zero := by decide +kernel

private theorem source_97_chunks (b : Fin 6) : sourceChunk .km47 97 b =
    source_97_data.getD b.val zero := by
  fin_cases b
  · exact source_97_0
  · exact source_97_1
  · exact source_97_2
  · exact source_97_3
  · exact source_97_4
  · exact source_97_5

private theorem source_97 : pack 2 (original .km47 97) = (⟨16143950356161000837814036261714832325729519927113592973814158362884747794656905909029107506370661844767987983694840995145362801347101491962228376278190835499110272636670580192937866821396476669684124808768968255282334136119712738787616139564489542653279040874615875181048030626682669465534981288832828176136075499160467483580188439193919122787841001758256005120, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 97 =
    (fun b => source_97_data.getD b.val zero) from funext source_97_chunks]
  decide +kernel

theorem orbit_km47_step_97 : checkStep 2 (original .km47) witness_km47 97 = true := by
  unfold checkStep
  rw [source_97]
  decide +kernel

private def source_98_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨233099245024792191598180205430757150802330417926621930987886133883141270693050518147014311200785793363602356564402909356529595888035658605690051565757262287104879799461145045621267126927287107800618575593904650666702513253038259413591315884020669064458959713110332381606366002408544742431455252781578087250399713772643510453104763867958451911220570540056513254923710909906944, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_98_0 : sourceChunk .km47 98 0 =
    source_98_data.getD 0 zero := by decide +kernel

private theorem source_98_1 : sourceChunk .km47 98 1 =
    source_98_data.getD 1 zero := by decide +kernel

private theorem source_98_2 : sourceChunk .km47 98 2 =
    source_98_data.getD 2 zero := by decide +kernel

private theorem source_98_3 : sourceChunk .km47 98 3 =
    source_98_data.getD 3 zero := by decide +kernel

private theorem source_98_4 : sourceChunk .km47 98 4 =
    source_98_data.getD 4 zero := by decide +kernel

private theorem source_98_5 : sourceChunk .km47 98 5 =
    source_98_data.getD 5 zero := by decide +kernel

private theorem source_98_chunks (b : Fin 6) : sourceChunk .km47 98 b =
    source_98_data.getD b.val zero := by
  fin_cases b
  · exact source_98_0
  · exact source_98_1
  · exact source_98_2
  · exact source_98_3
  · exact source_98_4
  · exact source_98_5

private theorem source_98 : pack 2 (original .km47 98) = (⟨233099245024792191598180205430757150802330417926621930987886133883141270693050518147014311200785793363602356564402909356529595888035658605690051565757262287104879799461145045621267126927287107800618575593904650666702513253038259413591315884020669064458959713110332381606366002408544742431455252781578087250399713772643510453104763867958451911220570540056513254923710909906944, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 98 =
    (fun b => source_98_data.getD b.val zero) from funext source_98_chunks]
  decide +kernel

theorem orbit_km47_step_98 : checkStep 2 (original .km47) witness_km47 98 = true := by
  unfold checkStep
  rw [source_98]
  decide +kernel

private def source_99_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨233099850958236523734363915765677567267099404329724057103279326806870088233548094752335393943336445092834915144287556500005996365593204705544271696914006677025244429292372576250643497234351184650296034371518338589990441077176508206012998081045045356249117240536016411599698415275834075661965620251582442618608749527425200301610742844789907390653850184556574197793860641357824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_99_0 : sourceChunk .km47 99 0 =
    source_99_data.getD 0 zero := by decide +kernel

private theorem source_99_1 : sourceChunk .km47 99 1 =
    source_99_data.getD 1 zero := by decide +kernel

private theorem source_99_2 : sourceChunk .km47 99 2 =
    source_99_data.getD 2 zero := by decide +kernel

private theorem source_99_3 : sourceChunk .km47 99 3 =
    source_99_data.getD 3 zero := by decide +kernel

private theorem source_99_4 : sourceChunk .km47 99 4 =
    source_99_data.getD 4 zero := by decide +kernel

private theorem source_99_5 : sourceChunk .km47 99 5 =
    source_99_data.getD 5 zero := by decide +kernel

private theorem source_99_chunks (b : Fin 6) : sourceChunk .km47 99 b =
    source_99_data.getD b.val zero := by
  fin_cases b
  · exact source_99_0
  · exact source_99_1
  · exact source_99_2
  · exact source_99_3
  · exact source_99_4
  · exact source_99_5

private theorem source_99 : pack 2 (original .km47 99) = (⟨233099850958236523734363915765677567267099404329724057103279326806870088233548094752335393943336445092834915144287556500005996365593204705544271696914006677025244429292372576250643497234351184650296034371518338589990441077176508206012998081045045356249117240536016411599698415275834075661965620251582442618608749527425200301610742844789907390653850184556574197793860641357824, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 99 =
    (fun b => source_99_data.getD b.val zero) from funext source_99_chunks]
  decide +kernel

theorem orbit_km47_step_99 : checkStep 2 (original .km47) witness_km47 99 = true := by
  unfold checkStep
  rw [source_99]
  decide +kernel

private def source_100_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨60428454330906556487988470926503312589146065694377041965457270686339725296665332193777538933584720293698647236482964894230009414678160458326075420542539043247516903878633157391046696944325812120697275748002285242003030906368024042291552505664345716293310153854070469852059203367031575493355259460814512125994088809415320940913137691820623878576989261112814955304160168340701810071678484480, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_100_0 : sourceChunk .km47 100 0 =
    source_100_data.getD 0 zero := by decide +kernel

private theorem source_100_1 : sourceChunk .km47 100 1 =
    source_100_data.getD 1 zero := by decide +kernel

private theorem source_100_2 : sourceChunk .km47 100 2 =
    source_100_data.getD 2 zero := by decide +kernel

private theorem source_100_3 : sourceChunk .km47 100 3 =
    source_100_data.getD 3 zero := by decide +kernel

private theorem source_100_4 : sourceChunk .km47 100 4 =
    source_100_data.getD 4 zero := by decide +kernel

private theorem source_100_5 : sourceChunk .km47 100 5 =
    source_100_data.getD 5 zero := by decide +kernel

private theorem source_100_chunks (b : Fin 6) : sourceChunk .km47 100 b =
    source_100_data.getD b.val zero := by
  fin_cases b
  · exact source_100_0
  · exact source_100_1
  · exact source_100_2
  · exact source_100_3
  · exact source_100_4
  · exact source_100_5

private theorem source_100 : pack 2 (original .km47 100) = (⟨60428454330906556487988470926503312589146065694377041965457270686339725296665332193777538933584720293698647236482964894230009414678160458326075420542539043247516903878633157391046696944325812120697275748002285242003030906368024042291552505664345716293310153854070469852059203367031575493355259460814512125994088809415320940913137691820623878576989261112814955304160168340701810071678484480, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 100 =
    (fun b => source_100_data.getD b.val zero) from funext source_100_chunks]
  decide +kernel

theorem orbit_km47_step_100 : checkStep 2 (original .km47) witness_km47 100 = true := by
  unfold checkStep
  rw [source_100]
  decide +kernel

private def source_101_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨60428626792533442682472321726341705792792481531196170040012029254380551432768473818318199791654931732210736164878088526066705563801720896864858696189125234395471769240910895796634046218276721056932596231666847413632870831732615782230540116797760811897088374398912642371822473705619781726446292467711229396559643373930667761116866752960354256891233885736822769735316730460053851310617788416, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_101_0 : sourceChunk .km47 101 0 =
    source_101_data.getD 0 zero := by decide +kernel

private theorem source_101_1 : sourceChunk .km47 101 1 =
    source_101_data.getD 1 zero := by decide +kernel

private theorem source_101_2 : sourceChunk .km47 101 2 =
    source_101_data.getD 2 zero := by decide +kernel

private theorem source_101_3 : sourceChunk .km47 101 3 =
    source_101_data.getD 3 zero := by decide +kernel

private theorem source_101_4 : sourceChunk .km47 101 4 =
    source_101_data.getD 4 zero := by decide +kernel

private theorem source_101_5 : sourceChunk .km47 101 5 =
    source_101_data.getD 5 zero := by decide +kernel

private theorem source_101_chunks (b : Fin 6) : sourceChunk .km47 101 b =
    source_101_data.getD b.val zero := by
  fin_cases b
  · exact source_101_0
  · exact source_101_1
  · exact source_101_2
  · exact source_101_3
  · exact source_101_4
  · exact source_101_5

private theorem source_101 : pack 2 (original .km47 101) = (⟨60428626792533442682472321726341705792792481531196170040012029254380551432768473818318199791654931732210736164878088526066705563801720896864858696189125234395471769240910895796634046218276721056932596231666847413632870831732615782230540116797760811897088374398912642371822473705619781726446292467711229396559643373930667761116866752960354256891233885736822769735316730460053851310617788416, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 101 =
    (fun b => source_101_data.getD b.val zero) from funext source_101_chunks]
  decide +kernel

theorem orbit_km47_step_101 : checkStep 2 (original .km47) witness_km47 101 = true := by
  unfold checkStep
  rw [source_101]
  decide +kernel

private def source_102_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨22633876919547929155199956044347287822000919221296711365754754174563364131247345864796579600914547433890801350237148615642823097960603956059016083151049678631485081372070745163044102734895049955747532634903820411530373971069303033376432651475315113226578591601957441618050472112813064597502809050252875526185214854515474430285728727421010612690436502472800967643287685353841233773015320787616712682897408, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_102_0 : sourceChunk .km47 102 0 =
    source_102_data.getD 0 zero := by decide +kernel

private theorem source_102_1 : sourceChunk .km47 102 1 =
    source_102_data.getD 1 zero := by decide +kernel

private theorem source_102_2 : sourceChunk .km47 102 2 =
    source_102_data.getD 2 zero := by decide +kernel

private theorem source_102_3 : sourceChunk .km47 102 3 =
    source_102_data.getD 3 zero := by decide +kernel

private theorem source_102_4 : sourceChunk .km47 102 4 =
    source_102_data.getD 4 zero := by decide +kernel

private theorem source_102_5 : sourceChunk .km47 102 5 =
    source_102_data.getD 5 zero := by decide +kernel

private theorem source_102_chunks (b : Fin 6) : sourceChunk .km47 102 b =
    source_102_data.getD b.val zero := by
  fin_cases b
  · exact source_102_0
  · exact source_102_1
  · exact source_102_2
  · exact source_102_3
  · exact source_102_4
  · exact source_102_5

private theorem source_102 : pack 2 (original .km47 102) = (⟨22633876919547929155199956044347287822000919221296711365754754174563364131247345864796579600914547433890801350237148615642823097960603956059016083151049678631485081372070745163044102734895049955747532634903820411530373971069303033376432651475315113226578591601957441618050472112813064597502809050252875526185214854515474430285728727421010612690436502472800967643287685353841233773015320787616712682897408, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 102 =
    (fun b => source_102_data.getD b.val zero) from funext source_102_chunks]
  decide +kernel

theorem orbit_km47_step_102 : checkStep 2 (original .km47) witness_km47 102 = true := by
  unfold checkStep
  rw [source_102]
  decide +kernel

private def source_103_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨22634291572671386737079734778744916875183749110138255317969269511424531084789296628390383131793442218121770878314893463447665051146969738941701815999155962060996112459667792598119074255754113302685725516315593389633028098732996381376001939946953425208229415821176346042701102767686529094081356899788348460106776013348313671115027982673713230426784482656119766940702789877083049699354346481684560033611776, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_103_0 : sourceChunk .km47 103 0 =
    source_103_data.getD 0 zero := by decide +kernel

private theorem source_103_1 : sourceChunk .km47 103 1 =
    source_103_data.getD 1 zero := by decide +kernel

private theorem source_103_2 : sourceChunk .km47 103 2 =
    source_103_data.getD 2 zero := by decide +kernel

private theorem source_103_3 : sourceChunk .km47 103 3 =
    source_103_data.getD 3 zero := by decide +kernel

private theorem source_103_4 : sourceChunk .km47 103 4 =
    source_103_data.getD 4 zero := by decide +kernel

private theorem source_103_5 : sourceChunk .km47 103 5 =
    source_103_data.getD 5 zero := by decide +kernel

private theorem source_103_chunks (b : Fin 6) : sourceChunk .km47 103 b =
    source_103_data.getD b.val zero := by
  fin_cases b
  · exact source_103_0
  · exact source_103_1
  · exact source_103_2
  · exact source_103_3
  · exact source_103_4
  · exact source_103_5

private theorem source_103 : pack 2 (original .km47 103) = (⟨22634291572671386737079734778744916875183749110138255317969269511424531084789296628390383131793442218121770878314893463447665051146969738941701815999155962060996112459667792598119074255754113302685725516315593389633028098732996381376001939946953425208229415821176346042701102767686529094081356899788348460106776013348313671115027982673713230426784482656119766940702789877083049699354346481684560033611776, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 103 =
    (fun b => source_103_data.getD b.val zero) from funext source_103_chunks]
  decide +kernel

theorem orbit_km47_step_103 : checkStep 2 (original .km47) witness_km47 103 = true := by
  unfold checkStep
  rw [source_103]
  decide +kernel

private def source_104_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨6469822139977102584638752346673621377112598318924147741563463090977707169174441784643800720172822373495842361298288442684764247366793459734774835796488087430544559932400286383823646863174658482262005704201147214051356621634654524524966200232414034958988953443772350411822631363999906701821248621365397457627642857881818083027063531192418013242557490165211882956674806318945581495288328924260600146675520439366579126272, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_104_0 : sourceChunk .km47 104 0 =
    source_104_data.getD 0 zero := by decide +kernel

private theorem source_104_1 : sourceChunk .km47 104 1 =
    source_104_data.getD 1 zero := by decide +kernel

private theorem source_104_2 : sourceChunk .km47 104 2 =
    source_104_data.getD 2 zero := by decide +kernel

private theorem source_104_3 : sourceChunk .km47 104 3 =
    source_104_data.getD 3 zero := by decide +kernel

private theorem source_104_4 : sourceChunk .km47 104 4 =
    source_104_data.getD 4 zero := by decide +kernel

private theorem source_104_5 : sourceChunk .km47 104 5 =
    source_104_data.getD 5 zero := by decide +kernel

private theorem source_104_chunks (b : Fin 6) : sourceChunk .km47 104 b =
    source_104_data.getD b.val zero := by
  fin_cases b
  · exact source_104_0
  · exact source_104_1
  · exact source_104_2
  · exact source_104_3
  · exact source_104_4
  · exact source_104_5

private theorem source_104 : pack 2 (original .km47 104) = (⟨6469822139977102584638752346673621377112598318924147741563463090977707169174441784643800720172822373495842361298288442684764247366793459734774835796488087430544559932400286383823646863174658482262005704201147214051356621634654524524966200232414034958988953443772350411822631363999906701821248621365397457627642857881818083027063531192418013242557490165211882956674806318945581495288328924260600146675520439366579126272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 104 =
    (fun b => source_104_data.getD b.val zero) from funext source_104_chunks]
  decide +kernel

theorem orbit_km47_step_104 : checkStep 2 (original .km47) witness_km47 104 = true := by
  unfold checkStep
  rw [source_104]
  decide +kernel

private def source_105_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨6469841818875334483949754997640115349170177103530423967707270402093918933635026548767328039690558924227055571207125004652412381406911839962345926238842833186229178447484014485460300306467545161612919678452026199548603392372886786355424578753028046011536856789018807673107067389136868912430988103140722300859331872802364342051005422812174923181573926185876333147205817275567896347098306936924732424203083675539876085760, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_105_0 : sourceChunk .km47 105 0 =
    source_105_data.getD 0 zero := by decide +kernel

private theorem source_105_1 : sourceChunk .km47 105 1 =
    source_105_data.getD 1 zero := by decide +kernel

private theorem source_105_2 : sourceChunk .km47 105 2 =
    source_105_data.getD 2 zero := by decide +kernel

private theorem source_105_3 : sourceChunk .km47 105 3 =
    source_105_data.getD 3 zero := by decide +kernel

private theorem source_105_4 : sourceChunk .km47 105 4 =
    source_105_data.getD 4 zero := by decide +kernel

private theorem source_105_5 : sourceChunk .km47 105 5 =
    source_105_data.getD 5 zero := by decide +kernel

private theorem source_105_chunks (b : Fin 6) : sourceChunk .km47 105 b =
    source_105_data.getD b.val zero := by
  fin_cases b
  · exact source_105_0
  · exact source_105_1
  · exact source_105_2
  · exact source_105_3
  · exact source_105_4
  · exact source_105_5

private theorem source_105 : pack 2 (original .km47 105) = (⟨6469841818875334483949754997640115349170177103530423967707270402093918933635026548767328039690558924227055571207125004652412381406911839962345926238842833186229178447484014485460300306467545161612919678452026199548603392372886786355424578753028046011536856789018807673107067389136868912430988103140722300859331872802364342051005422812174923181573926185876333147205817275567896347098306936924732424203083675539876085760, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 105 =
    (fun b => source_105_data.getD b.val zero) from funext source_105_chunks]
  decide +kernel

theorem orbit_km47_step_105 : checkStep 2 (original .km47) witness_km47 105 = true := by
  unfold checkStep
  rw [source_105]
  decide +kernel

private def source_106_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1856837151982847993464981266248254079089547253912448675359249821304092055994604463595865008391692687348041845879377676696416573482029618095520804677196730288672243446783867039525253359332489680271855651773029651252777515047301130430938964058797719141891051728307439684793670865244322268804493475520110552570807088183467668969190573610914403058430584843810628225030645519515954591128013373011190651829613487301870783576351692554240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_106_0 : sourceChunk .km47 106 0 =
    source_106_data.getD 0 zero := by decide +kernel

private theorem source_106_1 : sourceChunk .km47 106 1 =
    source_106_data.getD 1 zero := by decide +kernel

private theorem source_106_2 : sourceChunk .km47 106 2 =
    source_106_data.getD 2 zero := by decide +kernel

private theorem source_106_3 : sourceChunk .km47 106 3 =
    source_106_data.getD 3 zero := by decide +kernel

private theorem source_106_4 : sourceChunk .km47 106 4 =
    source_106_data.getD 4 zero := by decide +kernel

private theorem source_106_5 : sourceChunk .km47 106 5 =
    source_106_data.getD 5 zero := by decide +kernel

private theorem source_106_chunks (b : Fin 6) : sourceChunk .km47 106 b =
    source_106_data.getD b.val zero := by
  fin_cases b
  · exact source_106_0
  · exact source_106_1
  · exact source_106_2
  · exact source_106_3
  · exact source_106_4
  · exact source_106_5

private theorem source_106 : pack 2 (original .km47 106) = (⟨1856837151982847993464981266248254079089547253912448675359249821304092055994604463595865008391692687348041845879377676696416573482029618095520804677196730288672243446783867039525253359332489680271855651773029651252777515047301130430938964058797719141891051728307439684793670865244322268804493475520110552570807088183467668969190573610914403058430584843810628225030645519515954591128013373011190651829613487301870783576351692554240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 106 =
    (fun b => source_106_data.getD b.val zero) from funext source_106_chunks]
  decide +kernel

theorem orbit_km47_step_106 : checkStep 2 (original .km47) witness_km47 106 = true := by
  unfold checkStep
  rw [source_106]
  decide +kernel

private def source_107_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1880410279232154539911554272315916605366992033137625327081224667254257470238391271206384931669932158059995807144748074122673999744321376463864998494087834893056485200583457295519684597064381175622237659614550696501025114719038129633660232653693530108992752684374062891727365870942233310101515482804388951606510915922645208780613193934550365504522069822545712190119188510588676192914806441449017614685021407772248750383834786168832, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_107_0 : sourceChunk .km47 107 0 =
    source_107_data.getD 0 zero := by decide +kernel

private theorem source_107_1 : sourceChunk .km47 107 1 =
    source_107_data.getD 1 zero := by decide +kernel

private theorem source_107_2 : sourceChunk .km47 107 2 =
    source_107_data.getD 2 zero := by decide +kernel

private theorem source_107_3 : sourceChunk .km47 107 3 =
    source_107_data.getD 3 zero := by decide +kernel

private theorem source_107_4 : sourceChunk .km47 107 4 =
    source_107_data.getD 4 zero := by decide +kernel

private theorem source_107_5 : sourceChunk .km47 107 5 =
    source_107_data.getD 5 zero := by decide +kernel

private theorem source_107_chunks (b : Fin 6) : sourceChunk .km47 107 b =
    source_107_data.getD b.val zero := by
  fin_cases b
  · exact source_107_0
  · exact source_107_1
  · exact source_107_2
  · exact source_107_3
  · exact source_107_4
  · exact source_107_5

private theorem source_107 : pack 2 (original .km47 107) = (⟨1880410279232154539911554272315916605366992033137625327081224667254257470238391271206384931669932158059995807144748074122673999744321376463864998494087834893056485200583457295519684597064381175622237659614550696501025114719038129633660232653693530108992752684374062891727365870942233310101515482804388951606510915922645208780613193934550365504522069822545712190119188510588676192914806441449017614685021407772248750383834786168832, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 107 =
    (fun b => source_107_data.getD b.val zero) from funext source_107_chunks]
  decide +kernel

theorem orbit_km47_step_107 : checkStep 2 (original .km47) witness_km47 107 = true := by
  unfold checkStep
  rw [source_107]
  decide +kernel

private def source_108_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3077382006996695590723669026925011042409541941184795326293309556528676320513045151223832224198437347690716826962236638051336445932186026388935402292365954403259780664410718254378075041260024541246712457082647979825457186429494183577707529996432033507404403075009259687983816990658396471009009273228105961027242790034927772243550413541538417855669259840498602798152136096858619853046318629470738077609434620599823057188566018735082576303294282465280, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_108_0 : sourceChunk .km47 108 0 =
    source_108_data.getD 0 zero := by decide +kernel

private theorem source_108_1 : sourceChunk .km47 108 1 =
    source_108_data.getD 1 zero := by decide +kernel

private theorem source_108_2 : sourceChunk .km47 108 2 =
    source_108_data.getD 2 zero := by decide +kernel

private theorem source_108_3 : sourceChunk .km47 108 3 =
    source_108_data.getD 3 zero := by decide +kernel

private theorem source_108_4 : sourceChunk .km47 108 4 =
    source_108_data.getD 4 zero := by decide +kernel

private theorem source_108_5 : sourceChunk .km47 108 5 =
    source_108_data.getD 5 zero := by decide +kernel

private theorem source_108_chunks (b : Fin 6) : sourceChunk .km47 108 b =
    source_108_data.getD b.val zero := by
  fin_cases b
  · exact source_108_0
  · exact source_108_1
  · exact source_108_2
  · exact source_108_3
  · exact source_108_4
  · exact source_108_5

private theorem source_108 : pack 2 (original .km47 108) = (⟨3077382006996695590723669026925011042409541941184795326293309556528676320513045151223832224198437347690716826962236638051336445932186026388935402292365954403259780664410718254378075041260024541246712457082647979825457186429494183577707529996432033507404403075009259687983816990658396471009009273228105961027242790034927772243550413541538417855669259840498602798152136096858619853046318629470738077609434620599823057188566018735082576303294282465280, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 108 =
    (fun b => source_108_data.getD b.val zero) from funext source_108_chunks]
  decide +kernel

theorem orbit_km47_step_108 : checkStep 2 (original .km47) witness_km47 108 = true := by
  unfold checkStep
  rw [source_108]
  decide +kernel

private def source_109_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3077386445955832547506674006703660442437764062007288909381145020322322005963145125352117728026554876640214187969666503106465697475676556502199192622078192964033213406534631852190363820815196789085341599659025534098399712868790893344093585644833541277136275790882329168704548599748341816490741128841450197510319012751420075631328410098717912846748408368164389698454381461351070197740254891966231818693953951192378867617303528306597354289316614897664, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_109_0 : sourceChunk .km47 109 0 =
    source_109_data.getD 0 zero := by decide +kernel

private theorem source_109_1 : sourceChunk .km47 109 1 =
    source_109_data.getD 1 zero := by decide +kernel

private theorem source_109_2 : sourceChunk .km47 109 2 =
    source_109_data.getD 2 zero := by decide +kernel

private theorem source_109_3 : sourceChunk .km47 109 3 =
    source_109_data.getD 3 zero := by decide +kernel

private theorem source_109_4 : sourceChunk .km47 109 4 =
    source_109_data.getD 4 zero := by decide +kernel

private theorem source_109_5 : sourceChunk .km47 109 5 =
    source_109_data.getD 5 zero := by decide +kernel

private theorem source_109_chunks (b : Fin 6) : sourceChunk .km47 109 b =
    source_109_data.getD b.val zero := by
  fin_cases b
  · exact source_109_0
  · exact source_109_1
  · exact source_109_2
  · exact source_109_3
  · exact source_109_4
  · exact source_109_5

private theorem source_109 : pack 2 (original .km47 109) = (⟨3077386445955832547506674006703660442437764062007288909381145020322322005963145125352117728026554876640214187969666503106465697475676556502199192622078192964033213406534631852190363820815196789085341599659025534098399712868790893344093585644833541277136275790882329168704548599748341816490741128841450197510319012751420075631328410098717912846748408368164389698454381461351070197740254891966231818693953951192378867617303528306597354289316614897664, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 109 =
    (fun b => source_109_data.getD b.val zero) from funext source_109_chunks]
  decide +kernel

theorem orbit_km47_step_109 : checkStep 2 (original .km47) witness_km47 109 = true := by
  unfold checkStep
  rw [source_109]
  decide +kernel

private def source_110_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨822062393213297783147521592819082609223219122195253800564276516206038215247577864148212833279335217069995712659268066814045965990815702181738383724640735176122420855124900717136409438552737412809453488695471999127766143553084679902938678579437069390109337169181674429738498027500651492713971321325443297054233301801976355799202189704679798904890246690633000864766549608524421716259046796882855702000004102813020212317510176153243438645086337028325376, 0⟩ : Row), (⟨2353820729415070887285270123074525500890716062446961866562182655337165421476370313153403343854830126624461685821179692175646891580854451489228137683487084620561731776739868383565216872966485839528169475720105293024997408064359960067833385861425300747068179337248340505497532573517204519933392738249790889033563446395724210881888898448791756298906816003760645501674699495582662725763198304496946655451426275631828943260455049816919768871485579088727543711268864, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_110_0 : sourceChunk .km47 110 0 =
    source_110_data.getD 0 zero := by decide +kernel

private theorem source_110_1 : sourceChunk .km47 110 1 =
    source_110_data.getD 1 zero := by decide +kernel

private theorem source_110_2 : sourceChunk .km47 110 2 =
    source_110_data.getD 2 zero := by decide +kernel

private theorem source_110_3 : sourceChunk .km47 110 3 =
    source_110_data.getD 3 zero := by decide +kernel

private theorem source_110_4 : sourceChunk .km47 110 4 =
    source_110_data.getD 4 zero := by decide +kernel

private theorem source_110_5 : sourceChunk .km47 110 5 =
    source_110_data.getD 5 zero := by decide +kernel

private theorem source_110_chunks (b : Fin 6) : sourceChunk .km47 110 b =
    source_110_data.getD b.val zero := by
  fin_cases b
  · exact source_110_0
  · exact source_110_1
  · exact source_110_2
  · exact source_110_3
  · exact source_110_4
  · exact source_110_5

private theorem source_110 : pack 2 (original .km47 110) = (⟨2353820730237133280498567906222047093709798671670180988757436455901441937682408528400981208003042959903796902891175404834914958394900417480043839865225468345202466952862289238690117590102895278080906888529558781720469407192126103620918065764363979326505248727357677674679207003255702547434044230963762210359006743449957512683865254247993946003586614908650892192307700360349212334287620020755993452334281977631833046073475262134429945024729017733813880739594240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 110 =
    (fun b => source_110_data.getD b.val zero) from funext source_110_chunks]
  decide +kernel

theorem orbit_km47_step_110 : checkStep 2 (original .km47) witness_km47 110 = true := by
  unfold checkStep
  rw [source_110]
  decide +kernel

private def source_111_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2367958904815841523095973832250259191377609670960132659691221720611382361512966181573831069275241888714202930912354051493660338421998170732365526979222465299417106043519626718723364329297892594440363053868426590824865696033321060759149257693797700935924516083951320890885668325747996311246249880520529247976411309570412426148294821104522101718895057060103424170584652304056300788729104508454788427790958122193735916757741046270690802095872589709317351462141952, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_111_0 : sourceChunk .km47 111 0 =
    source_111_data.getD 0 zero := by decide +kernel

private theorem source_111_1 : sourceChunk .km47 111 1 =
    source_111_data.getD 1 zero := by decide +kernel

private theorem source_111_2 : sourceChunk .km47 111 2 =
    source_111_data.getD 2 zero := by decide +kernel

private theorem source_111_3 : sourceChunk .km47 111 3 =
    source_111_data.getD 3 zero := by decide +kernel

private theorem source_111_4 : sourceChunk .km47 111 4 =
    source_111_data.getD 4 zero := by decide +kernel

private theorem source_111_5 : sourceChunk .km47 111 5 =
    source_111_data.getD 5 zero := by decide +kernel

private theorem source_111_chunks (b : Fin 6) : sourceChunk .km47 111 b =
    source_111_data.getD b.val zero := by
  fin_cases b
  · exact source_111_0
  · exact source_111_1
  · exact source_111_2
  · exact source_111_3
  · exact source_111_4
  · exact source_111_5

private theorem source_111 : pack 2 (original .km47 111) = (⟨2367958904815841523095973832250259191377609670960132659691221720611382361512966181573831069275241888714202930912354051493660338421998170732365526979222465299417106043519626718723364329297892594440363053868426590824865696033321060759149257693797700935924516083951320890885668325747996311246249880520529247976411309570412426148294821104522101718895057060103424170584652304056300788729104508454788427790958122193735916757741046270690802095872589709317351462141952, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 111 =
    (fun b => source_111_data.getD b.val zero) from funext source_111_chunks]
  decide +kernel

theorem orbit_km47_step_111 : checkStep 2 (original .km47) witness_km47 111 = true := by
  unfold checkStep
  rw [source_111]
  decide +kernel

private def source_112_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨299137548268908755831519914972456718310459255415952684266892988340112263518594502588720037356773742859010257135781651211922951123653564174664487197242203951962536059919280466871719811544988863641544238346690792894314779497560790310514434227872287988618724667873223727690891800675782766489434354364690373349176226444564523347419955141212049450297002901833489195764976236869749293996810914966618270417591359171045778347166669345991696015436673519783420882167583912271774721507328, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_112_0 : sourceChunk .km47 112 0 =
    source_112_data.getD 0 zero := by decide +kernel

private theorem source_112_1 : sourceChunk .km47 112 1 =
    source_112_data.getD 1 zero := by decide +kernel

private theorem source_112_2 : sourceChunk .km47 112 2 =
    source_112_data.getD 2 zero := by decide +kernel

private theorem source_112_3 : sourceChunk .km47 112 3 =
    source_112_data.getD 3 zero := by decide +kernel

private theorem source_112_4 : sourceChunk .km47 112 4 =
    source_112_data.getD 4 zero := by decide +kernel

private theorem source_112_5 : sourceChunk .km47 112 5 =
    source_112_data.getD 5 zero := by decide +kernel

private theorem source_112_chunks (b : Fin 6) : sourceChunk .km47 112 b =
    source_112_data.getD b.val zero := by
  fin_cases b
  · exact source_112_0
  · exact source_112_1
  · exact source_112_2
  · exact source_112_3
  · exact source_112_4
  · exact source_112_5

private theorem source_112 : pack 2 (original .km47 112) = (⟨299137548268908755831519914972456718310459255415952684266892988340112263518594502588720037356773742859010257135781651211922951123653564174664487197242203951962536059919280466871719811544988863641544238346690792894314779497560790310514434227872287988618724667873223727690891800675782766489434354364690373349176226444564523347419955141212049450297002901833489195764976236869749293996810914966618270417591359171045778347166669345991696015436673519783420882167583912271774721507328, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 112 =
    (fun b => source_112_data.getD b.val zero) from funext source_112_chunks]
  decide +kernel

theorem orbit_km47_step_112 : checkStep 2 (original .km47) witness_km47 112 = true := by
  unfold checkStep
  rw [source_112]
  decide +kernel

private def source_113_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨299143456144973743209240017079620104135727018995949996427791305517427446910940444369210090472571471807594868359939051941429602924328097501713117914401911989996881713281709340591116307411212913682170949644261594648751218066722057864862155322124803369907704387442539128727963226028696315451074926442920000594723381190166952858394558743970288687706875527569555504392073108252418503583747182497748284024674127862693166837762451875060708731303609310836511734826016027540333235535872, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_113_0 : sourceChunk .km47 113 0 =
    source_113_data.getD 0 zero := by decide +kernel

private theorem source_113_1 : sourceChunk .km47 113 1 =
    source_113_data.getD 1 zero := by decide +kernel

private theorem source_113_2 : sourceChunk .km47 113 2 =
    source_113_data.getD 2 zero := by decide +kernel

private theorem source_113_3 : sourceChunk .km47 113 3 =
    source_113_data.getD 3 zero := by decide +kernel

private theorem source_113_4 : sourceChunk .km47 113 4 =
    source_113_data.getD 4 zero := by decide +kernel

private theorem source_113_5 : sourceChunk .km47 113 5 =
    source_113_data.getD 5 zero := by decide +kernel

private theorem source_113_chunks (b : Fin 6) : sourceChunk .km47 113 b =
    source_113_data.getD b.val zero := by
  fin_cases b
  · exact source_113_0
  · exact source_113_1
  · exact source_113_2
  · exact source_113_3
  · exact source_113_4
  · exact source_113_5

private theorem source_113 : pack 2 (original .km47 113) = (⟨299143456144973743209240017079620104135727018995949996427791305517427446910940444369210090472571471807594868359939051941429602924328097501713117914401911989996881713281709340591116307411212913682170949644261594648751218066722057864862155322124803369907704387442539128727963226028696315451074926442920000594723381190166952858394558743970288687706875527569555504392073108252418503583747182497748284024674127862693166837762451875060708731303609310836511734826016027540333235535872, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 113 =
    (fun b => source_113_data.getD b.val zero) from funext source_113_chunks]
  decide +kernel

theorem orbit_km47_step_113 : checkStep 2 (original .km47) witness_km47 113 = true := by
  unfold checkStep
  rw [source_113]
  decide +kernel

private def source_114_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨93990401220172851365862239502467674417547724793526547019979120186741831937267405848774892149332918460873860405218934472089813029350966752110149862200194623122783205216780992928059982932030542425687110179681122314493748341235065298189259831193267812666632510840085403955485136824292700376868393720861167552813644422979063896281805855633060130755157298754556607412836738972699660550310564158041558057067861247965973929633274405515921311868961249501236524246204373952045363579271638945118552064, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_114_0 : sourceChunk .km47 114 0 =
    source_114_data.getD 0 zero := by decide +kernel

private theorem source_114_1 : sourceChunk .km47 114 1 =
    source_114_data.getD 1 zero := by decide +kernel

private theorem source_114_2 : sourceChunk .km47 114 2 =
    source_114_data.getD 2 zero := by decide +kernel

private theorem source_114_3 : sourceChunk .km47 114 3 =
    source_114_data.getD 3 zero := by decide +kernel

private theorem source_114_4 : sourceChunk .km47 114 4 =
    source_114_data.getD 4 zero := by decide +kernel

private theorem source_114_5 : sourceChunk .km47 114 5 =
    source_114_data.getD 5 zero := by decide +kernel

private theorem source_114_chunks (b : Fin 6) : sourceChunk .km47 114 b =
    source_114_data.getD b.val zero := by
  fin_cases b
  · exact source_114_0
  · exact source_114_1
  · exact source_114_2
  · exact source_114_3
  · exact source_114_4
  · exact source_114_5

private theorem source_114 : pack 2 (original .km47 114) = (⟨93990401220172851365862239502467674417547724793526547019979120186741831937267405848774892149332918460873860405218934472089813029350966752110149862200194623122783205216780992928059982932030542425687110179681122314493748341235065298189259831193267812666632510840085403955485136824292700376868393720861167552813644422979063896281805855633060130755157298754556607412836738972699660550310564158041558057067861247965973929633274405515921311868961249501236524246204373952045363579271638945118552064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 114 =
    (fun b => source_114_data.getD b.val zero) from funext source_114_chunks]
  decide +kernel

theorem orbit_km47_step_114 : checkStep 2 (original .km47) witness_km47 114 = true := by
  unfold checkStep
  rw [source_114]
  decide +kernel

private def source_115_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨93990971168605715570419145659876400449619295296730896251393973542893656577252848664304297613109743424428021170396325456309627532215942901738976851049716371606216724410959477142396620650945709427551739911608949900605019990846918087137340387769631109499122042822519226770180707577840264941226796534284602640361309671049346477208523879160690526462942805745617629385151617586407709368734645362291023140124452272674890771193124565771697699753121966793731563146153560927272543892184153098194780160, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_115_0 : sourceChunk .km47 115 0 =
    source_115_data.getD 0 zero := by decide +kernel

private theorem source_115_1 : sourceChunk .km47 115 1 =
    source_115_data.getD 1 zero := by decide +kernel

private theorem source_115_2 : sourceChunk .km47 115 2 =
    source_115_data.getD 2 zero := by decide +kernel

private theorem source_115_3 : sourceChunk .km47 115 3 =
    source_115_data.getD 3 zero := by decide +kernel

private theorem source_115_4 : sourceChunk .km47 115 4 =
    source_115_data.getD 4 zero := by decide +kernel

private theorem source_115_5 : sourceChunk .km47 115 5 =
    source_115_data.getD 5 zero := by decide +kernel

private theorem source_115_chunks (b : Fin 6) : sourceChunk .km47 115 b =
    source_115_data.getD b.val zero := by
  fin_cases b
  · exact source_115_0
  · exact source_115_1
  · exact source_115_2
  · exact source_115_3
  · exact source_115_4
  · exact source_115_5

private theorem source_115 : pack 2 (original .km47 115) = (⟨93990971168605715570419145659876400449619295296730896251393973542893656577252848664304297613109743424428021170396325456309627532215942901738976851049716371606216724410959477142396620650945709427551739911608949900605019990846918087137340387769631109499122042822519226770180707577840264941226796534284602640361309671049346477208523879160690526462942805745617629385151617586407709368734645362291023140124452272674890771193124565771697699753121966793731563146153560927272543892184153098194780160, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 115 =
    (fun b => source_115_data.getD b.val zero) from funext source_115_chunks]
  decide +kernel

theorem orbit_km47_step_115 : checkStep 2 (original .km47) witness_km47 115 = true := by
  unfold checkStep
  rw [source_115]
  decide +kernel

private def source_116_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨19738615953606289614101369572720678893040283510917956476363777272537830891537388632998127347943816403054452049333814416298030411831981088028381616945060270447442864238370813768987581830707330743043297798901665130983417173019159611104041014872646529101449630252550150207674650774278116513014681485612676317011001855010820754910560770238003848812551739913392806844642594903971416549109651865946014807440107095014020858061315638537900473076209556851146467814530568140463849605394633065700652589531458349039616, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_116_0 : sourceChunk .km47 116 0 =
    source_116_data.getD 0 zero := by decide +kernel

private theorem source_116_1 : sourceChunk .km47 116 1 =
    source_116_data.getD 1 zero := by decide +kernel

private theorem source_116_2 : sourceChunk .km47 116 2 =
    source_116_data.getD 2 zero := by decide +kernel

private theorem source_116_3 : sourceChunk .km47 116 3 =
    source_116_data.getD 3 zero := by decide +kernel

private theorem source_116_4 : sourceChunk .km47 116 4 =
    source_116_data.getD 4 zero := by decide +kernel

private theorem source_116_5 : sourceChunk .km47 116 5 =
    source_116_data.getD 5 zero := by decide +kernel

private theorem source_116_chunks (b : Fin 6) : sourceChunk .km47 116 b =
    source_116_data.getD b.val zero := by
  fin_cases b
  · exact source_116_0
  · exact source_116_1
  · exact source_116_2
  · exact source_116_3
  · exact source_116_4
  · exact source_116_5

private theorem source_116 : pack 2 (original .km47 116) = (⟨19738615953606289614101369572720678893040283510917956476363777272537830891537388632998127347943816403054452049333814416298030411831981088028381616945060270447442864238370813768987581830707330743043297798901665130983417173019159611104041014872646529101449630252550150207674650774278116513014681485612676317011001855010820754910560770238003848812551739913392806844642594903971416549109651865946014807440107095014020858061315638537900473076209556851146467814530568140463849605394633065700652589531458349039616, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 116 =
    (fun b => source_116_data.getD b.val zero) from funext source_116_chunks]
  decide +kernel

theorem orbit_km47_step_116 : checkStep 2 (original .km47) witness_km47 116 = true := by
  unfold checkStep
  rw [source_116]
  decide +kernel

private def source_117_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨19738660407089125735478735707459574193489787017834417907291442981752495121106500736380736085783171815197203622227541757820328607076366197719182976771810312566390418200017995983425193594423974050996789792136731382394380631756391661323282143505015765033959620384130109904390042226841191563108859810188938596335785016025130347017223987991135513909946020411332280894071985546093965612697941260156685026710230154944639648889156317776329067230977046518424880090031235892823588111025139304826843745415282733088768, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_117_0 : sourceChunk .km47 117 0 =
    source_117_data.getD 0 zero := by decide +kernel

private theorem source_117_1 : sourceChunk .km47 117 1 =
    source_117_data.getD 1 zero := by decide +kernel

private theorem source_117_2 : sourceChunk .km47 117 2 =
    source_117_data.getD 2 zero := by decide +kernel

private theorem source_117_3 : sourceChunk .km47 117 3 =
    source_117_data.getD 3 zero := by decide +kernel

private theorem source_117_4 : sourceChunk .km47 117 4 =
    source_117_data.getD 4 zero := by decide +kernel

private theorem source_117_5 : sourceChunk .km47 117 5 =
    source_117_data.getD 5 zero := by decide +kernel

private theorem source_117_chunks (b : Fin 6) : sourceChunk .km47 117 b =
    source_117_data.getD b.val zero := by
  fin_cases b
  · exact source_117_0
  · exact source_117_1
  · exact source_117_2
  · exact source_117_3
  · exact source_117_4
  · exact source_117_5

private theorem source_117 : pack 2 (original .km47 117) = (⟨19738660407089125735478735707459574193489787017834417907291442981752495121106500736380736085783171815197203622227541757820328607076366197719182976771810312566390418200017995983425193594423974050996789792136731382394380631756391661323282143505015765033959620384130109904390042226841191563108859810188938596335785016025130347017223987991135513909946020411332280894071985546093965612697941260156685026710230154944639648889156317776329067230977046518424880090031235892823588111025139304826843745415282733088768, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 117 =
    (fun b => source_117_data.getD b.val zero) from funext source_117_chunks]
  decide +kernel

theorem orbit_km47_step_117 : checkStep 2 (original .km47) witness_km47 117 = true := by
  unfold checkStep
  rw [source_117]
  decide +kernel

private def source_118_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨51713104192222322039395286010442784482596248599354052744928337521685007673997660469159132042228357955981637513261693281374909369389367528628204768248931736943503925624166524957269311645188124393808233555969317581898120511101614858704190312944268016578606278867269759211832840041545082487239624692721660153830777105973910794718845166711117525407640011982121499286742113129961581681773760072666964720582258352820793625003391601915363415484960613389873265887205982202726847132584830295001624170559808060279343657114402816, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_118_0 : sourceChunk .km47 118 0 =
    source_118_data.getD 0 zero := by decide +kernel

private theorem source_118_1 : sourceChunk .km47 118 1 =
    source_118_data.getD 1 zero := by decide +kernel

private theorem source_118_2 : sourceChunk .km47 118 2 =
    source_118_data.getD 2 zero := by decide +kernel

private theorem source_118_3 : sourceChunk .km47 118 3 =
    source_118_data.getD 3 zero := by decide +kernel

private theorem source_118_4 : sourceChunk .km47 118 4 =
    source_118_data.getD 4 zero := by decide +kernel

private theorem source_118_5 : sourceChunk .km47 118 5 =
    source_118_data.getD 5 zero := by decide +kernel

private theorem source_118_chunks (b : Fin 6) : sourceChunk .km47 118 b =
    source_118_data.getD b.val zero := by
  fin_cases b
  · exact source_118_0
  · exact source_118_1
  · exact source_118_2
  · exact source_118_3
  · exact source_118_4
  · exact source_118_5

private theorem source_118 : pack 2 (original .km47 118) = (⟨51713104192222322039395286010442784482596248599354052744928337521685007673997660469159132042228357955981637513261693281374909369389367528628204768248931736943503925624166524957269311645188124393808233555969317581898120511101614858704190312944268016578606278867269759211832840041545082487239624692721660153830777105973910794718845166711117525407640011982121499286742113129961581681773760072666964720582258352820793625003391601915363415484960613389873265887205982202726847132584830295001624170559808060279343657114402816, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 118 =
    (fun b => source_118_data.getD b.val zero) from funext source_118_chunks]
  decide +kernel

theorem orbit_km47_step_118 : checkStep 2 (original .km47) witness_km47 118 = true := by
  unfold checkStep
  rw [source_118]
  decide +kernel

private def source_119_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨51845305139933793174829987105053627493666295225011053638041382755547509478925287706784805280128569442491245456673998924949091880550771005531939420408350276372277932789395987321472838452664870089780708823781821069759724172758576148092508230394671560034538979268808398057406974546061375460228404802407591131554036225969170827168354934714485542540673404628890769522184020262549904740417984574437433392552137864417529352655601313250392155186213849563482677142606374767781354986209994664521267547375819768249533739982389248, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_119_0 : sourceChunk .km47 119 0 =
    source_119_data.getD 0 zero := by decide +kernel

private theorem source_119_1 : sourceChunk .km47 119 1 =
    source_119_data.getD 1 zero := by decide +kernel

private theorem source_119_2 : sourceChunk .km47 119 2 =
    source_119_data.getD 2 zero := by decide +kernel

private theorem source_119_3 : sourceChunk .km47 119 3 =
    source_119_data.getD 3 zero := by decide +kernel

private theorem source_119_4 : sourceChunk .km47 119 4 =
    source_119_data.getD 4 zero := by decide +kernel

private theorem source_119_5 : sourceChunk .km47 119 5 =
    source_119_data.getD 5 zero := by decide +kernel

private theorem source_119_chunks (b : Fin 6) : sourceChunk .km47 119 b =
    source_119_data.getD b.val zero := by
  fin_cases b
  · exact source_119_0
  · exact source_119_1
  · exact source_119_2
  · exact source_119_3
  · exact source_119_4
  · exact source_119_5

private theorem source_119 : pack 2 (original .km47 119) = (⟨51845305139933793174829987105053627493666295225011053638041382755547509478925287706784805280128569442491245456673998924949091880550771005531939420408350276372277932789395987321472838452664870089780708823781821069759724172758576148092508230394671560034538979268808398057406974546061375460228404802407591131554036225969170827168354934714485542540673404628890769522184020262549904740417984574437433392552137864417529352655601313250392155186213849563482677142606374767781354986209994664521267547375819768249533739982389248, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 119 =
    (fun b => source_119_data.getD b.val zero) from funext source_119_chunks]
  decide +kernel

theorem orbit_km47_step_119 : checkStep 2 (original .km47) witness_km47 119 = true := by
  unfold checkStep
  rw [source_119]
  decide +kernel

end Brent.Paper2.Orbit
