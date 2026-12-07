import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.Gamma47B

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_96_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨12940395640792948686135459417127516736494004892596330069280913992732733543364755154656991662981975395035348588688649917350477012400766631783613797143018286486676423362897201971450383116938458897217894514963761804839991215573065288489725968170667569561317467382537399540439402704921504434810218653486826997306317001085695931244052592317336491726428363368085585920, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_96_0 : sourceChunk .gamma47B 96 0 =
    source_96_data.getD 0 zero := by decide +kernel

private theorem source_96_1 : sourceChunk .gamma47B 96 1 =
    source_96_data.getD 1 zero := by decide +kernel

private theorem source_96_2 : sourceChunk .gamma47B 96 2 =
    source_96_data.getD 2 zero := by decide +kernel

private theorem source_96_3 : sourceChunk .gamma47B 96 3 =
    source_96_data.getD 3 zero := by decide +kernel

private theorem source_96_4 : sourceChunk .gamma47B 96 4 =
    source_96_data.getD 4 zero := by decide +kernel

private theorem source_96_5 : sourceChunk .gamma47B 96 5 =
    source_96_data.getD 5 zero := by decide +kernel

private theorem source_96_chunks (b : Fin 6) : sourceChunk .gamma47B 96 b =
    source_96_data.getD b.val zero := by
  fin_cases b
  · exact source_96_0
  · exact source_96_1
  · exact source_96_2
  · exact source_96_3
  · exact source_96_4
  · exact source_96_5

private theorem source_96 : pack 2 (original .gamma47B 96) = (⟨12940395640792948686135459417127516736494004892596330069280913992732733543364755154656991662981975395035348588688649917350477012400766631783613797143018286486676423362897201971450383116938458897217894514963761804839991215573065288489725968170667569561317467382537399540439402704921504434810218653486826997306317001085695931244052592317336491726428363368085585920, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 96 =
    (fun b => source_96_data.getD b.val zero) from funext source_96_chunks]
  decide +kernel

theorem orbit_gamma47B_step_96 : checkStep 2 (original .gamma47B) witness_gamma47B 96 = true := by
  unfold checkStep
  rw [source_96]
  decide +kernel

private def source_97_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨12940465685102757595571747829701301586234500104348985195169430923489824161206423025079828869814654218936382250478029976887480435814146006562464020647717005024632602410341316780362617012792129510540372343735580749436907015007214704917331179541767748114460568537828638893681651765174170273132401904582629730429469222914786542223240324829643223950278436013452820480, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_97_0 : sourceChunk .gamma47B 97 0 =
    source_97_data.getD 0 zero := by decide +kernel

private theorem source_97_1 : sourceChunk .gamma47B 97 1 =
    source_97_data.getD 1 zero := by decide +kernel

private theorem source_97_2 : sourceChunk .gamma47B 97 2 =
    source_97_data.getD 2 zero := by decide +kernel

private theorem source_97_3 : sourceChunk .gamma47B 97 3 =
    source_97_data.getD 3 zero := by decide +kernel

private theorem source_97_4 : sourceChunk .gamma47B 97 4 =
    source_97_data.getD 4 zero := by decide +kernel

private theorem source_97_5 : sourceChunk .gamma47B 97 5 =
    source_97_data.getD 5 zero := by decide +kernel

private theorem source_97_chunks (b : Fin 6) : sourceChunk .gamma47B 97 b =
    source_97_data.getD b.val zero := by
  fin_cases b
  · exact source_97_0
  · exact source_97_1
  · exact source_97_2
  · exact source_97_3
  · exact source_97_4
  · exact source_97_5

private theorem source_97 : pack 2 (original .gamma47B 97) = (⟨12940465685102757595571747829701301586234500104348985195169430923489824161206423025079828869814654218936382250478029976887480435814146006562464020647717005024632602410341316780362617012792129510540372343735580749436907015007214704917331179541767748114460568537828638893681651765174170273132401904582629730429469222914786542223240324829643223950278436013452820480, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 97 =
    (fun b => source_97_data.getD b.val zero) from funext source_97_chunks]
  decide +kernel

theorem orbit_gamma47B_step_97 : checkStep 2 (original .gamma47B) witness_gamma47B 97 = true := by
  unfold checkStep
  rw [source_97]
  decide +kernel

private def source_98_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7469233635931181369245352769187276515563020496541190231830368032668695313591063331846243299452998070243309517411296031802606034729437503361817166808637176218334668843449187587160225459586093267927772838385070831743521010573107955266722203057519717091918760719842277596033984033188883687038901951502971232350857031394540381049943704986947937584683864342117696841756713156608, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_98_0 : sourceChunk .gamma47B 98 0 =
    source_98_data.getD 0 zero := by decide +kernel

private theorem source_98_1 : sourceChunk .gamma47B 98 1 =
    source_98_data.getD 1 zero := by decide +kernel

private theorem source_98_2 : sourceChunk .gamma47B 98 2 =
    source_98_data.getD 2 zero := by decide +kernel

private theorem source_98_3 : sourceChunk .gamma47B 98 3 =
    source_98_data.getD 3 zero := by decide +kernel

private theorem source_98_4 : sourceChunk .gamma47B 98 4 =
    source_98_data.getD 4 zero := by decide +kernel

private theorem source_98_5 : sourceChunk .gamma47B 98 5 =
    source_98_data.getD 5 zero := by decide +kernel

private theorem source_98_chunks (b : Fin 6) : sourceChunk .gamma47B 98 b =
    source_98_data.getD b.val zero := by
  fin_cases b
  · exact source_98_0
  · exact source_98_1
  · exact source_98_2
  · exact source_98_3
  · exact source_98_4
  · exact source_98_5

private theorem source_98 : pack 2 (original .gamma47B 98) = (⟨7469233635931181369245352769187276515563020496541190231830368032668695313591063331846243299452998070243309517411296031802606034729437503361817166808637176218334668843449187587160225459586093267927772838385070831743521010573107955266722203057519717091918760719842277596033984033188883687038901951502971232350857031394540381049943704986947937584683864342117696841756713156608, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 98 =
    (fun b => source_98_data.getD b.val zero) from funext source_98_chunks]
  decide +kernel

theorem orbit_gamma47B_step_98 : checkStep 2 (original .gamma47B) witness_gamma47B 98 = true := by
  unfold checkStep
  rw [source_98]
  decide +kernel

private def source_99_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7493793706173503089231414336493560989977241571948950346132892818294210249176383470017077212663997809834304072749565394308746538662658811823228702363603633552940508201905274322738082716678876731303892158681420719987508497130687303798393720210420878431389906807782885480771067816062794424807442156302341521262950922103254302071348042438765352333893466328270035301704648359936, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_99_0 : sourceChunk .gamma47B 99 0 =
    source_99_data.getD 0 zero := by decide +kernel

private theorem source_99_1 : sourceChunk .gamma47B 99 1 =
    source_99_data.getD 1 zero := by decide +kernel

private theorem source_99_2 : sourceChunk .gamma47B 99 2 =
    source_99_data.getD 2 zero := by decide +kernel

private theorem source_99_3 : sourceChunk .gamma47B 99 3 =
    source_99_data.getD 3 zero := by decide +kernel

private theorem source_99_4 : sourceChunk .gamma47B 99 4 =
    source_99_data.getD 4 zero := by decide +kernel

private theorem source_99_5 : sourceChunk .gamma47B 99 5 =
    source_99_data.getD 5 zero := by decide +kernel

private theorem source_99_chunks (b : Fin 6) : sourceChunk .gamma47B 99 b =
    source_99_data.getD b.val zero := by
  fin_cases b
  · exact source_99_0
  · exact source_99_1
  · exact source_99_2
  · exact source_99_3
  · exact source_99_4
  · exact source_99_5

private theorem source_99 : pack 2 (original .gamma47B 99) = (⟨7493793706173503089231414336493560989977241571948950346132892818294210249176383470017077212663997809834304072749565394308746538662658811823228702363603633552940508201905274322738082716678876731303892158681420719987508497130687303798393720210420878431389906807782885480771067816062794424807442156302341521262950922103254302071348042438765352333893466328270035301704648359936, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 99 =
    (fun b => source_99_data.getD b.val zero) from funext source_99_chunks]
  decide +kernel

theorem orbit_gamma47B_step_99 : checkStep 2 (original .gamma47B) witness_gamma47B 99 = true := by
  unfold checkStep
  rw [source_99]
  decide +kernel

private def source_100_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨458344518107793450503357568680845240357179928802629762231039129502092071025665370065363439977342291382332035464318757047855065606970553586259547809800121797150855774707151744788593312141950225380814603208205874004845843647569250331813913324423678207101463696610622969593649402937784827645651180062841566876795963449085402004641433262709597927892894507160144791254744268488316441018463420416, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_100_0 : sourceChunk .gamma47B 100 0 =
    source_100_data.getD 0 zero := by decide +kernel

private theorem source_100_1 : sourceChunk .gamma47B 100 1 =
    source_100_data.getD 1 zero := by decide +kernel

private theorem source_100_2 : sourceChunk .gamma47B 100 2 =
    source_100_data.getD 2 zero := by decide +kernel

private theorem source_100_3 : sourceChunk .gamma47B 100 3 =
    source_100_data.getD 3 zero := by decide +kernel

private theorem source_100_4 : sourceChunk .gamma47B 100 4 =
    source_100_data.getD 4 zero := by decide +kernel

private theorem source_100_5 : sourceChunk .gamma47B 100 5 =
    source_100_data.getD 5 zero := by decide +kernel

private theorem source_100_chunks (b : Fin 6) : sourceChunk .gamma47B 100 b =
    source_100_data.getD b.val zero := by
  fin_cases b
  · exact source_100_0
  · exact source_100_1
  · exact source_100_2
  · exact source_100_3
  · exact source_100_4
  · exact source_100_5

private theorem source_100 : pack 2 (original .gamma47B 100) = (⟨458344518107793450503357568680845240357179928802629762231039129502092071025665370065363439977342291382332035464318757047855065606970553586259547809800121797150855774707151744788593312141950225380814603208205874004845843647569250331813913324423678207101463696610622969593649402937784827645651180062841566876795963449085402004641433262709597927892894507160144791254744268488316441018463420416, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 100 =
    (fun b => source_100_data.getD b.val zero) from funext source_100_chunks]
  decide +kernel

theorem orbit_gamma47B_step_100 : checkStep 2 (original .gamma47B) witness_gamma47B 100 = true := by
  unfold checkStep
  rw [source_100]
  decide +kernel

private def source_101_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨458346073397687119988888192395769996347209896595961983162853752294898186167584778586009587630239603779957175991209848154969951028692079332341695699078437724860673324351273485312868470913397283094173214613516005398969103253342910796892275700279698734967075068068769770951530787881594464464033886469291584253522337985747995062188451138522505487282648944771971651190561247604190080780673744896, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_101_0 : sourceChunk .gamma47B 101 0 =
    source_101_data.getD 0 zero := by decide +kernel

private theorem source_101_1 : sourceChunk .gamma47B 101 1 =
    source_101_data.getD 1 zero := by decide +kernel

private theorem source_101_2 : sourceChunk .gamma47B 101 2 =
    source_101_data.getD 2 zero := by decide +kernel

private theorem source_101_3 : sourceChunk .gamma47B 101 3 =
    source_101_data.getD 3 zero := by decide +kernel

private theorem source_101_4 : sourceChunk .gamma47B 101 4 =
    source_101_data.getD 4 zero := by decide +kernel

private theorem source_101_5 : sourceChunk .gamma47B 101 5 =
    source_101_data.getD 5 zero := by decide +kernel

private theorem source_101_chunks (b : Fin 6) : sourceChunk .gamma47B 101 b =
    source_101_data.getD b.val zero := by
  fin_cases b
  · exact source_101_0
  · exact source_101_1
  · exact source_101_2
  · exact source_101_3
  · exact source_101_4
  · exact source_101_5

private theorem source_101 : pack 2 (original .gamma47B 101) = (⟨458346073397687119988888192395769996347209896595961983162853752294898186167584778586009587630239603779957175991209848154969951028692079332341695699078437724860673324351273485312868470913397283094173214613516005398969103253342910796892275700279698734967075068068769770951530787881594464464033886469291584253522337985747995062188451138522505487282648944771971651190561247604190080780673744896, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 101 =
    (fun b => source_101_data.getD b.val zero) from funext source_101_chunks]
  decide +kernel

theorem orbit_gamma47B_step_101 : checkStep 2 (original .gamma47B) witness_gamma47B 101 = true := by
  unfold checkStep
  rw [source_101]
  decide +kernel

private def source_102_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨249007801018779389454580220748945578600938222631783749654952513776643116785806230786161006001499918736814584733119734721996266830448431584427116630173368406697448319494787364473337333373422045913144188682437469819658793247464705384000880532483655491365808282420473540532826779636558233129136802386060605141644374745849872858737582280095756161310935975976623820405066422489548288369857137177877342224121856, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_102_0 : sourceChunk .gamma47B 102 0 =
    source_102_data.getD 0 zero := by decide +kernel

private theorem source_102_1 : sourceChunk .gamma47B 102 1 =
    source_102_data.getD 1 zero := by decide +kernel

private theorem source_102_2 : sourceChunk .gamma47B 102 2 =
    source_102_data.getD 2 zero := by decide +kernel

private theorem source_102_3 : sourceChunk .gamma47B 102 3 =
    source_102_data.getD 3 zero := by decide +kernel

private theorem source_102_4 : sourceChunk .gamma47B 102 4 =
    source_102_data.getD 4 zero := by decide +kernel

private theorem source_102_5 : sourceChunk .gamma47B 102 5 =
    source_102_data.getD 5 zero := by decide +kernel

private theorem source_102_chunks (b : Fin 6) : sourceChunk .gamma47B 102 b =
    source_102_data.getD b.val zero := by
  fin_cases b
  · exact source_102_0
  · exact source_102_1
  · exact source_102_2
  · exact source_102_3
  · exact source_102_4
  · exact source_102_5

private theorem source_102 : pack 2 (original .gamma47B 102) = (⟨249007801018779389454580220748945578600938222631783749654952513776643116785806230786161006001499918736814584733119734721996266830448431584427116630173368406697448319494787364473337333373422045913144188682437469819658793247464705384000880532483655491365808282420473540532826779636558233129136802386060605141644374745849872858737582280095756161310935975976623820405066422489548288369857137177877342224121856, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 102 =
    (fun b => source_102_data.getD b.val zero) from funext source_102_chunks]
  decide +kernel

theorem orbit_gamma47B_step_102 : checkStep 2 (original .gamma47B) witness_gamma47B 102 = true := by
  unfold checkStep
  rw [source_102]
  decide +kernel

private def source_103_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨249008536416327481496300325500949634661693469336689554017352160964567916810738238442375771801774951587773663356200256199685370276052746276328441606335992815762315793290694110374485759745841575969137224018983323454814112818625671036094721290483415241456881951072020463140211768507161224335301682154805231420935654549830662578150185402652605006522286136757088400207555603568747031145676771187323306235658240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_103_0 : sourceChunk .gamma47B 103 0 =
    source_103_data.getD 0 zero := by decide +kernel

private theorem source_103_1 : sourceChunk .gamma47B 103 1 =
    source_103_data.getD 1 zero := by decide +kernel

private theorem source_103_2 : sourceChunk .gamma47B 103 2 =
    source_103_data.getD 2 zero := by decide +kernel

private theorem source_103_3 : sourceChunk .gamma47B 103 3 =
    source_103_data.getD 3 zero := by decide +kernel

private theorem source_103_4 : sourceChunk .gamma47B 103 4 =
    source_103_data.getD 4 zero := by decide +kernel

private theorem source_103_5 : sourceChunk .gamma47B 103 5 =
    source_103_data.getD 5 zero := by decide +kernel

private theorem source_103_chunks (b : Fin 6) : sourceChunk .gamma47B 103 b =
    source_103_data.getD b.val zero := by
  fin_cases b
  · exact source_103_0
  · exact source_103_1
  · exact source_103_2
  · exact source_103_3
  · exact source_103_4
  · exact source_103_5

private theorem source_103 : pack 2 (original .gamma47B 103) = (⟨249008536416327481496300325500949634661693469336689554017352160964567916810738238442375771801774951587773663356200256199685370276052746276328441606335992815762315793290694110374485759745841575969137224018983323454814112818625671036094721290483415241456881951072020463140211768507161224335301682154805231420935654549830662578150185402652605006522286136757088400207555603568747031145676771187323306235658240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 103 =
    (fun b => source_103_data.getD b.val zero) from funext source_103_chunks]
  decide +kernel

theorem orbit_gamma47B_step_103 : checkStep 2 (original .gamma47B) witness_gamma47B 103 = true := by
  unfold checkStep
  rw [source_103]
  decide +kernel

private def source_104_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2538122945274775974448593946750487301593166785954013495947699131290743569677512578913516980863993484620736744867769061431642400628364902618926778229287833866732371304009462938545719928625842463708555520396004899449358467603520059372427540231769286662746080039373885904816053777653909784738992006273442976231692832149527067960705308519768210482655774721088443825011814910543333682925688274346610933084454204907722899456, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_104_0 : sourceChunk .gamma47B 104 0 =
    source_104_data.getD 0 zero := by decide +kernel

private theorem source_104_1 : sourceChunk .gamma47B 104 1 =
    source_104_data.getD 1 zero := by decide +kernel

private theorem source_104_2 : sourceChunk .gamma47B 104 2 =
    source_104_data.getD 2 zero := by decide +kernel

private theorem source_104_3 : sourceChunk .gamma47B 104 3 =
    source_104_data.getD 3 zero := by decide +kernel

private theorem source_104_4 : sourceChunk .gamma47B 104 4 =
    source_104_data.getD 4 zero := by decide +kernel

private theorem source_104_5 : sourceChunk .gamma47B 104 5 =
    source_104_data.getD 5 zero := by decide +kernel

private theorem source_104_chunks (b : Fin 6) : sourceChunk .gamma47B 104 b =
    source_104_data.getD b.val zero := by
  fin_cases b
  · exact source_104_0
  · exact source_104_1
  · exact source_104_2
  · exact source_104_3
  · exact source_104_4
  · exact source_104_5

private theorem source_104 : pack 2 (original .gamma47B 104) = (⟨2538122945274775974448593946750487301593166785954013495947699131290743569677512578913516980863993484620736744867769061431642400628364902618926778229287833866732371304009462938545719928625842463708555520396004899449358467603520059372427540231769286662746080039373885904816053777653909784738992006273442976231692832149527067960705308519768210482655774721088443825011814910543333682925688274346610933084454204907722899456, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 104 =
    (fun b => source_104_data.getD b.val zero) from funext source_104_chunks]
  decide +kernel

theorem orbit_gamma47B_step_104 : checkStep 2 (original .gamma47B) witness_gamma47B 104 = true := by
  unfold checkStep
  rw [source_104]
  decide +kernel

private def source_105_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2538451562442988553345127242223288042130525593741759243446602168567274104846292141319000164398340083001163951643750039355255781180533897208442172654721033874562975985560758155631866208727500380255836827084152047797153265106455463328899293822608245467015950143059922800460591170998657206296144240515257223574956744050806068803084133502492398635926551802702530155206912554347830379136318888083217081310731688365824933888, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_105_0 : sourceChunk .gamma47B 105 0 =
    source_105_data.getD 0 zero := by decide +kernel

private theorem source_105_1 : sourceChunk .gamma47B 105 1 =
    source_105_data.getD 1 zero := by decide +kernel

private theorem source_105_2 : sourceChunk .gamma47B 105 2 =
    source_105_data.getD 2 zero := by decide +kernel

private theorem source_105_3 : sourceChunk .gamma47B 105 3 =
    source_105_data.getD 3 zero := by decide +kernel

private theorem source_105_4 : sourceChunk .gamma47B 105 4 =
    source_105_data.getD 4 zero := by decide +kernel

private theorem source_105_5 : sourceChunk .gamma47B 105 5 =
    source_105_data.getD 5 zero := by decide +kernel

private theorem source_105_chunks (b : Fin 6) : sourceChunk .gamma47B 105 b =
    source_105_data.getD b.val zero := by
  fin_cases b
  · exact source_105_0
  · exact source_105_1
  · exact source_105_2
  · exact source_105_3
  · exact source_105_4
  · exact source_105_5

private theorem source_105 : pack 2 (original .gamma47B 105) = (⟨2538451562442988553345127242223288042130525593741759243446602168567274104846292141319000164398340083001163951643750039355255781180533897208442172654721033874562975985560758155631866208727500380255836827084152047797153265106455463328899293822608245467015950143059922800460591170998657206296144240515257223574956744050806068803084133502492398635926551802702530155206912554347830379136318888083217081310731688365824933888, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 105 =
    (fun b => source_105_data.getD b.val zero) from funext source_105_chunks]
  decide +kernel

theorem orbit_gamma47B_step_105 : checkStep 2 (original .gamma47B) witness_gamma47B 105 = true := by
  unfold checkStep
  rw [source_105]
  decide +kernel

private def source_106_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1901865455353144547928307036485831801728707358220860532724145553318895547952914718058219217243334169394154520572616739685747578097230257185291881828147701622322911471274520619469981906298097896336953777426599323944454036727692663565428937037404536388912358513325051549364297722643654272371201486430773863861756949553652963543420894788276837324812187882244429679051816374251171630706646032038327827802356640070448730748172497074520064, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_106_0 : sourceChunk .gamma47B 106 0 =
    source_106_data.getD 0 zero := by decide +kernel

private theorem source_106_1 : sourceChunk .gamma47B 106 1 =
    source_106_data.getD 1 zero := by decide +kernel

private theorem source_106_2 : sourceChunk .gamma47B 106 2 =
    source_106_data.getD 2 zero := by decide +kernel

private theorem source_106_3 : sourceChunk .gamma47B 106 3 =
    source_106_data.getD 3 zero := by decide +kernel

private theorem source_106_4 : sourceChunk .gamma47B 106 4 =
    source_106_data.getD 4 zero := by decide +kernel

private theorem source_106_5 : sourceChunk .gamma47B 106 5 =
    source_106_data.getD 5 zero := by decide +kernel

private theorem source_106_chunks (b : Fin 6) : sourceChunk .gamma47B 106 b =
    source_106_data.getD b.val zero := by
  fin_cases b
  · exact source_106_0
  · exact source_106_1
  · exact source_106_2
  · exact source_106_3
  · exact source_106_4
  · exact source_106_5

private theorem source_106 : pack 2 (original .gamma47B 106) = (⟨1901865455353144547928307036485831801728707358220860532724145553318895547952914718058219217243334169394154520572616739685747578097230257185291881828147701622322911471274520619469981906298097896336953777426599323944454036727692663565428937037404536388912358513325051549364297722643654272371201486430773863861756949553652963543420894788276837324812187882244429679051816374251171630706646032038327827802356640070448730748172497074520064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 106 =
    (fun b => source_106_data.getD b.val zero) from funext source_106_chunks]
  decide +kernel

theorem orbit_gamma47B_step_106 : checkStep 2 (original .gamma47B) witness_gamma47B 106 = true := by
  unfold checkStep
  rw [source_106]
  decide +kernel

private def source_107_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1902046911506162087145007264705919777158819674223474387247101218004775518888210809089625859060121298418796900263654847397052695901953825534803879668185388086397701111333194497520149368366208974346274256232782384600105229856121969214332676012188206737813232253885031491992928073596520222813097835025825165352091483021572671116352363671187061246347076451119145011332197695799656168903383379522014328824339351820567174757817600085852160, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_107_0 : sourceChunk .gamma47B 107 0 =
    source_107_data.getD 0 zero := by decide +kernel

private theorem source_107_1 : sourceChunk .gamma47B 107 1 =
    source_107_data.getD 1 zero := by decide +kernel

private theorem source_107_2 : sourceChunk .gamma47B 107 2 =
    source_107_data.getD 2 zero := by decide +kernel

private theorem source_107_3 : sourceChunk .gamma47B 107 3 =
    source_107_data.getD 3 zero := by decide +kernel

private theorem source_107_4 : sourceChunk .gamma47B 107 4 =
    source_107_data.getD 4 zero := by decide +kernel

private theorem source_107_5 : sourceChunk .gamma47B 107 5 =
    source_107_data.getD 5 zero := by decide +kernel

private theorem source_107_chunks (b : Fin 6) : sourceChunk .gamma47B 107 b =
    source_107_data.getD b.val zero := by
  fin_cases b
  · exact source_107_0
  · exact source_107_1
  · exact source_107_2
  · exact source_107_3
  · exact source_107_4
  · exact source_107_5

private theorem source_107 : pack 2 (original .gamma47B 107) = (⟨1902046911506162087145007264705919777158819674223474387247101218004775518888210809089625859060121298418796900263654847397052695901953825534803879668185388086397701111333194497520149368366208974346274256232782384600105229856121969214332676012188206737813232253885031491992928073596520222813097835025825165352091483021572671116352363671187061246347076451119145011332197695799656168903383379522014328824339351820567174757817600085852160, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 107 =
    (fun b => source_107_data.getD b.val zero) from funext source_107_chunks]
  decide +kernel

theorem orbit_gamma47B_step_107 : checkStep 2 (original .gamma47B) witness_gamma47B 107 = true := by
  unfold checkStep
  rw [source_107]
  decide +kernel

private def source_108_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨130664228890697027034351317974294523950670249922547557304521745901335748292252469434424039632104237149898687464893979572842608736192473981972666357376976768942773766213591060132665211115361744437625892889391270048539699990856730004922083486616118794987170878357098781496865711943395972435821508900533299079497528202311422924091312916481957742526059283785067347238017942910525196514272579968215480123008793695598130386882558304739608018345263104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_108_0 : sourceChunk .gamma47B 108 0 =
    source_108_data.getD 0 zero := by decide +kernel

private theorem source_108_1 : sourceChunk .gamma47B 108 1 =
    source_108_data.getD 1 zero := by decide +kernel

private theorem source_108_2 : sourceChunk .gamma47B 108 2 =
    source_108_data.getD 2 zero := by decide +kernel

private theorem source_108_3 : sourceChunk .gamma47B 108 3 =
    source_108_data.getD 3 zero := by decide +kernel

private theorem source_108_4 : sourceChunk .gamma47B 108 4 =
    source_108_data.getD 4 zero := by decide +kernel

private theorem source_108_5 : sourceChunk .gamma47B 108 5 =
    source_108_data.getD 5 zero := by decide +kernel

private theorem source_108_chunks (b : Fin 6) : sourceChunk .gamma47B 108 b =
    source_108_data.getD b.val zero := by
  fin_cases b
  · exact source_108_0
  · exact source_108_1
  · exact source_108_2
  · exact source_108_3
  · exact source_108_4
  · exact source_108_5

private theorem source_108 : pack 2 (original .gamma47B 108) = (⟨130664228890697027034351317974294523950670249922547557304521745901335748292252469434424039632104237149898687464893979572842608736192473981972666357376976768942773766213591060132665211115361744437625892889391270048539699990856730004922083486616118794987170878357098781496865711943395972435821508900533299079497528202311422924091312916481957742526059283785067347238017942910525196514272579968215480123008793695598130386882558304739608018345263104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 108 =
    (fun b => source_108_data.getD b.val zero) from funext source_108_chunks]
  decide +kernel

theorem orbit_gamma47B_step_108 : checkStep 2 (original .gamma47B) witness_gamma47B 108 = true := by
  unfold checkStep
  rw [source_108]
  decide +kernel

private def source_109_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨138827760873234214616107725377237126335050490397595464278835032261225683434905402484835474252451944872642031667486043589521516351927828894056499598883623623620418673000924080248721597832301774157616348314706339858010285974753883168454250767450582203801370285090740974354949033181032340724211673842151121103435965870384378239042532298788038018262432808879788313096310632417744899975838507122413831011029071142968339466898641635698959668652015616, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_109_0 : sourceChunk .gamma47B 109 0 =
    source_109_data.getD 0 zero := by decide +kernel

private theorem source_109_1 : sourceChunk .gamma47B 109 1 =
    source_109_data.getD 1 zero := by decide +kernel

private theorem source_109_2 : sourceChunk .gamma47B 109 2 =
    source_109_data.getD 2 zero := by decide +kernel

private theorem source_109_3 : sourceChunk .gamma47B 109 3 =
    source_109_data.getD 3 zero := by decide +kernel

private theorem source_109_4 : sourceChunk .gamma47B 109 4 =
    source_109_data.getD 4 zero := by decide +kernel

private theorem source_109_5 : sourceChunk .gamma47B 109 5 =
    source_109_data.getD 5 zero := by decide +kernel

private theorem source_109_chunks (b : Fin 6) : sourceChunk .gamma47B 109 b =
    source_109_data.getD b.val zero := by
  fin_cases b
  · exact source_109_0
  · exact source_109_1
  · exact source_109_2
  · exact source_109_3
  · exact source_109_4
  · exact source_109_5

private theorem source_109 : pack 2 (original .gamma47B 109) = (⟨138827760873234214616107725377237126335050490397595464278835032261225683434905402484835474252451944872642031667486043589521516351927828894056499598883623623620418673000924080248721597832301774157616348314706339858010285974753883168454250767450582203801370285090740974354949033181032340724211673842151121103435965870384378239042532298788038018262432808879788313096310632417744899975838507122413831011029071142968339466898641635698959668652015616, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 109 =
    (fun b => source_109_data.getD b.val zero) from funext source_109_chunks]
  decide +kernel

theorem orbit_gamma47B_step_109 : checkStep 2 (original .gamma47B) witness_gamma47B 109 = true := by
  unfold checkStep
  rw [source_109]
  decide +kernel

private def source_110_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨271597426307772560292603566244196282465967092694446508255178731921947021593827365804050692011673698748010979358479221616053082326361475271856211631191981224802862731895796625473078105860178880438306628134940472878493320573679029088349021546916724269230185906197241332166832728523314202025094045817490469298636642013055042467534331779826345644441707857154238421122923478474677953901960283924307648961813855509589188271609065177629397328189618245077041152, 0⟩ : Row), (⟨1205192991909413404772672135359830095916998041411320209459002553636618339005612168620685533980920756552452890354284958326621452972078430013289325683596691811424802946749824172828884245472480851179665399216752036674002188513453305179106753457703838752823080760973294844135135076587269920526521041245428088167825633983460729162322145519819641596232460212925509256943409808917941794695847581875944452382621681659053166276591430116416311033589233455601763748040146944, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_110_0 : sourceChunk .gamma47B 110 0 =
    source_110_data.getD 0 zero := by decide +kernel

private theorem source_110_1 : sourceChunk .gamma47B 110 1 =
    source_110_data.getD 1 zero := by decide +kernel

private theorem source_110_2 : sourceChunk .gamma47B 110 2 =
    source_110_data.getD 2 zero := by decide +kernel

private theorem source_110_3 : sourceChunk .gamma47B 110 3 =
    source_110_data.getD 3 zero := by decide +kernel

private theorem source_110_4 : sourceChunk .gamma47B 110 4 =
    source_110_data.getD 4 zero := by decide +kernel

private theorem source_110_5 : sourceChunk .gamma47B 110 5 =
    source_110_data.getD 5 zero := by decide +kernel

private theorem source_110_chunks (b : Fin 6) : sourceChunk .gamma47B 110 b =
    source_110_data.getD b.val zero := by
  fin_cases b
  · exact source_110_0
  · exact source_110_1
  · exact source_110_2
  · exact source_110_3
  · exact source_110_4
  · exact source_110_5

private theorem source_110 : pack 2 (original .gamma47B 110) = (⟨1205192992181010831080444695652433662161194323877287302153449061891797070927559190214512899784971448564126589102295937685100674588131512339650800955452903442616784171552686904724680870945558957039844279655058664808942661391946625752785782546052860299739805030203480750332376408754102649049835243270522133985316103282097371175377187987353973376058805857367217114097648230040865273170525535777904736306929330620867021786180618388025376211218630783791381993117188096, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 110 =
    (fun b => source_110_data.getD b.val zero) from funext source_110_chunks]
  decide +kernel

theorem orbit_gamma47B_step_110 : checkStep 2 (original .gamma47B) witness_gamma47B 110 = true := by
  unfold checkStep
  rw [source_110]
  decide +kernel

private def source_111_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1205208497154844591685577066601874169514206090611876332026515839880196370198255804045152171444725803850304573792566387944912144573823913275265614451462840060254878568375547903350937373566434744611629397008625174813045278297452607614346715598888160470951843184185086081584739681147996493241250645896870879027160843907314714821020812976535998271245712112744732637717565847744017218267541505684508387218805102664437952835189315036672780682974244717318759572211499008, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_111_0 : sourceChunk .gamma47B 111 0 =
    source_111_data.getD 0 zero := by decide +kernel

private theorem source_111_1 : sourceChunk .gamma47B 111 1 =
    source_111_data.getD 1 zero := by decide +kernel

private theorem source_111_2 : sourceChunk .gamma47B 111 2 =
    source_111_data.getD 2 zero := by decide +kernel

private theorem source_111_3 : sourceChunk .gamma47B 111 3 =
    source_111_data.getD 3 zero := by decide +kernel

private theorem source_111_4 : sourceChunk .gamma47B 111 4 =
    source_111_data.getD 4 zero := by decide +kernel

private theorem source_111_5 : sourceChunk .gamma47B 111 5 =
    source_111_data.getD 5 zero := by decide +kernel

private theorem source_111_chunks (b : Fin 6) : sourceChunk .gamma47B 111 b =
    source_111_data.getD b.val zero := by
  fin_cases b
  · exact source_111_0
  · exact source_111_1
  · exact source_111_2
  · exact source_111_3
  · exact source_111_4
  · exact source_111_5

private theorem source_111 : pack 2 (original .gamma47B 111) = (⟨1205208497154844591685577066601874169514206090611876332026515839880196370198255804045152171444725803850304573792566387944912144573823913275265614451462840060254878568375547903350937373566434744611629397008625174813045278297452607614346715598888160470951843184185086081584739681147996493241250645896870879027160843907314714821020812976535998271245712112744732637717565847744017218267541505684508387218805102664437952835189315036672780682974244717318759572211499008, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 111 =
    (fun b => source_111_data.getD b.val zero) from funext source_111_chunks]
  decide +kernel

theorem orbit_gamma47B_step_111 : checkStep 2 (original .gamma47B) witness_gamma47B 111 = true := by
  unfold checkStep
  rw [source_111]
  decide +kernel

private def source_112_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨127239050646715754448283757341293661516191523050365297151092182116473816617009620127030341435251859096050216251468858773084458929737452757494298990370681448398806097382021693472627747504300106778509271736983530439320638279744956198737904456451758348257172150514500520706206899807466586392201386036157030964098113252611764943678604348870275042203977588583921488945850448611114532070185842612274351966245706846052080434532920858962797088696445479052837994262181362305093603426304, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_112_0 : sourceChunk .gamma47B 112 0 =
    source_112_data.getD 0 zero := by decide +kernel

private theorem source_112_1 : sourceChunk .gamma47B 112 1 =
    source_112_data.getD 1 zero := by decide +kernel

private theorem source_112_2 : sourceChunk .gamma47B 112 2 =
    source_112_data.getD 2 zero := by decide +kernel

private theorem source_112_3 : sourceChunk .gamma47B 112 3 =
    source_112_data.getD 3 zero := by decide +kernel

private theorem source_112_4 : sourceChunk .gamma47B 112 4 =
    source_112_data.getD 4 zero := by decide +kernel

private theorem source_112_5 : sourceChunk .gamma47B 112 5 =
    source_112_data.getD 5 zero := by decide +kernel

private theorem source_112_chunks (b : Fin 6) : sourceChunk .gamma47B 112 b =
    source_112_data.getD b.val zero := by
  fin_cases b
  · exact source_112_0
  · exact source_112_1
  · exact source_112_2
  · exact source_112_3
  · exact source_112_4
  · exact source_112_5

private theorem source_112 : pack 2 (original .gamma47B 112) = (⟨127239050646715754448283757341293661516191523050365297151092182116473816617009620127030341435251859096050216251468858773084458929737452757494298990370681448398806097382021693472627747504300106778509271736983530439320638279744956198737904456451758348257172150514500520706206899807466586392201386036157030964098113252611764943678604348870275042203977588583921488945850448611114532070185842612274351966245706846052080434532920858962797088696445479052837994262181362305093603426304, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 112 =
    (fun b => source_112_data.getD b.val zero) from funext source_112_chunks]
  decide +kernel

theorem orbit_gamma47B_step_112 : checkStep 2 (original .gamma47B) witness_gamma47B 112 = true := by
  unfold checkStep
  rw [source_112]
  decide +kernel

private def source_113_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨127241034879426969541387569332724137059639462417212311498597628025098851116420171797435513776476770988643296995323789986656522776258435838563154437052342260767372650478093364772576129985715839495362383958718228580816828303677986878543109169996382656787939369625888907100059716448179795024760200333477232642633630968087839466797517705181318191099458631110461802265771119498804561284436176553632524129521789812454116340670328323700631760034776201119102869084129577084613031886848, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_113_0 : sourceChunk .gamma47B 113 0 =
    source_113_data.getD 0 zero := by decide +kernel

private theorem source_113_1 : sourceChunk .gamma47B 113 1 =
    source_113_data.getD 1 zero := by decide +kernel

private theorem source_113_2 : sourceChunk .gamma47B 113 2 =
    source_113_data.getD 2 zero := by decide +kernel

private theorem source_113_3 : sourceChunk .gamma47B 113 3 =
    source_113_data.getD 3 zero := by decide +kernel

private theorem source_113_4 : sourceChunk .gamma47B 113 4 =
    source_113_data.getD 4 zero := by decide +kernel

private theorem source_113_5 : sourceChunk .gamma47B 113 5 =
    source_113_data.getD 5 zero := by decide +kernel

private theorem source_113_chunks (b : Fin 6) : sourceChunk .gamma47B 113 b =
    source_113_data.getD b.val zero := by
  fin_cases b
  · exact source_113_0
  · exact source_113_1
  · exact source_113_2
  · exact source_113_3
  · exact source_113_4
  · exact source_113_5

private theorem source_113 : pack 2 (original .gamma47B 113) = (⟨127241034879426969541387569332724137059639462417212311498597628025098851116420171797435513776476770988643296995323789986656522776258435838563154437052342260767372650478093364772576129985715839495362383958718228580816828303677986878543109169996382656787939369625888907100059716448179795024760200333477232642633630968087839466797517705181318191099458631110461802265771119498804561284436176553632524129521789812454116340670328323700631760034776201119102869084129577084613031886848, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 113 =
    (fun b => source_113_data.getD b.val zero) from funext source_113_chunks]
  decide +kernel

theorem orbit_gamma47B_step_113 : checkStep 2 (original .gamma47B) witness_gamma47B 113 = true := by
  unfold checkStep
  rw [source_113]
  decide +kernel

private def source_114_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨119361632111571241439670460563255780004726019473554497112727552923448255782777394172462225022800915606948201689608130387032427236300389972151228987739747061293463278254916255365314366458377946954908279418660117405360934639773452391434825422801486394062803007770161975037775329467965652529926630439518234573103777063953105190989020054572907199970629211335549292418220693983505061984590152326278747980005223485111950922192021632032591974958366672566812881162313855985242571532967543981524123648, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_114_0 : sourceChunk .gamma47B 114 0 =
    source_114_data.getD 0 zero := by decide +kernel

private theorem source_114_1 : sourceChunk .gamma47B 114 1 =
    source_114_data.getD 1 zero := by decide +kernel

private theorem source_114_2 : sourceChunk .gamma47B 114 2 =
    source_114_data.getD 2 zero := by decide +kernel

private theorem source_114_3 : sourceChunk .gamma47B 114 3 =
    source_114_data.getD 3 zero := by decide +kernel

private theorem source_114_4 : sourceChunk .gamma47B 114 4 =
    source_114_data.getD 4 zero := by decide +kernel

private theorem source_114_5 : sourceChunk .gamma47B 114 5 =
    source_114_data.getD 5 zero := by decide +kernel

private theorem source_114_chunks (b : Fin 6) : sourceChunk .gamma47B 114 b =
    source_114_data.getD b.val zero := by
  fin_cases b
  · exact source_114_0
  · exact source_114_1
  · exact source_114_2
  · exact source_114_3
  · exact source_114_4
  · exact source_114_5

private theorem source_114 : pack 2 (original .gamma47B 114) = (⟨119361632111571241439670460563255780004726019473554497112727552923448255782777394172462225022800915606948201689608130387032427236300389972151228987739747061293463278254916255365314366458377946954908279418660117405360934639773452391434825422801486394062803007770161975037775329467965652529926630439518234573103777063953105190989020054572907199970629211335549292418220693983505061984590152326278747980005223485111950922192021632032591974958366672566812881162313855985242571532967543981524123648, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 114 =
    (fun b => source_114_data.getD b.val zero) from funext source_114_chunks]
  decide +kernel

theorem orbit_gamma47B_step_114 : checkStep 2 (original .gamma47B) witness_gamma47B 114 = true := by
  unfold checkStep
  rw [source_114]
  decide +kernel

private def source_115_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨119362214721190778570870955079554983437856041381674593776186957543216443937513549388507352855684756754603442884707857848189731958574942336486754200033273034824497764170024679780909235883124030191726129045984851206481727324786085403727489983947917211070105264986127755021576588568640499257696835488184929029064336248002726480465234468859802550920601183032968739098238973177652437095639049908100709482463815146564420171458291202065156792977918362133719597463265242223602910540311668220359606272, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_115_0 : sourceChunk .gamma47B 115 0 =
    source_115_data.getD 0 zero := by decide +kernel

private theorem source_115_1 : sourceChunk .gamma47B 115 1 =
    source_115_data.getD 1 zero := by decide +kernel

private theorem source_115_2 : sourceChunk .gamma47B 115 2 =
    source_115_data.getD 2 zero := by decide +kernel

private theorem source_115_3 : sourceChunk .gamma47B 115 3 =
    source_115_data.getD 3 zero := by decide +kernel

private theorem source_115_4 : sourceChunk .gamma47B 115 4 =
    source_115_data.getD 4 zero := by decide +kernel

private theorem source_115_5 : sourceChunk .gamma47B 115 5 =
    source_115_data.getD 5 zero := by decide +kernel

private theorem source_115_chunks (b : Fin 6) : sourceChunk .gamma47B 115 b =
    source_115_data.getD b.val zero := by
  fin_cases b
  · exact source_115_0
  · exact source_115_1
  · exact source_115_2
  · exact source_115_3
  · exact source_115_4
  · exact source_115_5

private theorem source_115 : pack 2 (original .gamma47B 115) = (⟨119362214721190778570870955079554983437856041381674593776186957543216443937513549388507352855684756754603442884707857848189731958574942336486754200033273034824497764170024679780909235883124030191726129045984851206481727324786085403727489983947917211070105264986127755021576588568640499257696835488184929029064336248002726480465234468859802550920601183032968739098238973177652437095639049908100709482463815146564420171458291202065156792977918362133719597463265242223602910540311668220359606272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 115 =
    (fun b => source_115_data.getD b.val zero) from funext source_115_chunks]
  decide +kernel

theorem orbit_gamma47B_step_115 : checkStep 2 (original .gamma47B) witness_gamma47B 115 = true := by
  unfold checkStep
  rw [source_115]
  decide +kernel

private def source_116_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2460567982308142960596369676240395736887928918395777282705723373852456500448550467981676706279238233223536356541331114707389709912179694821054135935848092285385649144602342698290307943284640087552074850006753485198062611498521101462250341413027309211664463006885992049469564360178064952148553168776088628648725203975396500004683850596481646527235337273431982164561344843580113237666059641522384934003626524480255352092281142461704413855484481646359159897985144558050017035151992249514969217605394497536, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_116_0 : sourceChunk .gamma47B 116 0 =
    source_116_data.getD 0 zero := by decide +kernel

private theorem source_116_1 : sourceChunk .gamma47B 116 1 =
    source_116_data.getD 1 zero := by decide +kernel

private theorem source_116_2 : sourceChunk .gamma47B 116 2 =
    source_116_data.getD 2 zero := by decide +kernel

private theorem source_116_3 : sourceChunk .gamma47B 116 3 =
    source_116_data.getD 3 zero := by decide +kernel

private theorem source_116_4 : sourceChunk .gamma47B 116 4 =
    source_116_data.getD 4 zero := by decide +kernel

private theorem source_116_5 : sourceChunk .gamma47B 116 5 =
    source_116_data.getD 5 zero := by decide +kernel

private theorem source_116_chunks (b : Fin 6) : sourceChunk .gamma47B 116 b =
    source_116_data.getD b.val zero := by
  fin_cases b
  · exact source_116_0
  · exact source_116_1
  · exact source_116_2
  · exact source_116_3
  · exact source_116_4
  · exact source_116_5

private theorem source_116 : pack 2 (original .gamma47B 116) = (⟨2460567982308142960596369676240395736887928918395777282705723373852456500448550467981676706279238233223536356541331114707389709912179694821054135935848092285385649144602342698290307943284640087552074850006753485198062611498521101462250341413027309211664463006885992049469564360178064952148553168776088628648725203975396500004683850596481646527235337273431982164561344843580113237666059641522384934003626524480255352092281142461704413855484481646359159897985144558050017035151992249514969217605394497536, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 116 =
    (fun b => source_116_data.getD b.val zero) from funext source_116_chunks]
  decide +kernel

theorem orbit_gamma47B_step_116 : checkStep 2 (original .gamma47B) witness_gamma47B 116 = true := by
  unfold checkStep
  rw [source_116]
  decide +kernel

private def source_117_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2467393674427666147417936342451368695550786460103964420067534787744389013077435664345311876935131334835271010634818651508250401056537010635852788075949000428002259283403500006130011393200378451132784368329937844461715541672337273881391869720955202088951590199631422445796126715317511416988273578549795526360605998766828447531457469309933610803891137982693138545058114943788671170357828228357952084195516197475592209437736411581775987345066290221974377765704778940787732019580200853210921544142001537024, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_117_0 : sourceChunk .gamma47B 117 0 =
    source_117_data.getD 0 zero := by decide +kernel

private theorem source_117_1 : sourceChunk .gamma47B 117 1 =
    source_117_data.getD 1 zero := by decide +kernel

private theorem source_117_2 : sourceChunk .gamma47B 117 2 =
    source_117_data.getD 2 zero := by decide +kernel

private theorem source_117_3 : sourceChunk .gamma47B 117 3 =
    source_117_data.getD 3 zero := by decide +kernel

private theorem source_117_4 : sourceChunk .gamma47B 117 4 =
    source_117_data.getD 4 zero := by decide +kernel

private theorem source_117_5 : sourceChunk .gamma47B 117 5 =
    source_117_data.getD 5 zero := by decide +kernel

private theorem source_117_chunks (b : Fin 6) : sourceChunk .gamma47B 117 b =
    source_117_data.getD b.val zero := by
  fin_cases b
  · exact source_117_0
  · exact source_117_1
  · exact source_117_2
  · exact source_117_3
  · exact source_117_4
  · exact source_117_5

private theorem source_117 : pack 2 (original .gamma47B 117) = (⟨2467393674427666147417936342451368695550786460103964420067534787744389013077435664345311876935131334835271010634818651508250401056537010635852788075949000428002259283403500006130011393200378451132784368329937844461715541672337273881391869720955202088951590199631422445796126715317511416988273578549795526360605998766828447531457469309933610803891137982693138545058114943788671170357828228357952084195516197475592209437736411581775987345066290221974377765704778940787732019580200853210921544142001537024, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 117 =
    (fun b => source_117_data.getD b.val zero) from funext source_117_chunks]
  decide +kernel

theorem orbit_gamma47B_step_117 : checkStep 2 (original .gamma47B) witness_gamma47B 117 = true := by
  unfold checkStep
  rw [source_117]
  decide +kernel

private def source_118_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4964688718782390289346143898212788945553124286577793242456730615751230086462808936198931819981303198185493882054805447955162241379263223232053094170085406036905828268174827197842460559469538030901370004775421770154693668786546909981098113759373173002698238623039087902356798055960963418005534760358016663296808089642877531320714850080408680524388850396317191425855610070307058951074781670803629015756783079955479222148200988540951476329810428331157065050286945194219697147847861925896365069032417842088385173056779190272, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_118_0 : sourceChunk .gamma47B 118 0 =
    source_118_data.getD 0 zero := by decide +kernel

private theorem source_118_1 : sourceChunk .gamma47B 118 1 =
    source_118_data.getD 1 zero := by decide +kernel

private theorem source_118_2 : sourceChunk .gamma47B 118 2 =
    source_118_data.getD 2 zero := by decide +kernel

private theorem source_118_3 : sourceChunk .gamma47B 118 3 =
    source_118_data.getD 3 zero := by decide +kernel

private theorem source_118_4 : sourceChunk .gamma47B 118 4 =
    source_118_data.getD 4 zero := by decide +kernel

private theorem source_118_5 : sourceChunk .gamma47B 118 5 =
    source_118_data.getD 5 zero := by decide +kernel

private theorem source_118_chunks (b : Fin 6) : sourceChunk .gamma47B 118 b =
    source_118_data.getD b.val zero := by
  fin_cases b
  · exact source_118_0
  · exact source_118_1
  · exact source_118_2
  · exact source_118_3
  · exact source_118_4
  · exact source_118_5

private theorem source_118 : pack 2 (original .gamma47B 118) = (⟨4964688718782390289346143898212788945553124286577793242456730615751230086462808936198931819981303198185493882054805447955162241379263223232053094170085406036905828268174827197842460559469538030901370004775421770154693668786546909981098113759373173002698238623039087902356798055960963418005534760358016663296808089642877531320714850080408680524388850396317191425855610070307058951074781670803629015756783079955479222148200988540951476329810428331157065050286945194219697147847861925896365069032417842088385173056779190272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 118 =
    (fun b => source_118_data.getD b.val zero) from funext source_118_chunks]
  decide +kernel

theorem orbit_gamma47B_step_118 : checkStep 2 (original .gamma47B) witness_gamma47B 118 = true := by
  unfold checkStep
  rw [source_118]
  decide +kernel

private def source_119_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4964767289638290223338554111650461092343974232842306505886875062321418610443854932840092300086287426722094770312358733574248013640748465247612602530828713383135998777989932755598938657924126712020202309650637025473134462263060468431426828647635274282421380918055885780482849775963779320909561494638581479140574907773881963975495902097100342856025159879427106726704362496010774690220967890968544559809017402658405015521674988255684098246739981885725205960169136331794978831498764793072146849046324042213942309826812968960, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_119_0 : sourceChunk .gamma47B 119 0 =
    source_119_data.getD 0 zero := by decide +kernel

private theorem source_119_1 : sourceChunk .gamma47B 119 1 =
    source_119_data.getD 1 zero := by decide +kernel

private theorem source_119_2 : sourceChunk .gamma47B 119 2 =
    source_119_data.getD 2 zero := by decide +kernel

private theorem source_119_3 : sourceChunk .gamma47B 119 3 =
    source_119_data.getD 3 zero := by decide +kernel

private theorem source_119_4 : sourceChunk .gamma47B 119 4 =
    source_119_data.getD 4 zero := by decide +kernel

private theorem source_119_5 : sourceChunk .gamma47B 119 5 =
    source_119_data.getD 5 zero := by decide +kernel

private theorem source_119_chunks (b : Fin 6) : sourceChunk .gamma47B 119 b =
    source_119_data.getD b.val zero := by
  fin_cases b
  · exact source_119_0
  · exact source_119_1
  · exact source_119_2
  · exact source_119_3
  · exact source_119_4
  · exact source_119_5

private theorem source_119 : pack 2 (original .gamma47B 119) = (⟨4964767289638290223338554111650461092343974232842306505886875062321418610443854932840092300086287426722094770312358733574248013640748465247612602530828713383135998777989932755598938657924126712020202309650637025473134462263060468431426828647635274282421380918055885780482849775963779320909561494638581479140574907773881963975495902097100342856025159879427106726704362496010774690220967890968544559809017402658405015521674988255684098246739981885725205960169136331794978831498764793072146849046324042213942309826812968960, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 119 =
    (fun b => source_119_data.getD b.val zero) from funext source_119_chunks]
  decide +kernel

theorem orbit_gamma47B_step_119 : checkStep 2 (original .gamma47B) witness_gamma47B 119 = true := by
  unfold checkStep
  rw [source_119]
  decide +kernel

end Brent.Paper2.Orbit
