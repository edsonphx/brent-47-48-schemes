import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.AT47

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_72_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2124558367973241693660917232986575640453648349510209497439592250214433970044341901190330634953997789604429883909562095116798050994964711233144623305712558808038326910542520957932666880, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_72_0 : sourceChunk .at47 72 0 =
    source_72_data.getD 0 zero := by decide +kernel

private theorem source_72_1 : sourceChunk .at47 72 1 =
    source_72_data.getD 1 zero := by decide +kernel

private theorem source_72_2 : sourceChunk .at47 72 2 =
    source_72_data.getD 2 zero := by decide +kernel

private theorem source_72_3 : sourceChunk .at47 72 3 =
    source_72_data.getD 3 zero := by decide +kernel

private theorem source_72_4 : sourceChunk .at47 72 4 =
    source_72_data.getD 4 zero := by decide +kernel

private theorem source_72_5 : sourceChunk .at47 72 5 =
    source_72_data.getD 5 zero := by decide +kernel

private theorem source_72_chunks (b : Fin 6) : sourceChunk .at47 72 b =
    source_72_data.getD b.val zero := by
  fin_cases b
  · exact source_72_0
  · exact source_72_1
  · exact source_72_2
  · exact source_72_3
  · exact source_72_4
  · exact source_72_5

private theorem source_72 : pack 2 (original .at47 72) = (⟨2124558367973241693660917232986575640453648349510209497439592250214433970044341901190330634953997789604429883909562095116798050994964711233144623305712558808038326910542520957932666880, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 72 =
    (fun b => source_72_data.getD b.val zero) from funext source_72_chunks]
  decide +kernel

theorem orbit_at47_step_72 : checkStep 2 (original .at47) witness_at47 72 = true := by
  unfold checkStep
  rw [source_72]
  decide +kernel

private def source_73_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2137000517973711373633890049800947992771409809604855003497763524790686197877647695395849130207758454058421911604819906428933502803837064283561740539568691298836508628751777404697968640, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_73_0 : sourceChunk .at47 73 0 =
    source_73_data.getD 0 zero := by decide +kernel

private theorem source_73_1 : sourceChunk .at47 73 1 =
    source_73_data.getD 1 zero := by decide +kernel

private theorem source_73_2 : sourceChunk .at47 73 2 =
    source_73_data.getD 2 zero := by decide +kernel

private theorem source_73_3 : sourceChunk .at47 73 3 =
    source_73_data.getD 3 zero := by decide +kernel

private theorem source_73_4 : sourceChunk .at47 73 4 =
    source_73_data.getD 4 zero := by decide +kernel

private theorem source_73_5 : sourceChunk .at47 73 5 =
    source_73_data.getD 5 zero := by decide +kernel

private theorem source_73_chunks (b : Fin 6) : sourceChunk .at47 73 b =
    source_73_data.getD b.val zero := by
  fin_cases b
  · exact source_73_0
  · exact source_73_1
  · exact source_73_2
  · exact source_73_3
  · exact source_73_4
  · exact source_73_5

private theorem source_73 : pack 2 (original .at47 73) = (⟨2137000517973711373633890049800947992771409809604855003497763524790686197877647695395849130207758454058421911604819906428933502803837064283561740539568691298836508628751777404697968640, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 73 =
    (fun b => source_73_data.getD b.val zero) from funext source_73_chunks]
  decide +kernel

theorem orbit_at47_step_73 : checkStep 2 (original .at47) witness_at47 73 = true := by
  unfold checkStep
  rw [source_73]
  decide +kernel

private def source_74_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨6429784345522914487095440853004725206291697422497025855821892905845120013159176895319457835718277450917260986500390290847195545118059829437954536683900061716986382061703463125468162810208510569590292480, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_74_0 : sourceChunk .at47 74 0 =
    source_74_data.getD 0 zero := by decide +kernel

private theorem source_74_1 : sourceChunk .at47 74 1 =
    source_74_data.getD 1 zero := by decide +kernel

private theorem source_74_2 : sourceChunk .at47 74 2 =
    source_74_data.getD 2 zero := by decide +kernel

private theorem source_74_3 : sourceChunk .at47 74 3 =
    source_74_data.getD 3 zero := by decide +kernel

private theorem source_74_4 : sourceChunk .at47 74 4 =
    source_74_data.getD 4 zero := by decide +kernel

private theorem source_74_5 : sourceChunk .at47 74 5 =
    source_74_data.getD 5 zero := by decide +kernel

private theorem source_74_chunks (b : Fin 6) : sourceChunk .at47 74 b =
    source_74_data.getD b.val zero := by
  fin_cases b
  · exact source_74_0
  · exact source_74_1
  · exact source_74_2
  · exact source_74_3
  · exact source_74_4
  · exact source_74_5

private theorem source_74 : pack 2 (original .at47 74) = (⟨6429784345522914487095440853004725206291697422497025855821892905845120013159176895319457835718277450917260986500390290847195545118059829437954536683900061716986382061703463125468162810208510569590292480, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 74 =
    (fun b => source_74_data.getD b.val zero) from funext source_74_chunks]
  decide +kernel

theorem orbit_at47_step_74 : checkStep 2 (original .at47) witness_at47 74 = true := by
  unfold checkStep
  rw [source_74]
  decide +kernel

private def source_75_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨6429840727878914523582565619438355225135622245209091651822480007845056680032988562204057939132180160285683738475886856978531440152154732150531354215397859511626682093087899202474899374987598716104343552, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_75_0 : sourceChunk .at47 75 0 =
    source_75_data.getD 0 zero := by decide +kernel

private theorem source_75_1 : sourceChunk .at47 75 1 =
    source_75_data.getD 1 zero := by decide +kernel

private theorem source_75_2 : sourceChunk .at47 75 2 =
    source_75_data.getD 2 zero := by decide +kernel

private theorem source_75_3 : sourceChunk .at47 75 3 =
    source_75_data.getD 3 zero := by decide +kernel

private theorem source_75_4 : sourceChunk .at47 75 4 =
    source_75_data.getD 4 zero := by decide +kernel

private theorem source_75_5 : sourceChunk .at47 75 5 =
    source_75_data.getD 5 zero := by decide +kernel

private theorem source_75_chunks (b : Fin 6) : sourceChunk .at47 75 b =
    source_75_data.getD b.val zero := by
  fin_cases b
  · exact source_75_0
  · exact source_75_1
  · exact source_75_2
  · exact source_75_3
  · exact source_75_4
  · exact source_75_5

private theorem source_75 : pack 2 (original .at47 75) = (⟨6429840727878914523582565619438355225135622245209091651822480007845056680032988562204057939132180160285683738475886856978531440152154732150531354215397859511626682093087899202474899374987598716104343552, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 75 =
    (fun b => source_75_data.getD b.val zero) from funext source_75_chunks]
  decide +kernel

theorem orbit_at47_step_75 : checkStep 2 (original .at47) witness_at47 75 = true := by
  unfold checkStep
  rw [source_75]
  decide +kernel

private def source_76_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2542539290094948320182234991129503551782337269084384237882422824197696366830336844364157219600313522642678907168159605267144149653836868815687159323941074018276002072129740712127990009280143732804761923365562610614272, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_76_0 : sourceChunk .at47 76 0 =
    source_76_data.getD 0 zero := by decide +kernel

private theorem source_76_1 : sourceChunk .at47 76 1 =
    source_76_data.getD 1 zero := by decide +kernel

private theorem source_76_2 : sourceChunk .at47 76 2 =
    source_76_data.getD 2 zero := by decide +kernel

private theorem source_76_3 : sourceChunk .at47 76 3 =
    source_76_data.getD 3 zero := by decide +kernel

private theorem source_76_4 : sourceChunk .at47 76 4 =
    source_76_data.getD 4 zero := by decide +kernel

private theorem source_76_5 : sourceChunk .at47 76 5 =
    source_76_data.getD 5 zero := by decide +kernel

private theorem source_76_chunks (b : Fin 6) : sourceChunk .at47 76 b =
    source_76_data.getD b.val zero := by
  fin_cases b
  · exact source_76_0
  · exact source_76_1
  · exact source_76_2
  · exact source_76_3
  · exact source_76_4
  · exact source_76_5

private theorem source_76 : pack 2 (original .at47 76) = (⟨2542539290094948320182234991129503551782337269084384237882422824197696366830336844364157219600313522642678907168159605267144149653836868815687159323941074018276002072129740712127990009280143732804761923365562610614272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 76 =
    (fun b => source_76_data.getD b.val zero) from funext source_76_chunks]
  decide +kernel

theorem orbit_at47_step_76 : checkStep 2 (original .at47) witness_at47 76 = true := by
  unfold checkStep
  rw [source_76]
  decide +kernel

private def source_77_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2542555072348552196758443344341102223416471723087769643095920413233156552499029249634699693147432724967219404725904149610223982198430863640103110411029483389259270475614857424483903007963013200867858571831386151321600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_77_0 : sourceChunk .at47 77 0 =
    source_77_data.getD 0 zero := by decide +kernel

private theorem source_77_1 : sourceChunk .at47 77 1 =
    source_77_data.getD 1 zero := by decide +kernel

private theorem source_77_2 : sourceChunk .at47 77 2 =
    source_77_data.getD 2 zero := by decide +kernel

private theorem source_77_3 : sourceChunk .at47 77 3 =
    source_77_data.getD 3 zero := by decide +kernel

private theorem source_77_4 : sourceChunk .at47 77 4 =
    source_77_data.getD 4 zero := by decide +kernel

private theorem source_77_5 : sourceChunk .at47 77 5 =
    source_77_data.getD 5 zero := by decide +kernel

private theorem source_77_chunks (b : Fin 6) : sourceChunk .at47 77 b =
    source_77_data.getD b.val zero := by
  fin_cases b
  · exact source_77_0
  · exact source_77_1
  · exact source_77_2
  · exact source_77_3
  · exact source_77_4
  · exact source_77_5

private theorem source_77 : pack 2 (original .at47 77) = (⟨2542555072348552196758443344341102223416471723087769643095920413233156552499029249634699693147432724967219404725904149610223982198430863640103110411029483389259270475614857424483903007963013200867858571831386151321600, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 77 =
    (fun b => source_77_data.getD b.val zero) from funext source_77_chunks]
  decide +kernel

theorem orbit_at47_step_77 : checkStep 2 (original .at47) witness_at47 77 = true := by
  unfold checkStep
  rw [source_77]
  decide +kernel

private def source_78_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨180781018575430735703132795726755630564851515263373642478560901730382134734216097720536960223710270274840133671038586468446424175929746370506656062555172159344483931043823249156032400015665724266941154715387266732943998976, 0⟩ : Row), (⟨704242826048514941774122043350422301676585502881548413939540694983496745627755921582708028223541297859376514559391976078385448174307940707837765077399051405430145836290707794070408423023317849239584631958477831772255593128513241088, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_78_0 : sourceChunk .at47 78 0 =
    source_78_data.getD 0 zero := by decide +kernel

private theorem source_78_1 : sourceChunk .at47 78 1 =
    source_78_data.getD 1 zero := by decide +kernel

private theorem source_78_2 : sourceChunk .at47 78 2 =
    source_78_data.getD 2 zero := by decide +kernel

private theorem source_78_3 : sourceChunk .at47 78 3 =
    source_78_data.getD 3 zero := by decide +kernel

private theorem source_78_4 : sourceChunk .at47 78 4 =
    source_78_data.getD 4 zero := by decide +kernel

private theorem source_78_5 : sourceChunk .at47 78 5 =
    source_78_data.getD 5 zero := by decide +kernel

private theorem source_78_chunks (b : Fin 6) : sourceChunk .at47 78 b =
    source_78_data.getD b.val zero := by
  fin_cases b
  · exact source_78_0
  · exact source_78_1
  · exact source_78_2
  · exact source_78_3
  · exact source_78_4
  · exact source_78_5

private theorem source_78 : pack 2 (original .at47 78) = (⟨704242826229295960349552779053555097403341133446399929202914337462057647358138056316924125944078258083086784834232109749424034642754364883767511447905707467985317995635191725114231672179350249255250356225418986487642859861457240064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 78 =
    (fun b => source_78_data.getD b.val zero) from funext source_78_chunks]
  decide +kernel

theorem orbit_at47_step_78 : checkStep 2 (original .at47) witness_at47 78 = true := by
  unfold checkStep
  rw [source_78]
  decide +kernel

private def source_79_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨10735048517851730332722513202661508900583489084693523113990101829473316015880559750426194394331691577605340775624708880688269525801325626158414511823601321660004068137581274028642051492977703598891538695910710768998604213321728, 0⟩ : Row), (⟨704242826048514941774122043350422301676585502881548413939540694983496745627755921582708028223541297859376514559391976078385448174307940707837765077399051405430145836290707794070408423023317849239584631958477831772255593128513241088, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_79_0 : sourceChunk .at47 79 0 =
    source_79_data.getD 0 zero := by decide +kernel

private theorem source_79_1 : sourceChunk .at47 79 1 =
    source_79_data.getD 1 zero := by decide +kernel

private theorem source_79_2 : sourceChunk .at47 79 2 =
    source_79_data.getD 2 zero := by decide +kernel

private theorem source_79_3 : sourceChunk .at47 79 3 =
    source_79_data.getD 3 zero := by decide +kernel

private theorem source_79_4 : sourceChunk .at47 79 4 =
    source_79_data.getD 4 zero := by decide +kernel

private theorem source_79_5 : sourceChunk .at47 79 5 =
    source_79_data.getD 5 zero := by decide +kernel

private theorem source_79_chunks (b : Fin 6) : sourceChunk .at47 79 b =
    source_79_data.getD b.val zero := by
  fin_cases b
  · exact source_79_0
  · exact source_79_1
  · exact source_79_2
  · exact source_79_3
  · exact source_79_4
  · exact source_79_5

private theorem source_79 : pack 2 (original .at47 79) = (⟨704253561097032793504454765863624963185486086370633107462654685085326218943771802142458454417935629550954119900167600787266136443833742033463923491910875006751805840358845375344437065074810826943183523497173742483024591732726562816, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 79 =
    (fun b => source_79_data.getD b.val zero) from funext source_79_chunks]
  decide +kernel

theorem orbit_at47_step_79 : checkStep 2 (original .at47) witness_at47 79 = true := by
  unfold checkStep
  rw [source_79]
  decide +kernel

private def source_80_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1760355811474167941336326043879977285073880662083945101507351756271636848025888049497481926618535829145362637940591440383808438932233457435140218264835996046675789897039925719994286244848872907179145968330501309303134321951330385011451812118528, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_80_0 : sourceChunk .at47 80 0 =
    source_80_data.getD 0 zero := by decide +kernel

private theorem source_80_1 : sourceChunk .at47 80 1 =
    source_80_data.getD 1 zero := by decide +kernel

private theorem source_80_2 : sourceChunk .at47 80 2 =
    source_80_data.getD 2 zero := by decide +kernel

private theorem source_80_3 : sourceChunk .at47 80 3 =
    source_80_data.getD 3 zero := by decide +kernel

private theorem source_80_4 : sourceChunk .at47 80 4 =
    source_80_data.getD 4 zero := by decide +kernel

private theorem source_80_5 : sourceChunk .at47 80 5 =
    source_80_data.getD 5 zero := by decide +kernel

private theorem source_80_chunks (b : Fin 6) : sourceChunk .at47 80 b =
    source_80_data.getD b.val zero := by
  fin_cases b
  · exact source_80_0
  · exact source_80_1
  · exact source_80_2
  · exact source_80_3
  · exact source_80_4
  · exact source_80_5

private theorem source_80 : pack 2 (original .at47 80) = (⟨1760355811474167941336326043879977285073880662083945101507351756271636848025888049497481926618535829145362637940591440383808438932233457435140218264835996046675789897039925719994286244848872907179145968330501309303134321951330385011451812118528, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 80 =
    (fun b => source_80_data.getD b.val zero) from funext source_80_chunks]
  decide +kernel

theorem orbit_at47_step_80 : checkStep 2 (original .at47) witness_at47 80 = true := by
  unfold checkStep
  rw [source_80]
  decide +kernel

private def source_81_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1760371275645787475284718509125414951988470317014266453838636418860689170225690625549792733258095283870821498797582058489380716865109317589704271567122589411193886714272218735802003009092954293698670134662133167152345758375962720357620746551296, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_81_0 : sourceChunk .at47 81 0 =
    source_81_data.getD 0 zero := by decide +kernel

private theorem source_81_1 : sourceChunk .at47 81 1 =
    source_81_data.getD 1 zero := by decide +kernel

private theorem source_81_2 : sourceChunk .at47 81 2 =
    source_81_data.getD 2 zero := by decide +kernel

private theorem source_81_3 : sourceChunk .at47 81 3 =
    source_81_data.getD 3 zero := by decide +kernel

private theorem source_81_4 : sourceChunk .at47 81 4 =
    source_81_data.getD 4 zero := by decide +kernel

private theorem source_81_5 : sourceChunk .at47 81 5 =
    source_81_data.getD 5 zero := by decide +kernel

private theorem source_81_chunks (b : Fin 6) : sourceChunk .at47 81 b =
    source_81_data.getD b.val zero := by
  fin_cases b
  · exact source_81_0
  · exact source_81_1
  · exact source_81_2
  · exact source_81_3
  · exact source_81_4
  · exact source_81_5

private theorem source_81 : pack 2 (original .at47 81) = (⟨1760371275645787475284718509125414951988470317014266453838636418860689170225690625549792733258095283870821498797582058489380716865109317589704271567122589411193886714272218735802003009092954293698670134662133167152345758375962720357620746551296, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 81 =
    (fun b => source_81_data.getD b.val zero) from funext source_81_chunks]
  decide +kernel

theorem orbit_at47_step_81 : checkStep 2 (original .at47) witness_at47 81 = true := by
  unfold checkStep
  rw [source_81]
  decide +kernel

private def source_82_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨79763612564867124191737144498508923010443713498049445977244540602257298956810140865362706993856392150631320729378112296599026226018149439231803229507636386894188735543255027521783800927331925557440437347480060431138971789329770964916587040347528797498889994240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_82_0 : sourceChunk .at47 82 0 =
    source_82_data.getD 0 zero := by decide +kernel

private theorem source_82_1 : sourceChunk .at47 82 1 =
    source_82_data.getD 1 zero := by decide +kernel

private theorem source_82_2 : sourceChunk .at47 82 2 =
    source_82_data.getD 2 zero := by decide +kernel

private theorem source_82_3 : sourceChunk .at47 82 3 =
    source_82_data.getD 3 zero := by decide +kernel

private theorem source_82_4 : sourceChunk .at47 82 4 =
    source_82_data.getD 4 zero := by decide +kernel

private theorem source_82_5 : sourceChunk .at47 82 5 =
    source_82_data.getD 5 zero := by decide +kernel

private theorem source_82_chunks (b : Fin 6) : sourceChunk .at47 82 b =
    source_82_data.getD b.val zero := by
  fin_cases b
  · exact source_82_0
  · exact source_82_1
  · exact source_82_2
  · exact source_82_3
  · exact source_82_4
  · exact source_82_5

private theorem source_82 : pack 2 (original .at47 82) = (⟨79763612564867124191737144498508923010443713498049445977244540602257298956810140865362706993856392150631320729378112296599026226018149439231803229507636386894188735543255027521783800927331925557440437347480060431138971789329770964916587040347528797498889994240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 82 =
    (fun b => source_82_data.getD b.val zero) from funext source_82_chunks]
  decide +kernel

theorem orbit_at47_step_82 : checkStep 2 (original .at47) witness_at47 82 = true := by
  unfold checkStep
  rw [source_82]
  decide +kernel

private def source_83_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨79763964462486887813651844833955076519422163790397647958412623853691521035402525057573569689669789208858939452797552470666066771172753166452237536471075671118396455551266540881471320557851126486884827543295377603262283671414894434175054355773753069759350439936, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_83_0 : sourceChunk .at47 83 0 =
    source_83_data.getD 0 zero := by decide +kernel

private theorem source_83_1 : sourceChunk .at47 83 1 =
    source_83_data.getD 1 zero := by decide +kernel

private theorem source_83_2 : sourceChunk .at47 83 2 =
    source_83_data.getD 2 zero := by decide +kernel

private theorem source_83_3 : sourceChunk .at47 83 3 =
    source_83_data.getD 3 zero := by decide +kernel

private theorem source_83_4 : sourceChunk .at47 83 4 =
    source_83_data.getD 4 zero := by decide +kernel

private theorem source_83_5 : sourceChunk .at47 83 5 =
    source_83_data.getD 5 zero := by decide +kernel

private theorem source_83_chunks (b : Fin 6) : sourceChunk .at47 83 b =
    source_83_data.getD b.val zero := by
  fin_cases b
  · exact source_83_0
  · exact source_83_1
  · exact source_83_2
  · exact source_83_3
  · exact source_83_4
  · exact source_83_5

private theorem source_83 : pack 2 (original .at47 83) = (⟨79763964462486887813651844833955076519422163790397647958412623853691521035402525057573569689669789208858939452797552470666066771172753166452237536471075671118396455551266540881471320557851126486884827543295377603262283671414894434175054355773753069759350439936, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 83 =
    (fun b => source_83_data.getD b.val zero) from funext source_83_chunks]
  decide +kernel

theorem orbit_at47_step_83 : checkStep 2 (original .at47) witness_at47 83 = true := by
  unfold checkStep
  rw [source_83]
  decide +kernel

private def source_84_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨23127677984373025258709744887677496245832616609428927435773940209116312153019979623851415196483986998458066767529747296145338857781159873325309450607997165821364941165481333969729233346058546699314905959917906414549904224497989293772831373019576379590087494197578536421687296, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_84_0 : sourceChunk .at47 84 0 =
    source_84_data.getD 0 zero := by decide +kernel

private theorem source_84_1 : sourceChunk .at47 84 1 =
    source_84_data.getD 1 zero := by decide +kernel

private theorem source_84_2 : sourceChunk .at47 84 2 =
    source_84_data.getD 2 zero := by decide +kernel

private theorem source_84_3 : sourceChunk .at47 84 3 =
    source_84_data.getD 3 zero := by decide +kernel

private theorem source_84_4 : sourceChunk .at47 84 4 =
    source_84_data.getD 4 zero := by decide +kernel

private theorem source_84_5 : sourceChunk .at47 84 5 =
    source_84_data.getD 5 zero := by decide +kernel

private theorem source_84_chunks (b : Fin 6) : sourceChunk .at47 84 b =
    source_84_data.getD b.val zero := by
  fin_cases b
  · exact source_84_0
  · exact source_84_1
  · exact source_84_2
  · exact source_84_3
  · exact source_84_4
  · exact source_84_5

private theorem source_84 : pack 2 (original .at47 84) = (⟨23127677984373025258709744887677496245832616609428927435773940209116312153019979623851415196483986998458066767529747296145338857781159873325309450607997165821364941165481333969729233346058546699314905959917906414549904224497989293772831373019576379590087494197578536421687296, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 84 =
    (fun b => source_84_data.getD b.val zero) from funext source_84_chunks]
  decide +kernel

theorem orbit_at47_step_84 : checkStep 2 (original .at47) witness_at47 84 = true := by
  unfold checkStep
  rw [source_84]
  decide +kernel

private def source_85_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨23127777297238055123132968238263346450813694799863880684578224888945987561915646766758000371728136033770897192160353745317071064635597243491713002360823766176673237861909879934581211272261597431819590480721328420267112498318287200540791876925827827413190391318932602621001728, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_85_0 : sourceChunk .at47 85 0 =
    source_85_data.getD 0 zero := by decide +kernel

private theorem source_85_1 : sourceChunk .at47 85 1 =
    source_85_data.getD 1 zero := by decide +kernel

private theorem source_85_2 : sourceChunk .at47 85 2 =
    source_85_data.getD 2 zero := by decide +kernel

private theorem source_85_3 : sourceChunk .at47 85 3 =
    source_85_data.getD 3 zero := by decide +kernel

private theorem source_85_4 : sourceChunk .at47 85 4 =
    source_85_data.getD 4 zero := by decide +kernel

private theorem source_85_5 : sourceChunk .at47 85 5 =
    source_85_data.getD 5 zero := by decide +kernel

private theorem source_85_chunks (b : Fin 6) : sourceChunk .at47 85 b =
    source_85_data.getD b.val zero := by
  fin_cases b
  · exact source_85_0
  · exact source_85_1
  · exact source_85_2
  · exact source_85_3
  · exact source_85_4
  · exact source_85_5

private theorem source_85 : pack 2 (original .at47 85) = (⟨23127777297238055123132968238263346450813694799863880684578224888945987561915646766758000371728136033770897192160353745317071064635597243491713002360823766176673237861909879934581211272261597431819590480721328420267112498318287200540791876925827827413190391318932602621001728, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 85 =
    (fun b => source_85_data.getD b.val zero) from funext source_85_chunks]
  decide +kernel

theorem orbit_at47_step_85 : checkStep 2 (original .at47) witness_at47 85 = true := by
  unfold checkStep
  rw [source_85]
  decide +kernel

private def source_86_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨5296159421305655626628573698205336743900154173489927536079353356852164280445539656223552130832410139744117933664970516461470822735096760305847894004357469418233306005216496156143852804300979388491505254041612526792036812273746985816570707201785331724803718256773215991213062974073976389632, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_86_0 : sourceChunk .at47 86 0 =
    source_86_data.getD 0 zero := by decide +kernel

private theorem source_86_1 : sourceChunk .at47 86 1 =
    source_86_data.getD 1 zero := by decide +kernel

private theorem source_86_2 : sourceChunk .at47 86 2 =
    source_86_data.getD 2 zero := by decide +kernel

private theorem source_86_3 : sourceChunk .at47 86 3 =
    source_86_data.getD 3 zero := by decide +kernel

private theorem source_86_4 : sourceChunk .at47 86 4 =
    source_86_data.getD 4 zero := by decide +kernel

private theorem source_86_5 : sourceChunk .at47 86 5 =
    source_86_data.getD 5 zero := by decide +kernel

private theorem source_86_chunks (b : Fin 6) : sourceChunk .at47 86 b =
    source_86_data.getD b.val zero := by
  fin_cases b
  · exact source_86_0
  · exact source_86_1
  · exact source_86_2
  · exact source_86_3
  · exact source_86_4
  · exact source_86_5

private theorem source_86 : pack 2 (original .at47 86) = (⟨5296159421305655626628573698205336743900154173489927536079353356852164280445539656223552130832410139744117933664970516461470822735096760305847894004357469418233306005216496156143852804300979388491505254041612526792036812273746985816570707201785331724803718256773215991213062974073976389632, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 86 =
    (fun b => source_86_data.getD b.val zero) from funext source_86_chunks]
  decide +kernel

theorem orbit_at47_step_86 : checkStep 2 (original .at47) witness_at47 86 = true := by
  unfold checkStep
  rw [source_86]
  decide +kernel

private def source_87_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨5296266373183016481385969117339385776541869056216283108499901758824652895938394521293189829892286475755960082576939523004453314463075054901587918676826454901692719683425953316936338205209276514977200651257767966822808849741381356897633148556977964884967236797899948391259977617820742582272, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_87_0 : sourceChunk .at47 87 0 =
    source_87_data.getD 0 zero := by decide +kernel

private theorem source_87_1 : sourceChunk .at47 87 1 =
    source_87_data.getD 1 zero := by decide +kernel

private theorem source_87_2 : sourceChunk .at47 87 2 =
    source_87_data.getD 2 zero := by decide +kernel

private theorem source_87_3 : sourceChunk .at47 87 3 =
    source_87_data.getD 3 zero := by decide +kernel

private theorem source_87_4 : sourceChunk .at47 87 4 =
    source_87_data.getD 4 zero := by decide +kernel

private theorem source_87_5 : sourceChunk .at47 87 5 =
    source_87_data.getD 5 zero := by decide +kernel

private theorem source_87_chunks (b : Fin 6) : sourceChunk .at47 87 b =
    source_87_data.getD b.val zero := by
  fin_cases b
  · exact source_87_0
  · exact source_87_1
  · exact source_87_2
  · exact source_87_3
  · exact source_87_4
  · exact source_87_5

private theorem source_87 : pack 2 (original .at47 87) = (⟨5296266373183016481385969117339385776541869056216283108499901758824652895938394521293189829892286475755960082576939523004453314463075054901587918676826454901692719683425953316936338205209276514977200651257767966822808849741381356897633148556977964884967236797899948391259977617820742582272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 87 =
    (fun b => source_87_data.getD b.val zero) from funext source_87_chunks]
  decide +kernel

theorem orbit_at47_step_87 : checkStep 2 (original .at47) witness_at47 87 = true := by
  unfold checkStep
  rw [source_87]
  decide +kernel

private def source_88_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1377558253114156774542683753668336135939418067074874683329314633289492343109126816838422691400207887287397125697924474144450628735300051935736953753456676018824319874460265196949595511050286955196660166259798327027068088312313911993458832879565796284590254454062186565071543347113347141247637994952720384, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_88_0 : sourceChunk .at47 88 0 =
    source_88_data.getD 0 zero := by decide +kernel

private theorem source_88_1 : sourceChunk .at47 88 1 =
    source_88_data.getD 1 zero := by decide +kernel

private theorem source_88_2 : sourceChunk .at47 88 2 =
    source_88_data.getD 2 zero := by decide +kernel

private theorem source_88_3 : sourceChunk .at47 88 3 =
    source_88_data.getD 3 zero := by decide +kernel

private theorem source_88_4 : sourceChunk .at47 88 4 =
    source_88_data.getD 4 zero := by decide +kernel

private theorem source_88_5 : sourceChunk .at47 88 5 =
    source_88_data.getD 5 zero := by decide +kernel

private theorem source_88_chunks (b : Fin 6) : sourceChunk .at47 88 b =
    source_88_data.getD b.val zero := by
  fin_cases b
  · exact source_88_0
  · exact source_88_1
  · exact source_88_2
  · exact source_88_3
  · exact source_88_4
  · exact source_88_5

private theorem source_88 : pack 2 (original .at47 88) = (⟨1377558253114156774542683753668336135939418067074874683329314633289492343109126816838422691400207887287397125697924474144450628735300051935736953753456676018824319874460265196949595511050286955196660166259798327027068088312313911993458832879565796284590254454062186565071543347113347141247637994952720384, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 88 =
    (fun b => source_88_data.getD b.val zero) from funext source_88_chunks]
  decide +kernel

theorem orbit_at47_step_88 : checkStep 2 (original .at47) witness_at47 88 = true := by
  unfold checkStep
  rw [source_88]
  decide +kernel

private def source_89_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1377572763671231365721237620189937690734116797846570514020381333168103985607834646596662048723321305263890101324954800404248645435131332059084618292521827773269196164120084819636499457019581079024346497306015912972221754436514286965101295621100876125614802186934417426926569166835044245425848033394819072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_89_0 : sourceChunk .at47 89 0 =
    source_89_data.getD 0 zero := by decide +kernel

private theorem source_89_1 : sourceChunk .at47 89 1 =
    source_89_data.getD 1 zero := by decide +kernel

private theorem source_89_2 : sourceChunk .at47 89 2 =
    source_89_data.getD 2 zero := by decide +kernel

private theorem source_89_3 : sourceChunk .at47 89 3 =
    source_89_data.getD 3 zero := by decide +kernel

private theorem source_89_4 : sourceChunk .at47 89 4 =
    source_89_data.getD 4 zero := by decide +kernel

private theorem source_89_5 : sourceChunk .at47 89 5 =
    source_89_data.getD 5 zero := by decide +kernel

private theorem source_89_chunks (b : Fin 6) : sourceChunk .at47 89 b =
    source_89_data.getD b.val zero := by
  fin_cases b
  · exact source_89_0
  · exact source_89_1
  · exact source_89_2
  · exact source_89_3
  · exact source_89_4
  · exact source_89_5

private theorem source_89 : pack 2 (original .at47 89) = (⟨1377572763671231365721237620189937690734116797846570514020381333168103985607834646596662048723321305263890101324954800404248645435131332059084618292521827773269196164120084819636499457019581079024346497306015912972221754436514286965101295621100876125614802186934417426926569166835044245425848033394819072, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 89 =
    (fun b => source_89_data.getD b.val zero) from funext source_89_chunks]
  decide +kernel

theorem orbit_at47_step_89 : checkStep 2 (original .at47) witness_at47 89 = true := by
  unfold checkStep
  rw [source_89]
  decide +kernel

private def source_90_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨581575140372733494699596318186187373570702561819532419709168523055540824990445074701092694776033261814254882366091021631389036751997839133486237376642948501000521661201785937938455669635815490867839249148056805848184547379272831030397172267741878558624726888085691129790807254093308878700472864906243743188857726697472, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_90_0 : sourceChunk .at47 90 0 =
    source_90_data.getD 0 zero := by decide +kernel

private theorem source_90_1 : sourceChunk .at47 90 1 =
    source_90_data.getD 1 zero := by decide +kernel

private theorem source_90_2 : sourceChunk .at47 90 2 =
    source_90_data.getD 2 zero := by decide +kernel

private theorem source_90_3 : sourceChunk .at47 90 3 =
    source_90_data.getD 3 zero := by decide +kernel

private theorem source_90_4 : sourceChunk .at47 90 4 =
    source_90_data.getD 4 zero := by decide +kernel

private theorem source_90_5 : sourceChunk .at47 90 5 =
    source_90_data.getD 5 zero := by decide +kernel

private theorem source_90_chunks (b : Fin 6) : sourceChunk .at47 90 b =
    source_90_data.getD b.val zero := by
  fin_cases b
  · exact source_90_0
  · exact source_90_1
  · exact source_90_2
  · exact source_90_3
  · exact source_90_4
  · exact source_90_5

private theorem source_90 : pack 2 (original .at47 90) = (⟨581575140372733494699596318186187373570702561819532419709168523055540824990445074701092694776033261814254882366091021631389036751997839133486237376642948501000521661201785937938455669635815490867839249148056805848184547379272831030397172267741878558624726888085691129790807254093308878700472864906243743188857726697472, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 90 =
    (fun b => source_90_data.getD b.val zero) from funext source_90_chunks]
  decide +kernel

theorem orbit_at47_step_90 : checkStep 2 (original .at47) witness_at47 90 = true := by
  unfold checkStep
  rw [source_90]
  decide +kernel

private def source_91_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨581578833553048921419618487421377831898015581012751709802373232509238721283506502332811480611429498595913845783047053792365795236788273169416859319276692733644600241760220840484125545462393989290982316734123086429077024167444355181824580981617636917665454289636752755913605952763982699061564915374175084447546073939968, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_91_0 : sourceChunk .at47 91 0 =
    source_91_data.getD 0 zero := by decide +kernel

private theorem source_91_1 : sourceChunk .at47 91 1 =
    source_91_data.getD 1 zero := by decide +kernel

private theorem source_91_2 : sourceChunk .at47 91 2 =
    source_91_data.getD 2 zero := by decide +kernel

private theorem source_91_3 : sourceChunk .at47 91 3 =
    source_91_data.getD 3 zero := by decide +kernel

private theorem source_91_4 : sourceChunk .at47 91 4 =
    source_91_data.getD 4 zero := by decide +kernel

private theorem source_91_5 : sourceChunk .at47 91 5 =
    source_91_data.getD 5 zero := by decide +kernel

private theorem source_91_chunks (b : Fin 6) : sourceChunk .at47 91 b =
    source_91_data.getD b.val zero := by
  fin_cases b
  · exact source_91_0
  · exact source_91_1
  · exact source_91_2
  · exact source_91_3
  · exact source_91_4
  · exact source_91_5

private theorem source_91 : pack 2 (original .at47 91) = (⟨581578833553048921419618487421377831898015581012751709802373232509238721283506502332811480611429498595913845783047053792365795236788273169416859319276692733644600241760220840484125545462393989290982316734123086429077024167444355181824580981617636917665454289636752755913605952763982699061564915374175084447546073939968, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 91 =
    (fun b => source_91_data.getD b.val zero) from funext source_91_chunks]
  decide +kernel

theorem orbit_at47_step_91 : checkStep 2 (original .at47) witness_at47 91 = true := by
  unfold checkStep
  rw [source_91]
  decide +kernel

private def source_92_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨95412512923232306488222051193735040463443751493320860218194761727778622725114842357065421594100342551826436776018962671355509121280823301155896008627327723978412342611910701696409693232174642943119821920111154732093045385699442165077815031456195719915451866023584348109791401959829763963550056745511296640381987506483846384810196992, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_92_0 : sourceChunk .at47 92 0 =
    source_92_data.getD 0 zero := by decide +kernel

private theorem source_92_1 : sourceChunk .at47 92 1 =
    source_92_data.getD 1 zero := by decide +kernel

private theorem source_92_2 : sourceChunk .at47 92 2 =
    source_92_data.getD 2 zero := by decide +kernel

private theorem source_92_3 : sourceChunk .at47 92 3 =
    source_92_data.getD 3 zero := by decide +kernel

private theorem source_92_4 : sourceChunk .at47 92 4 =
    source_92_data.getD 4 zero := by decide +kernel

private theorem source_92_5 : sourceChunk .at47 92 5 =
    source_92_data.getD 5 zero := by decide +kernel

private theorem source_92_chunks (b : Fin 6) : sourceChunk .at47 92 b =
    source_92_data.getD b.val zero := by
  fin_cases b
  · exact source_92_0
  · exact source_92_1
  · exact source_92_2
  · exact source_92_3
  · exact source_92_4
  · exact source_92_5

private theorem source_92 : pack 2 (original .at47 92) = (⟨95412512923232306488222051193735040463443751493320860218194761727778622725114842357065421594100342551826436776018962671355509121280823301155896008627327723978412342611910701696409693232174642943119821920111154732093045385699442165077815031456195719915451866023584348109791401959829763963550056745511296640381987506483846384810196992, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 92 =
    (fun b => source_92_data.getD b.val zero) from funext source_92_chunks]
  decide +kernel

theorem orbit_at47_step_92 : checkStep 2 (original .at47) witness_at47 92 = true := by
  unfold checkStep
  rw [source_92]
  decide +kernel

private def source_93_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨95413600999789487268407591376196909517557261316744820957140610767639813826650650529770423654132137656844248474780426916141727773049749579856319390218105388438085096721452369469698286964893432134152397864039011450587409632817983603538850673686957115564313989517695051944443844439426377996119382240747137706863730933241357569691222016, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_93_0 : sourceChunk .at47 93 0 =
    source_93_data.getD 0 zero := by decide +kernel

private theorem source_93_1 : sourceChunk .at47 93 1 =
    source_93_data.getD 1 zero := by decide +kernel

private theorem source_93_2 : sourceChunk .at47 93 2 =
    source_93_data.getD 2 zero := by decide +kernel

private theorem source_93_3 : sourceChunk .at47 93 3 =
    source_93_data.getD 3 zero := by decide +kernel

private theorem source_93_4 : sourceChunk .at47 93 4 =
    source_93_data.getD 4 zero := by decide +kernel

private theorem source_93_5 : sourceChunk .at47 93 5 =
    source_93_data.getD 5 zero := by decide +kernel

private theorem source_93_chunks (b : Fin 6) : sourceChunk .at47 93 b =
    source_93_data.getD b.val zero := by
  fin_cases b
  · exact source_93_0
  · exact source_93_1
  · exact source_93_2
  · exact source_93_3
  · exact source_93_4
  · exact source_93_5

private theorem source_93 : pack 2 (original .at47 93) = (⟨95413600999789487268407591376196909517557261316744820957140610767639813826650650529770423654132137656844248474780426916141727773049749579856319390218105388438085096721452369469698286964893432134152397864039011450587409632817983603538850673686957115564313989517695051944443844439426377996119382240747137706863730933241357569691222016, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 93 =
    (fun b => source_93_data.getD b.val zero) from funext source_93_chunks]
  decide +kernel

theorem orbit_at47_step_93 : checkStep 2 (original .at47) witness_at47 93 = true := by
  unfold checkStep
  rw [source_93]
  decide +kernel

private def source_94_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨10701219131262681474946685493185647388549765923667056260738737365983602669955018980959896098834244537036511898685559122596974509531982207228475187206392047332250479915372330558991811687338702066927344988548979667383843119638714864970995428547610874847190374547511145568417153413765812446410615062184430773487007742947815149073963249827840, 0⟩ : Row), (⟨93341564167552291064502553892831004042260457982545164566338192094298855279681332888468725491574053638177252970693220591040739453666742173233541285538041115853980213884705539021468785395837332763079914569308209109631527371330007474653698932123260532905425784255790350145911869207024615475636361249648936824741434071607718724463925351576869273600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_94_0 : sourceChunk .at47 94 0 =
    source_94_data.getD 0 zero := by decide +kernel

private theorem source_94_1 : sourceChunk .at47 94 1 =
    source_94_data.getD 1 zero := by decide +kernel

private theorem source_94_2 : sourceChunk .at47 94 2 =
    source_94_data.getD 2 zero := by decide +kernel

private theorem source_94_3 : sourceChunk .at47 94 3 =
    source_94_data.getD 3 zero := by decide +kernel

private theorem source_94_4 : sourceChunk .at47 94 4 =
    source_94_data.getD 4 zero := by decide +kernel

private theorem source_94_5 : sourceChunk .at47 94 5 =
    source_94_data.getD 5 zero := by decide +kernel

private theorem source_94_chunks (b : Fin 6) : sourceChunk .at47 94 b =
    source_94_data.getD b.val zero := by
  fin_cases b
  · exact source_94_0
  · exact source_94_1
  · exact source_94_2
  · exact source_94_3
  · exact source_94_4
  · exact source_94_5

private theorem source_94 : pack 2 (original .at47 94) = (⟨93341574868771422327184028839516497227907846532311088233394452833036221263284002843487706451470152472421790007205119276599862050641251705215748514013228322246027546135185454393799344387649020101781981496653197658611194755173127113368563903118689080516300631446164897657057437624178029241448807660263999009172207558615461672279074425540119101440, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 94 =
    (fun b => source_94_data.getD b.val zero) from funext source_94_chunks]
  decide +kernel

theorem orbit_at47_step_94 : checkStep 2 (original .at47) witness_at47 94 = true := by
  unfold checkStep
  rw [source_94]
  decide +kernel

private def source_95_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨93356148786953471109981382416876758886642061179104937248301682436813589475818783096732548729932112084058218166469891406758089569206377601698109026363906434778332398293125024261940889893555432346324145805959663517304907297481777788321613572581404792363692257034580317388122167936588213071804429431094194471120299920681407430514622839913053159424, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_95_0 : sourceChunk .at47 95 0 =
    source_95_data.getD 0 zero := by decide +kernel

private theorem source_95_1 : sourceChunk .at47 95 1 =
    source_95_data.getD 1 zero := by decide +kernel

private theorem source_95_2 : sourceChunk .at47 95 2 =
    source_95_data.getD 2 zero := by decide +kernel

private theorem source_95_3 : sourceChunk .at47 95 3 =
    source_95_data.getD 3 zero := by decide +kernel

private theorem source_95_4 : sourceChunk .at47 95 4 =
    source_95_data.getD 4 zero := by decide +kernel

private theorem source_95_5 : sourceChunk .at47 95 5 =
    source_95_data.getD 5 zero := by decide +kernel

private theorem source_95_chunks (b : Fin 6) : sourceChunk .at47 95 b =
    source_95_data.getD b.val zero := by
  fin_cases b
  · exact source_95_0
  · exact source_95_1
  · exact source_95_2
  · exact source_95_3
  · exact source_95_4
  · exact source_95_5

private theorem source_95 : pack 2 (original .at47 95) = (⟨93356148786953471109981382416876758886642061179104937248301682436813589475818783096732548729932112084058218166469891406758089569206377601698109026363906434778332398293125024261940889893555432346324145805959663517304907297481777788321613572581404792363692257034580317388122167936588213071804429431094194471120299920681407430514622839913053159424, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 95 =
    (fun b => source_95_data.getD b.val zero) from funext source_95_chunks]
  decide +kernel

theorem orbit_at47_step_95 : checkStep 2 (original .at47) witness_at47 95 = true := by
  unfold checkStep
  rw [source_95]
  decide +kernel

end Brent.Paper2.Orbit
