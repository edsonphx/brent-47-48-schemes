import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.KM47

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_72_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3814633064855710686243156869836855224358542007958849963498791536080439994000041606994635515909786884386323131441477374201900215892532903185259938167863148533154207675725519502497827258368, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_72_0 : sourceChunk .km47 72 0 =
    source_72_data.getD 0 zero := by decide +kernel

private theorem source_72_1 : sourceChunk .km47 72 1 =
    source_72_data.getD 1 zero := by decide +kernel

private theorem source_72_2 : sourceChunk .km47 72 2 =
    source_72_data.getD 2 zero := by decide +kernel

private theorem source_72_3 : sourceChunk .km47 72 3 =
    source_72_data.getD 3 zero := by decide +kernel

private theorem source_72_4 : sourceChunk .km47 72 4 =
    source_72_data.getD 4 zero := by decide +kernel

private theorem source_72_5 : sourceChunk .km47 72 5 =
    source_72_data.getD 5 zero := by decide +kernel

private theorem source_72_chunks (b : Fin 6) : sourceChunk .km47 72 b =
    source_72_data.getD b.val zero := by
  fin_cases b
  · exact source_72_0
  · exact source_72_1
  · exact source_72_2
  · exact source_72_3
  · exact source_72_4
  · exact source_72_5

private theorem source_72 : pack 2 (original .km47 72) = (⟨3814633064855710686243156869836855224358542007958849963498791536080439994000041606994635515909786884386323131441477374201900215892532903185259938167863148533154207675725519502497827258368, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 72 =
    (fun b => source_72_data.getD b.val zero) from funext source_72_chunks]
  decide +kernel

theorem orbit_km47_step_72 : checkStep 2 (original .km47) witness_km47 72 = true := by
  unfold checkStep
  rw [source_72]
  decide +kernel

private def source_73_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3814641622785882119836599431301048544501011734685897272444514041598540853892064346475717040664665183075538883778363506100096821493020836430225745004180975721710700750827263614699264016384, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_73_0 : sourceChunk .km47 73 0 =
    source_73_data.getD 0 zero := by decide +kernel

private theorem source_73_1 : sourceChunk .km47 73 1 =
    source_73_data.getD 1 zero := by decide +kernel

private theorem source_73_2 : sourceChunk .km47 73 2 =
    source_73_data.getD 2 zero := by decide +kernel

private theorem source_73_3 : sourceChunk .km47 73 3 =
    source_73_data.getD 3 zero := by decide +kernel

private theorem source_73_4 : sourceChunk .km47 73 4 =
    source_73_data.getD 4 zero := by decide +kernel

private theorem source_73_5 : sourceChunk .km47 73 5 =
    source_73_data.getD 5 zero := by decide +kernel

private theorem source_73_chunks (b : Fin 6) : sourceChunk .km47 73 b =
    source_73_data.getD b.val zero := by
  fin_cases b
  · exact source_73_0
  · exact source_73_1
  · exact source_73_2
  · exact source_73_3
  · exact source_73_4
  · exact source_73_5

private theorem source_73 : pack 2 (original .km47 73) = (⟨3814641622785882119836599431301048544501011734685897272444514041598540853892064346475717040664665183075538883778363506100096821493020836430225745004180975721710700750827263614699264016384, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 73 =
    (fun b => source_73_data.getD b.val zero) from funext source_73_chunks]
  decide +kernel

theorem orbit_km47_step_73 : checkStep 2 (original .km47) witness_km47 73 = true := by
  unfold checkStep
  rw [source_73]
  decide +kernel

private def source_74_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨23920328794041477688701646235901656683150525362649179344135746579561607098648923687217045081608201526254585981792439043686049849833009016373243037411847832635899877879782390861392383794155285343371264, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_74_0 : sourceChunk .km47 74 0 =
    source_74_data.getD 0 zero := by decide +kernel

private theorem source_74_1 : sourceChunk .km47 74 1 =
    source_74_data.getD 1 zero := by decide +kernel

private theorem source_74_2 : sourceChunk .km47 74 2 =
    source_74_data.getD 2 zero := by decide +kernel

private theorem source_74_3 : sourceChunk .km47 74 3 =
    source_74_data.getD 3 zero := by decide +kernel

private theorem source_74_4 : sourceChunk .km47 74 4 =
    source_74_data.getD 4 zero := by decide +kernel

private theorem source_74_5 : sourceChunk .km47 74 5 =
    source_74_data.getD 5 zero := by decide +kernel

private theorem source_74_chunks (b : Fin 6) : sourceChunk .km47 74 b =
    source_74_data.getD b.val zero := by
  fin_cases b
  · exact source_74_0
  · exact source_74_1
  · exact source_74_2
  · exact source_74_3
  · exact source_74_4
  · exact source_74_5

private theorem source_74 : pack 2 (original .km47 74) = (⟨23920328794041477688701646235901656683150525362649179344135746579561607098648923687217045081608201526254585981792439043686049849833009016373243037411847832635899877879782390861392383794155285343371264, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 74 =
    (fun b => source_74_data.getD b.val zero) from funext source_74_chunks]
  decide +kernel

theorem orbit_km47_step_74 : checkStep 2 (original .km47) witness_km47 74 = true := by
  unfold checkStep
  rw [source_74]
  decide +kernel

private def source_75_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨23922705696880836031618337838500513233236479248135606388558868627545577311017146217082489740774316514970732864660494488887272465024764692975476002616492777596894697127535287599529492622500034485682176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_75_0 : sourceChunk .km47 75 0 =
    source_75_data.getD 0 zero := by decide +kernel

private theorem source_75_1 : sourceChunk .km47 75 1 =
    source_75_data.getD 1 zero := by decide +kernel

private theorem source_75_2 : sourceChunk .km47 75 2 =
    source_75_data.getD 2 zero := by decide +kernel

private theorem source_75_3 : sourceChunk .km47 75 3 =
    source_75_data.getD 3 zero := by decide +kernel

private theorem source_75_4 : sourceChunk .km47 75 4 =
    source_75_data.getD 4 zero := by decide +kernel

private theorem source_75_5 : sourceChunk .km47 75 5 =
    source_75_data.getD 5 zero := by decide +kernel

private theorem source_75_chunks (b : Fin 6) : sourceChunk .km47 75 b =
    source_75_data.getD b.val zero := by
  fin_cases b
  · exact source_75_0
  · exact source_75_1
  · exact source_75_2
  · exact source_75_3
  · exact source_75_4
  · exact source_75_5

private theorem source_75 : pack 2 (original .km47 75) = (⟨23922705696880836031618337838500513233236479248135606388558868627545577311017146217082489740774316514970732864660494488887272465024764692975476002616492777596894697127535287599529492622500034485682176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 75 =
    (fun b => source_75_data.getD b.val zero) from funext source_75_chunks]
  decide +kernel

theorem orbit_km47_step_75 : checkStep 2 (original .km47) witness_km47 75 = true := by
  unfold checkStep
  rw [source_75]
  decide +kernel

private def source_76_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨7742920048509679729370681099188321712899378954276203601707054349997331071905268517115749813120018448378312535383950092673300789245728084041612449121232043253595580255158284279457605112428297291436199005459348193280, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_76_0 : sourceChunk .km47 76 0 =
    source_76_data.getD 0 zero := by decide +kernel

private theorem source_76_1 : sourceChunk .km47 76 1 =
    source_76_data.getD 1 zero := by decide +kernel

private theorem source_76_2 : sourceChunk .km47 76 2 =
    source_76_data.getD 2 zero := by decide +kernel

private theorem source_76_3 : sourceChunk .km47 76 3 =
    source_76_data.getD 3 zero := by decide +kernel

private theorem source_76_4 : sourceChunk .km47 76 4 =
    source_76_data.getD 4 zero := by decide +kernel

private theorem source_76_5 : sourceChunk .km47 76 5 =
    source_76_data.getD 5 zero := by decide +kernel

private theorem source_76_chunks (b : Fin 6) : sourceChunk .km47 76 b =
    source_76_data.getD b.val zero := by
  fin_cases b
  · exact source_76_0
  · exact source_76_1
  · exact source_76_2
  · exact source_76_3
  · exact source_76_4
  · exact source_76_5

private theorem source_76 : pack 2 (original .km47 76) = (⟨7742920048509679729370681099188321712899378954276203601707054349997331071905268517115749813120018448378312535383950092673300789245728084041612449121232043253595580255158284279457605112428297291436199005459348193280, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 76 =
    (fun b => source_76_data.getD b.val zero) from funext source_76_chunks]
  decide +kernel

theorem orbit_km47_step_76 : checkStep 2 (original .km47) witness_km47 76 = true := by
  unfold checkStep
  rw [source_76]
  decide +kernel

private def source_77_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨7743916596263678834358351123260954420066190781476168655291569749566387924521722534291444144631115915205667792164065917112467266156896082389990399979182289768248240917135639704643645831653603468150639204534402940928, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_77_0 : sourceChunk .km47 77 0 =
    source_77_data.getD 0 zero := by decide +kernel

private theorem source_77_1 : sourceChunk .km47 77 1 =
    source_77_data.getD 1 zero := by decide +kernel

private theorem source_77_2 : sourceChunk .km47 77 2 =
    source_77_data.getD 2 zero := by decide +kernel

private theorem source_77_3 : sourceChunk .km47 77 3 =
    source_77_data.getD 3 zero := by decide +kernel

private theorem source_77_4 : sourceChunk .km47 77 4 =
    source_77_data.getD 4 zero := by decide +kernel

private theorem source_77_5 : sourceChunk .km47 77 5 =
    source_77_data.getD 5 zero := by decide +kernel

private theorem source_77_chunks (b : Fin 6) : sourceChunk .km47 77 b =
    source_77_data.getD b.val zero := by
  fin_cases b
  · exact source_77_0
  · exact source_77_1
  · exact source_77_2
  · exact source_77_3
  · exact source_77_4
  · exact source_77_5

private theorem source_77 : pack 2 (original .km47 77) = (⟨7743916596263678834358351123260954420066190781476168655291569749566387924521722534291444144631115915205667792164065917112467266156896082389990399979182289768248240917135639704643645831653603468150639204534402940928, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 77 =
    (fun b => source_77_data.getD b.val zero) from funext source_77_chunks]
  decide +kernel

theorem orbit_km47_step_77 : checkStep 2 (original .km47) witness_km47 77 = true := by
  unfold checkStep
  rw [source_77]
  decide +kernel

private def source_78_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨158575002564182134838450935963638771623733251886196980145796495141215718013446204828698975055884496900221315689600908010978603095496101054188014455652343165156026147715093922786060882976885207855582078291047837398466560000, 0⟩ : Row), (⟨284274553033577075527767240319061747178384890829473256434152594853402884403023111510780958647823451773160595220421949439606612556905788767964652211006075648047690730472567731729174551812426473051500793309396326065226961704189952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_78_0 : sourceChunk .km47 78 0 =
    source_78_data.getD 0 zero := by decide +kernel

private theorem source_78_1 : sourceChunk .km47 78 1 =
    source_78_data.getD 1 zero := by decide +kernel

private theorem source_78_2 : sourceChunk .km47 78 2 =
    source_78_data.getD 2 zero := by decide +kernel

private theorem source_78_3 : sourceChunk .km47 78 3 =
    source_78_data.getD 3 zero := by decide +kernel

private theorem source_78_4 : sourceChunk .km47 78 4 =
    source_78_data.getD 4 zero := by decide +kernel

private theorem source_78_5 : sourceChunk .km47 78 5 =
    source_78_data.getD 5 zero := by decide +kernel

private theorem source_78_chunks (b : Fin 6) : sourceChunk .km47 78 b =
    source_78_data.getD b.val zero := by
  fin_cases b
  · exact source_78_0
  · exact source_78_1
  · exact source_78_2
  · exact source_78_3
  · exact source_78_4
  · exact source_78_5

private theorem source_78 : pack 2 (original .km47 78) = (⟨284274711608579639709902078769997710817156514562725142631132740649898025618741124956985787346798507657657495441737639040514623535508884264065706399020531300390855886498715446823097337873309449936708648891474617113064360170749952, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 78 =
    (fun b => source_78_data.getD b.val zero) from funext source_78_chunks]
  decide +kernel

theorem orbit_km47_step_78 : checkStep 2 (original .km47) witness_km47 78 = true := by
  unfold checkStep
  rw [source_78]
  decide +kernel

private def source_79_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨1017910183388459580340312383954973704089268814819077415617082859175596265766033276894072443074888661948166193823125469998591386108712134260290095807638942750170767589582762060228164085265850001160972892709426948801268417560576, 0⟩ : Row), (⟨284274553033577075527767240319061747178384890829473256434152594853402884403023111510780958647823451773160595220421949439606612556905788767964652211006075648047690730472567731729174551812426473051500793309396326065226961704189952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_79_0 : sourceChunk .km47 79 0 =
    source_79_data.getD 0 zero := by decide +kernel

private theorem source_79_1 : sourceChunk .km47 79 1 =
    source_79_data.getD 1 zero := by decide +kernel

private theorem source_79_2 : sourceChunk .km47 79 2 =
    source_79_data.getD 2 zero := by decide +kernel

private theorem source_79_3 : sourceChunk .km47 79 3 =
    source_79_data.getD 3 zero := by decide +kernel

private theorem source_79_4 : sourceChunk .km47 79 4 =
    source_79_data.getD 4 zero := by decide +kernel

private theorem source_79_5 : sourceChunk .km47 79 5 =
    source_79_data.getD 5 zero := by decide +kernel

private theorem source_79_chunks (b : Fin 6) : sourceChunk .km47 79 b =
    source_79_data.getD b.val zero := by
  fin_cases b
  · exact source_79_0
  · exact source_79_1
  · exact source_79_2
  · exact source_79_3
  · exact source_79_4
  · exact source_79_5

private theorem source_79 : pack 2 (original .km47 79) = (⟨285292463216965535108107552703016720882474159644292333849769677712578480668789144787675031090898340435108761414245074909605203943014500902224942306813714590797861498062150493789402715897692323052661766202105753014028230121750528, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 79 =
    (fun b => source_79_data.getD b.val zero) from funext source_79_chunks]
  decide +kernel

theorem orbit_km47_step_79 : checkStep 2 (original .km47) witness_km47 79 = true := by
  unfold checkStep
  rw [source_79]
  decide +kernel

private def source_80_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨23898163760047382692801677873943855161656292492685334978345050224504680362961515452652100374644758920241894129483008053859212264604379328534521599940666616235619931050550191583921562293074612993463441156051191090568812917672567206891376183607296, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_80_0 : sourceChunk .km47 80 0 =
    source_80_data.getD 0 zero := by decide +kernel

private theorem source_80_1 : sourceChunk .km47 80 1 =
    source_80_data.getD 1 zero := by decide +kernel

private theorem source_80_2 : sourceChunk .km47 80 2 =
    source_80_data.getD 2 zero := by decide +kernel

private theorem source_80_3 : sourceChunk .km47 80 3 =
    source_80_data.getD 3 zero := by decide +kernel

private theorem source_80_4 : sourceChunk .km47 80 4 =
    source_80_data.getD 4 zero := by decide +kernel

private theorem source_80_5 : sourceChunk .km47 80 5 =
    source_80_data.getD 5 zero := by decide +kernel

private theorem source_80_chunks (b : Fin 6) : sourceChunk .km47 80 b =
    source_80_data.getD b.val zero := by
  fin_cases b
  · exact source_80_0
  · exact source_80_1
  · exact source_80_2
  · exact source_80_3
  · exact source_80_4
  · exact source_80_5

private theorem source_80 : pack 2 (original .km47 80) = (⟨23898163760047382692801677873943855161656292492685334978345050224504680362961515452652100374644758920241894129483008053859212264604379328534521599940666616235619931050550191583921562293074612993463441156051191090568812917672567206891376183607296, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 80 =
    (fun b => source_80_data.getD b.val zero) from funext source_80_chunks]
  decide +kernel

theorem orbit_km47_step_80 : checkStep 2 (original .km47) witness_km47 80 = true := by
  unfold checkStep
  rw [source_80]
  decide +kernel

private def source_81_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨23898219077170576896780049832339735142907512782693632508207222536611723517288121322724031691687036718854175755528036651905080885103768159931033189076442801146977888328297980002847831694056994443553620575060155428217337496797720245226438538559488, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_81_0 : sourceChunk .km47 81 0 =
    source_81_data.getD 0 zero := by decide +kernel

private theorem source_81_1 : sourceChunk .km47 81 1 =
    source_81_data.getD 1 zero := by decide +kernel

private theorem source_81_2 : sourceChunk .km47 81 2 =
    source_81_data.getD 2 zero := by decide +kernel

private theorem source_81_3 : sourceChunk .km47 81 3 =
    source_81_data.getD 3 zero := by decide +kernel

private theorem source_81_4 : sourceChunk .km47 81 4 =
    source_81_data.getD 4 zero := by decide +kernel

private theorem source_81_5 : sourceChunk .km47 81 5 =
    source_81_data.getD 5 zero := by decide +kernel

private theorem source_81_chunks (b : Fin 6) : sourceChunk .km47 81 b =
    source_81_data.getD b.val zero := by
  fin_cases b
  · exact source_81_0
  · exact source_81_1
  · exact source_81_2
  · exact source_81_3
  · exact source_81_4
  · exact source_81_5

private theorem source_81 : pack 2 (original .km47 81) = (⟨23898219077170576896780049832339735142907512782693632508207222536611723517288121322724031691687036718854175755528036651905080885103768159931033189076442801146977888328297980002847831694056994443553620575060155428217337496797720245226438538559488, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 81 =
    (fun b => source_81_data.getD b.val zero) from funext source_81_chunks]
  decide +kernel

theorem orbit_km47_step_81 : checkStep 2 (original .km47) witness_km47 81 = true := by
  unfold checkStep
  rw [source_81]
  decide +kernel

private def source_82_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7387396560473750373253818840395683522814646810967260139734289520631453092970686186340939197217724498519302246169767952250021608135635250748648169890815109173457628667202546837994075111135031529027719509902844680496901609751390259834637654142397943469911834624, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_82_0 : sourceChunk .km47 82 0 =
    source_82_data.getD 0 zero := by decide +kernel

private theorem source_82_1 : sourceChunk .km47 82 1 =
    source_82_data.getD 1 zero := by decide +kernel

private theorem source_82_2 : sourceChunk .km47 82 2 =
    source_82_data.getD 2 zero := by decide +kernel

private theorem source_82_3 : sourceChunk .km47 82 3 =
    source_82_data.getD 3 zero := by decide +kernel

private theorem source_82_4 : sourceChunk .km47 82 4 =
    source_82_data.getD 4 zero := by decide +kernel

private theorem source_82_5 : sourceChunk .km47 82 5 =
    source_82_data.getD 5 zero := by decide +kernel

private theorem source_82_chunks (b : Fin 6) : sourceChunk .km47 82 b =
    source_82_data.getD b.val zero := by
  fin_cases b
  · exact source_82_0
  · exact source_82_1
  · exact source_82_2
  · exact source_82_3
  · exact source_82_4
  · exact source_82_5

private theorem source_82 : pack 2 (original .km47 82) = (⟨7387396560473750373253818840395683522814646810967260139734289520631453092970686186340939197217724498519302246169767952250021608135635250748648169890815109173457628667202546837994075111135031529027719509902844680496901609751390259834637654142397943469911834624, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 82 =
    (fun b => source_82_data.getD b.val zero) from funext source_82_chunks]
  decide +kernel

theorem orbit_km47_step_82 : checkStep 2 (original .km47) witness_km47 82 = true := by
  unfold checkStep
  rw [source_82]
  decide +kernel

private def source_83_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7387529071752255809937112018094369865008468009539861113700306726098202050910476768507796926033344049310470266524199331528980551849916130348087270491269160996788995404898871155913639484780355948957657777431334272421121124750641201620155768330151705759981764608, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_83_0 : sourceChunk .km47 83 0 =
    source_83_data.getD 0 zero := by decide +kernel

private theorem source_83_1 : sourceChunk .km47 83 1 =
    source_83_data.getD 1 zero := by decide +kernel

private theorem source_83_2 : sourceChunk .km47 83 2 =
    source_83_data.getD 2 zero := by decide +kernel

private theorem source_83_3 : sourceChunk .km47 83 3 =
    source_83_data.getD 3 zero := by decide +kernel

private theorem source_83_4 : sourceChunk .km47 83 4 =
    source_83_data.getD 4 zero := by decide +kernel

private theorem source_83_5 : sourceChunk .km47 83 5 =
    source_83_data.getD 5 zero := by decide +kernel

private theorem source_83_chunks (b : Fin 6) : sourceChunk .km47 83 b =
    source_83_data.getD b.val zero := by
  fin_cases b
  · exact source_83_0
  · exact source_83_1
  · exact source_83_2
  · exact source_83_3
  · exact source_83_4
  · exact source_83_5

private theorem source_83 : pack 2 (original .km47 83) = (⟨7387529071752255809937112018094369865008468009539861113700306726098202050910476768507796926033344049310470266524199331528980551849916130348087270491269160996788995404898871155913639484780355948957657777431334272421121124750641201620155768330151705759981764608, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 83 =
    (fun b => source_83_data.getD b.val zero) from funext source_83_chunks]
  decide +kernel

theorem orbit_km47_step_83 : checkStep 2 (original .km47) witness_km47 83 = true := by
  unfold checkStep
  rw [source_83]
  decide +kernel

private def source_84_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3698061950056611574024404061943750023874986034738887798905054401270955045544175086247160766994166039972982576746251878710194816172443326476079037293761053396269251778118537281970399973441207822580721798052663371477807873033239526923477569397762571158569613186028214943744, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_84_0 : sourceChunk .km47 84 0 =
    source_84_data.getD 0 zero := by decide +kernel

private theorem source_84_1 : sourceChunk .km47 84 1 =
    source_84_data.getD 1 zero := by decide +kernel

private theorem source_84_2 : sourceChunk .km47 84 2 =
    source_84_data.getD 2 zero := by decide +kernel

private theorem source_84_3 : sourceChunk .km47 84 3 =
    source_84_data.getD 3 zero := by decide +kernel

private theorem source_84_4 : sourceChunk .km47 84 4 =
    source_84_data.getD 4 zero := by decide +kernel

private theorem source_84_5 : sourceChunk .km47 84 5 =
    source_84_data.getD 5 zero := by decide +kernel

private theorem source_84_chunks (b : Fin 6) : sourceChunk .km47 84 b =
    source_84_data.getD b.val zero := by
  fin_cases b
  · exact source_84_0
  · exact source_84_1
  · exact source_84_2
  · exact source_84_3
  · exact source_84_4
  · exact source_84_5

private theorem source_84 : pack 2 (original .km47 84) = (⟨3698061950056611574024404061943750023874986034738887798905054401270955045544175086247160766994166039972982576746251878710194816172443326476079037293761053396269251778118537281970399973441207822580721798052663371477807873033239526923477569397762571158569613186028214943744, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 84 =
    (fun b => source_84_data.getD b.val zero) from funext source_84_chunks]
  decide +kernel

theorem orbit_km47_step_84 : checkStep 2 (original .km47) witness_km47 84 = true := by
  unfold checkStep
  rw [source_84]
  decide +kernel

private def source_85_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3702189018974154109203506148985276531620359776987507854287349656225988207760798429285564676025222637043147908663684722069980201256827413491513542685009818753803303558961777816401188838716832168941896382177073718738443604520298053747953453267140872807899344586447429566464, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_85_0 : sourceChunk .km47 85 0 =
    source_85_data.getD 0 zero := by decide +kernel

private theorem source_85_1 : sourceChunk .km47 85 1 =
    source_85_data.getD 1 zero := by decide +kernel

private theorem source_85_2 : sourceChunk .km47 85 2 =
    source_85_data.getD 2 zero := by decide +kernel

private theorem source_85_3 : sourceChunk .km47 85 3 =
    source_85_data.getD 3 zero := by decide +kernel

private theorem source_85_4 : sourceChunk .km47 85 4 =
    source_85_data.getD 4 zero := by decide +kernel

private theorem source_85_5 : sourceChunk .km47 85 5 =
    source_85_data.getD 5 zero := by decide +kernel

private theorem source_85_chunks (b : Fin 6) : sourceChunk .km47 85 b =
    source_85_data.getD b.val zero := by
  fin_cases b
  · exact source_85_0
  · exact source_85_1
  · exact source_85_2
  · exact source_85_3
  · exact source_85_4
  · exact source_85_5

private theorem source_85 : pack 2 (original .km47 85) = (⟨3702189018974154109203506148985276531620359776987507854287349656225988207760798429285564676025222637043147908663684722069980201256827413491513542685009818753803303558961777816401188838716832168941896382177073718738443604520298053747953453267140872807899344586447429566464, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 85 =
    (fun b => source_85_data.getD b.val zero) from funext source_85_chunks]
  decide +kernel

theorem orbit_km47_step_85 : checkStep 2 (original .km47) witness_km47 85 = true := by
  unfold checkStep
  rw [source_85]
  decide +kernel

private def source_86_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨342608695828504266654936754416440505854435584439322708945545485913257221322854719386649407519549705265898078839660449458950250528583795461782049667786860123035593590236722757873070625894383057109751029333805886245837783961214791538652250009044086682562456352693905594171308252390282493952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_86_0 : sourceChunk .km47 86 0 =
    source_86_data.getD 0 zero := by decide +kernel

private theorem source_86_1 : sourceChunk .km47 86 1 =
    source_86_data.getD 1 zero := by decide +kernel

private theorem source_86_2 : sourceChunk .km47 86 2 =
    source_86_data.getD 2 zero := by decide +kernel

private theorem source_86_3 : sourceChunk .km47 86 3 =
    source_86_data.getD 3 zero := by decide +kernel

private theorem source_86_4 : sourceChunk .km47 86 4 =
    source_86_data.getD 4 zero := by decide +kernel

private theorem source_86_5 : sourceChunk .km47 86 5 =
    source_86_data.getD 5 zero := by decide +kernel

private theorem source_86_chunks (b : Fin 6) : sourceChunk .km47 86 b =
    source_86_data.getD b.val zero := by
  fin_cases b
  · exact source_86_0
  · exact source_86_1
  · exact source_86_2
  · exact source_86_3
  · exact source_86_4
  · exact source_86_5

private theorem source_86 : pack 2 (original .km47 86) = (⟨342608695828504266654936754416440505854435584439322708945545485913257221322854719386649407519549705265898078839660449458950250528583795461782049667786860123035593590236722757873070625894383057109751029333805886245837783961214791538652250009044086682562456352693905594171308252390282493952, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 86 =
    (fun b => source_86_data.getD b.val zero) from funext source_86_chunks]
  decide +kernel

theorem orbit_km47_step_86 : checkStep 2 (original .km47) witness_km47 86 = true := by
  unfold checkStep
  rw [source_86]
  decide +kernel

private def source_87_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨342609900556387909720074884014634485290200342557000815670004765913457694396587233849380681766199514513508893513632184306969587806822272752652111304074221954586100660651418176589074794355734951889262055558432238583164783627587373765417973372070224445887745943328054124199192871296407961600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_87_0 : sourceChunk .km47 87 0 =
    source_87_data.getD 0 zero := by decide +kernel

private theorem source_87_1 : sourceChunk .km47 87 1 =
    source_87_data.getD 1 zero := by decide +kernel

private theorem source_87_2 : sourceChunk .km47 87 2 =
    source_87_data.getD 2 zero := by decide +kernel

private theorem source_87_3 : sourceChunk .km47 87 3 =
    source_87_data.getD 3 zero := by decide +kernel

private theorem source_87_4 : sourceChunk .km47 87 4 =
    source_87_data.getD 4 zero := by decide +kernel

private theorem source_87_5 : sourceChunk .km47 87 5 =
    source_87_data.getD 5 zero := by decide +kernel

private theorem source_87_chunks (b : Fin 6) : sourceChunk .km47 87 b =
    source_87_data.getD b.val zero := by
  fin_cases b
  · exact source_87_0
  · exact source_87_1
  · exact source_87_2
  · exact source_87_3
  · exact source_87_4
  · exact source_87_5

private theorem source_87 : pack 2 (original .km47 87) = (⟨342609900556387909720074884014634485290200342557000815670004765913457694396587233849380681766199514513508893513632184306969587806822272752652111304074221954586100660651418176589074794355734951889262055558432238583164783627587373765417973372070224445887745943328054124199192871296407961600, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 87 =
    (fun b => source_87_data.getD b.val zero) from funext source_87_chunks]
  decide +kernel

theorem orbit_km47_step_87 : checkStep 2 (original .km47) witness_km47 87 = true := by
  unfold checkStep
  rw [source_87]
  decide +kernel

private def source_88_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1200089640668889145659823196413534110052253374720847727369207474044881687448618215462283672843310828816164222646831731752506301632516200972410719218242836113476379355626640633413989951172201587882961803011500193723926468800501002903382073922507495597829342728826152642117949198461758157421572384159170560, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_88_0 : sourceChunk .km47 88 0 =
    source_88_data.getD 0 zero := by decide +kernel

private theorem source_88_1 : sourceChunk .km47 88 1 =
    source_88_data.getD 1 zero := by decide +kernel

private theorem source_88_2 : sourceChunk .km47 88 2 =
    source_88_data.getD 2 zero := by decide +kernel

private theorem source_88_3 : sourceChunk .km47 88 3 =
    source_88_data.getD 3 zero := by decide +kernel

private theorem source_88_4 : sourceChunk .km47 88 4 =
    source_88_data.getD 4 zero := by decide +kernel

private theorem source_88_5 : sourceChunk .km47 88 5 =
    source_88_data.getD 5 zero := by decide +kernel

private theorem source_88_chunks (b : Fin 6) : sourceChunk .km47 88 b =
    source_88_data.getD b.val zero := by
  fin_cases b
  · exact source_88_0
  · exact source_88_1
  · exact source_88_2
  · exact source_88_3
  · exact source_88_4
  · exact source_88_5

private theorem source_88 : pack 2 (original .km47 88) = (⟨1200089640668889145659823196413534110052253374720847727369207474044881687448618215462283672843310828816164222646831731752506301632516200972410719218242836113476379355626640633413989951172201587882961803011500193723926468800501002903382073922507495597829342728826152642117949198461758157421572384159170560, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 88 =
    (fun b => source_88_data.getD b.val zero) from funext source_88_chunks]
  decide +kernel

theorem orbit_km47_step_88 : checkStep 2 (original .km47) witness_km47 88 = true := by
  unfold checkStep
  rw [source_88]
  decide +kernel

private def source_89_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1200113629091136658217706654952153828370655008161971469527629675671424596177007014043350167891544759147567991040986217152790037551573241985397149816056453298537624755494900019400470971841979222840142570046815663378746493741491543501030597579334307263067686045490775334065225782305874522350201243233681408, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_89_0 : sourceChunk .km47 89 0 =
    source_89_data.getD 0 zero := by decide +kernel

private theorem source_89_1 : sourceChunk .km47 89 1 =
    source_89_data.getD 1 zero := by decide +kernel

private theorem source_89_2 : sourceChunk .km47 89 2 =
    source_89_data.getD 2 zero := by decide +kernel

private theorem source_89_3 : sourceChunk .km47 89 3 =
    source_89_data.getD 3 zero := by decide +kernel

private theorem source_89_4 : sourceChunk .km47 89 4 =
    source_89_data.getD 4 zero := by decide +kernel

private theorem source_89_5 : sourceChunk .km47 89 5 =
    source_89_data.getD 5 zero := by decide +kernel

private theorem source_89_chunks (b : Fin 6) : sourceChunk .km47 89 b =
    source_89_data.getD b.val zero := by
  fin_cases b
  · exact source_89_0
  · exact source_89_1
  · exact source_89_2
  · exact source_89_3
  · exact source_89_4
  · exact source_89_5

private theorem source_89 : pack 2 (original .km47 89) = (⟨1200113629091136658217706654952153828370655008161971469527629675671424596177007014043350167891544759147567991040986217152790037551573241985397149816056453298537624755494900019400470971841979222840142570046815663378746493741491543501030597579334307263067686045490775334065225782305874522350201243233681408, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 89 =
    (fun b => source_89_data.getD b.val zero) from funext source_89_chunks]
  decide +kernel

theorem orbit_km47_step_89 : checkStep 2 (original .km47) witness_km47 89 = true := by
  unfold checkStep
  rw [source_89]
  decide +kernel

private def source_90_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨241282288238960706375919742045477218451168091017905760619809866517480939024855822494740124626597865082940729568834123042068107756332328989873978883594053795754968613534048017239456713290434733523363606502380938408952076438827758185878076403306366894496928193947115850442750651275138247996818292499175809575564095782912, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_90_0 : sourceChunk .km47 90 0 =
    source_90_data.getD 0 zero := by decide +kernel

private theorem source_90_1 : sourceChunk .km47 90 1 =
    source_90_data.getD 1 zero := by decide +kernel

private theorem source_90_2 : sourceChunk .km47 90 2 =
    source_90_data.getD 2 zero := by decide +kernel

private theorem source_90_3 : sourceChunk .km47 90 3 =
    source_90_data.getD 3 zero := by decide +kernel

private theorem source_90_4 : sourceChunk .km47 90 4 =
    source_90_data.getD 4 zero := by decide +kernel

private theorem source_90_5 : sourceChunk .km47 90 5 =
    source_90_data.getD 5 zero := by decide +kernel

private theorem source_90_chunks (b : Fin 6) : sourceChunk .km47 90 b =
    source_90_data.getD b.val zero := by
  fin_cases b
  · exact source_90_0
  · exact source_90_1
  · exact source_90_2
  · exact source_90_3
  · exact source_90_4
  · exact source_90_5

private theorem source_90 : pack 2 (original .km47 90) = (⟨241282288238960706375919742045477218451168091017905760619809866517480939024855822494740124626597865082940729568834123042068107756332328989873978883594053795754968613534048017239456713290434733523363606502380938408952076438827758185878076403306366894496928193947115850442750651275138247996818292499175809575564095782912, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 90 =
    (fun b => source_90_data.getD b.val zero) from funext source_90_chunks]
  decide +kernel

theorem orbit_km47_step_90 : checkStep 2 (original .km47) witness_km47 90 = true := by
  unfold checkStep
  rw [source_90]
  decide +kernel

private def source_91_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨241282826072203584758604574334422511158210388568652330809991164701267717715915101793720636189294778391676792191956762061801467735098150819898771282510190514194314341949852968591559308258604214144185139367868016009940758206803392427406560459610053568280914296861976943979165515819359600896506753473711962810277536202752, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_91_0 : sourceChunk .km47 91 0 =
    source_91_data.getD 0 zero := by decide +kernel

private theorem source_91_1 : sourceChunk .km47 91 1 =
    source_91_data.getD 1 zero := by decide +kernel

private theorem source_91_2 : sourceChunk .km47 91 2 =
    source_91_data.getD 2 zero := by decide +kernel

private theorem source_91_3 : sourceChunk .km47 91 3 =
    source_91_data.getD 3 zero := by decide +kernel

private theorem source_91_4 : sourceChunk .km47 91 4 =
    source_91_data.getD 4 zero := by decide +kernel

private theorem source_91_5 : sourceChunk .km47 91 5 =
    source_91_data.getD 5 zero := by decide +kernel

private theorem source_91_chunks (b : Fin 6) : sourceChunk .km47 91 b =
    source_91_data.getD b.val zero := by
  fin_cases b
  · exact source_91_0
  · exact source_91_1
  · exact source_91_2
  · exact source_91_3
  · exact source_91_4
  · exact source_91_5

private theorem source_91 : pack 2 (original .km47 91) = (⟨241282826072203584758604574334422511158210388568652330809991164701267717715915101793720636189294778391676792191956762061801467735098150819898771282510190514194314341949852968591559308258604214144185139367868016009940758206803392427406560459610053568280914296861976943979165515819359600896506753473711962810277536202752, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 91 =
    (fun b => source_91_data.getD b.val zero) from funext source_91_chunks]
  decide +kernel

theorem orbit_km47_step_91 : checkStep 2 (original .km47) witness_km47 91 = true := by
  unfold checkStep
  rw [source_91]
  decide +kernel

private def source_92_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨29845426673720137729006127418257965668113897514232959951344760270202335619434461452538472555248412663584379951091186924429858630222209294316867489031693787929671479815055112253960771350009635549808158938977132909742422427734576996838583564134919425669730803826320516014386433374497014148309576832467041186865455654973997341212672, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_92_0 : sourceChunk .km47 92 0 =
    source_92_data.getD 0 zero := by decide +kernel

private theorem source_92_1 : sourceChunk .km47 92 1 =
    source_92_data.getD 1 zero := by decide +kernel

private theorem source_92_2 : sourceChunk .km47 92 2 =
    source_92_data.getD 2 zero := by decide +kernel

private theorem source_92_3 : sourceChunk .km47 92 3 =
    source_92_data.getD 3 zero := by decide +kernel

private theorem source_92_4 : sourceChunk .km47 92 4 =
    source_92_data.getD 4 zero := by decide +kernel

private theorem source_92_5 : sourceChunk .km47 92 5 =
    source_92_data.getD 5 zero := by decide +kernel

private theorem source_92_chunks (b : Fin 6) : sourceChunk .km47 92 b =
    source_92_data.getD b.val zero := by
  fin_cases b
  · exact source_92_0
  · exact source_92_1
  · exact source_92_2
  · exact source_92_3
  · exact source_92_4
  · exact source_92_5

private theorem source_92 : pack 2 (original .km47 92) = (⟨29845426673720137729006127418257965668113897514232959951344760270202335619434461452538472555248412663584379951091186924429858630222209294316867489031693787929671479815055112253960771350009635549808158938977132909742422427734576996838583564134919425669730803826320516014386433374497014148309576832467041186865455654973997341212672, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 92 =
    (fun b => source_92_data.getD b.val zero) from funext source_92_chunks]
  decide +kernel

theorem orbit_km47_step_92 : checkStep 2 (original .km47) witness_km47 92 = true := by
  unfold checkStep
  rw [source_92]
  decide +kernel

private def source_93_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨29884287896317798178509232952354702551252940224376055491159771710034034776535376977904166732749788557465381672510648645092882480457537635272460794474450159512892204659586470122740809994304579206351369218191143863883043280912689027565565724254887110174607923223936747606862924001109553237872246883996565532764856432556972317868032, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_93_0 : sourceChunk .km47 93 0 =
    source_93_data.getD 0 zero := by decide +kernel

private theorem source_93_1 : sourceChunk .km47 93 1 =
    source_93_data.getD 1 zero := by decide +kernel

private theorem source_93_2 : sourceChunk .km47 93 2 =
    source_93_data.getD 2 zero := by decide +kernel

private theorem source_93_3 : sourceChunk .km47 93 3 =
    source_93_data.getD 3 zero := by decide +kernel

private theorem source_93_4 : sourceChunk .km47 93 4 =
    source_93_data.getD 4 zero := by decide +kernel

private theorem source_93_5 : sourceChunk .km47 93 5 =
    source_93_data.getD 5 zero := by decide +kernel

private theorem source_93_chunks (b : Fin 6) : sourceChunk .km47 93 b =
    source_93_data.getD b.val zero := by
  fin_cases b
  · exact source_93_0
  · exact source_93_1
  · exact source_93_2
  · exact source_93_3
  · exact source_93_4
  · exact source_93_5

private theorem source_93 : pack 2 (original .km47 93) = (⟨29884287896317798178509232952354702551252940224376055491159771710034034776535376977904166732749788557465381672510648645092882480457537635272460794474450159512892204659586470122740809994304579206351369218191143863883043280912689027565565724254887110174607923223936747606862924001109553237872246883996565532764856432556972317868032, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 93 =
    (fun b => source_93_data.getD b.val zero) from funext source_93_chunks]
  decide +kernel

theorem orbit_km47_step_93 : checkStep 2 (original .km47) witness_km47 93 = true := by
  unfold checkStep
  rw [source_93]
  decide +kernel

private def source_94_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨8011570715980249591641645288805761684230271547726692973108708656775376296206779441797433180085816218791916625368490079110781241254812999335306850145744038035257548570273874771053496060967788647343818961370219058863484824580860779494126228228658149682510681708356029046184604862816062348181984436481861414171914164013571438981774598733824, 0⟩ : Row), (⟨14426872157736882106929514729675959984771776385782180635373230970094831072027546811241726211977685730316676219150344174551256689958731670294976141092759634866391181858020088111158215470780618151861631595832276799984648870512765955282475706948971147965862609214574956518552138504637724567914355994745739675632036050107689006053144302339720914927616, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_94_0 : sourceChunk .km47 94 0 =
    source_94_data.getD 0 zero := by decide +kernel

private theorem source_94_1 : sourceChunk .km47 94 1 =
    source_94_data.getD 1 zero := by decide +kernel

private theorem source_94_2 : sourceChunk .km47 94 2 =
    source_94_data.getD 2 zero := by decide +kernel

private theorem source_94_3 : sourceChunk .km47 94 3 =
    source_94_data.getD 3 zero := by decide +kernel

private theorem source_94_4 : sourceChunk .km47 94 4 =
    source_94_data.getD 4 zero := by decide +kernel

private theorem source_94_5 : sourceChunk .km47 94 5 =
    source_94_data.getD 5 zero := by decide +kernel

private theorem source_94_chunks (b : Fin 6) : sourceChunk .km47 94 b =
    source_94_data.getD b.val zero := by
  fin_cases b
  · exact source_94_0
  · exact source_94_1
  · exact source_94_2
  · exact source_94_3
  · exact source_94_4
  · exact source_94_5

private theorem source_94 : pack 2 (original .km47 94) = (⟨14426872165748452822909764321317605273577538070012452183099923943203539728802923107448505653775118910402492437942260799919746769069512911549789140428066485012135219893277636681432090241834114212829420243176095761354867929376250779863336486443097376194520758897085638226908167550822329430730418342927724112113897464279603170066715741321495513661440, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 94 =
    (fun b => source_94_data.getD b.val zero) from funext source_94_chunks]
  decide +kernel

theorem orbit_km47_step_94 : checkStep 2 (original .km47) witness_km47 94 = true := by
  unfold checkStep
  rw [source_94]
  decide +kernel

private def source_95_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2549459836729714981162408011904411273737277523632138741664815732556075301370690702367538736418419738957783246117261731841475274994864936677368757646378991659219735456140486371588579190956860742888077500596034153842780059733287252496797501960764104521190065823636851909808078703011689173910355936231561232243151351748318733471533605641519104, 0⟩ : Row), (⟨14427251357841312788111964271301149610725698068892734725104281719000214161127120516656585616174995249909581314240537615759907792962762191435054902354232133158424338652638994727410490187721288741025981607985214614584156748592711983437841487600882898711777537506823495666849606271606378105414725767463316374437886562183604912410462437036461695959040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_95_0 : sourceChunk .km47 95 0 =
    source_95_data.getD 0 zero := by decide +kernel

private theorem source_95_1 : sourceChunk .km47 95 1 =
    source_95_data.getD 1 zero := by decide +kernel

private theorem source_95_2 : sourceChunk .km47 95 2 =
    source_95_data.getD 2 zero := by decide +kernel

private theorem source_95_3 : sourceChunk .km47 95 3 =
    source_95_data.getD 3 zero := by decide +kernel

private theorem source_95_4 : sourceChunk .km47 95 4 =
    source_95_data.getD 4 zero := by decide +kernel

private theorem source_95_5 : sourceChunk .km47 95 5 =
    source_95_data.getD 5 zero := by decide +kernel

private theorem source_95_chunks (b : Fin 6) : sourceChunk .km47 95 b =
    source_95_data.getD b.val zero := by
  fin_cases b
  · exact source_95_0
  · exact source_95_1
  · exact source_95_2
  · exact source_95_3
  · exact source_95_4
  · exact source_95_5

private theorem source_95 : pack 2 (original .km47 95) = (⟨14427253907301149517826945433709161515136971806170258357243023383815946717202421887347287983713731668329320272023783733021639634438037186299991579722989779537415997872374450867896861776300479697886724496062715210618310591372771716725093984398384859475882058696889319303701516079685081117103899677819252605999118805334956660729195908570067337478144, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 95 =
    (fun b => source_95_data.getD b.val zero) from funext source_95_chunks]
  decide +kernel

theorem orbit_km47_step_95 : checkStep 2 (original .km47) witness_km47 95 = true := by
  unfold checkStep
  rw [source_95]
  decide +kernel

end Brent.Paper2.Orbit
