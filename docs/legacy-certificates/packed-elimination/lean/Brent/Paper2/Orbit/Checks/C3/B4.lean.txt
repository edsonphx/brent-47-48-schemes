import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C3

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_96_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨14278232823019472020546655272564655017654740621119341023530145891521484614106199624802115151847525847911189639205384523540545874014947239379825456633959433362760100686316529353787710087437531967564635756439405944340994033739416755277528902662516905132602846919224820777625996834652838194453060184105933544505097375675120813136713684852663663181328217045645393920, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_96_0 : sourceChunk .c3 96 0 =
    source_96_data.getD 0 zero := by decide +kernel

private theorem source_96_1 : sourceChunk .c3 96 1 =
    source_96_data.getD 1 zero := by decide +kernel

private theorem source_96_2 : sourceChunk .c3 96 2 =
    source_96_data.getD 2 zero := by decide +kernel

private theorem source_96_3 : sourceChunk .c3 96 3 =
    source_96_data.getD 3 zero := by decide +kernel

private theorem source_96_4 : sourceChunk .c3 96 4 =
    source_96_data.getD 4 zero := by decide +kernel

private theorem source_96_5 : sourceChunk .c3 96 5 =
    source_96_data.getD 5 zero := by decide +kernel

private theorem source_96_chunks (b : Fin 6) : sourceChunk .c3 96 b =
    source_96_data.getD b.val zero := by
  fin_cases b
  · exact source_96_0
  · exact source_96_1
  · exact source_96_2
  · exact source_96_3
  · exact source_96_4
  · exact source_96_5

private theorem source_96 : pack 2 (original .c3 96) = (⟨14278232823019472020546655272564655017654740621119341023530145891521484614106199624802115151847525847911189639205384523540545874014947239379825456633959433362760100686316529353787710087437531967564635756439405944340994033739416755277528902662516905132602846919224820777625996834652838194453060184105933544505097375675120813136713684852663663181328217045645393920, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 96 =
    (fun b => source_96_data.getD b.val zero) from funext source_96_chunks]
  decide +kernel

theorem orbit_c3_step_96 : checkStep 2 (original .c3) witness_c3 96 = true := by
  unfold checkStep
  rw [source_96]
  decide +kernel

private def source_97_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨14278378041118841446784949100154101439645265650388729498478869824323527421854983158270189572640765237693128817424284390186521884227620726827904362101345228850958202639730591438690375983724549465729382791206130015106042441099018698446197262505049301245714112041914433792868756895735931594749596807558866480905830546354893422412314651515908568639245089356868747264, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_97_0 : sourceChunk .c3 97 0 =
    source_97_data.getD 0 zero := by decide +kernel

private theorem source_97_1 : sourceChunk .c3 97 1 =
    source_97_data.getD 1 zero := by decide +kernel

private theorem source_97_2 : sourceChunk .c3 97 2 =
    source_97_data.getD 2 zero := by decide +kernel

private theorem source_97_3 : sourceChunk .c3 97 3 =
    source_97_data.getD 3 zero := by decide +kernel

private theorem source_97_4 : sourceChunk .c3 97 4 =
    source_97_data.getD 4 zero := by decide +kernel

private theorem source_97_5 : sourceChunk .c3 97 5 =
    source_97_data.getD 5 zero := by decide +kernel

private theorem source_97_chunks (b : Fin 6) : sourceChunk .c3 97 b =
    source_97_data.getD b.val zero := by
  fin_cases b
  · exact source_97_0
  · exact source_97_1
  · exact source_97_2
  · exact source_97_3
  · exact source_97_4
  · exact source_97_5

private theorem source_97 : pack 2 (original .c3 97) = (⟨14278378041118841446784949100154101439645265650388729498478869824323527421854983158270189572640765237693128817424284390186521884227620726827904362101345228850958202639730591438690375983724549465729382791206130015106042441099018698446197262505049301245714112041914433792868756895735931594749596807558866480905830546354893422412314651515908568639245089356868747264, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 97 =
    (fun b => source_97_data.getD b.val zero) from funext source_97_chunks]
  decide +kernel

theorem orbit_c3_step_97 : checkStep 2 (original .c3) witness_c3 97 = true := by
  unfold checkStep
  rw [source_97]
  decide +kernel

private def source_98_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨605969293614390686521094869093170599836839218583828894058238382491904756756972838557477782157397949085595253039764032612803727125744570722429893193230922385210365223533253617911153081884718491721381333223562958429050134412613348862863616141197195369107656796841084071848108340079449642746431498831408722084032428937537660847902765559625288205141797948260908260736771997827072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_98_0 : sourceChunk .c3 98 0 =
    source_98_data.getD 0 zero := by decide +kernel

private theorem source_98_1 : sourceChunk .c3 98 1 =
    source_98_data.getD 1 zero := by decide +kernel

private theorem source_98_2 : sourceChunk .c3 98 2 =
    source_98_data.getD 2 zero := by decide +kernel

private theorem source_98_3 : sourceChunk .c3 98 3 =
    source_98_data.getD 3 zero := by decide +kernel

private theorem source_98_4 : sourceChunk .c3 98 4 =
    source_98_data.getD 4 zero := by decide +kernel

private theorem source_98_5 : sourceChunk .c3 98 5 =
    source_98_data.getD 5 zero := by decide +kernel

private theorem source_98_chunks (b : Fin 6) : sourceChunk .c3 98 b =
    source_98_data.getD b.val zero := by
  fin_cases b
  · exact source_98_0
  · exact source_98_1
  · exact source_98_2
  · exact source_98_3
  · exact source_98_4
  · exact source_98_5

private theorem source_98 : pack 2 (original .c3 98) = (⟨605969293614390686521094869093170599836839218583828894058238382491904756756972838557477782157397949085595253039764032612803727125744570722429893193230922385210365223533253617911153081884718491721381333223562958429050134412613348862863616141197195369107656796841084071848108340079449642746431498831408722084032428937537660847902765559625288205141797948260908260736771997827072, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 98 =
    (fun b => source_98_data.getD b.val zero) from funext source_98_chunks]
  decide +kernel

theorem orbit_c3_step_98 : checkStep 2 (original .c3) witness_c3 98 = true := by
  unfold checkStep
  rw [source_98]
  decide +kernel

private def source_99_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨606014238987330348363187859758202748900640686032765103603131057698992208725152955103168343763464800376551570134386067051924809177190779137444059120022385959414608884974054993208132659867580018925418829486939502871564810353215340011642765610873116502755742043638757773493017947211587923959064490845546564092218018940397452949185767132601966019030140765489812186670378258530304, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_99_0 : sourceChunk .c3 99 0 =
    source_99_data.getD 0 zero := by decide +kernel

private theorem source_99_1 : sourceChunk .c3 99 1 =
    source_99_data.getD 1 zero := by decide +kernel

private theorem source_99_2 : sourceChunk .c3 99 2 =
    source_99_data.getD 2 zero := by decide +kernel

private theorem source_99_3 : sourceChunk .c3 99 3 =
    source_99_data.getD 3 zero := by decide +kernel

private theorem source_99_4 : sourceChunk .c3 99 4 =
    source_99_data.getD 4 zero := by decide +kernel

private theorem source_99_5 : sourceChunk .c3 99 5 =
    source_99_data.getD 5 zero := by decide +kernel

private theorem source_99_chunks (b : Fin 6) : sourceChunk .c3 99 b =
    source_99_data.getD b.val zero := by
  fin_cases b
  · exact source_99_0
  · exact source_99_1
  · exact source_99_2
  · exact source_99_3
  · exact source_99_4
  · exact source_99_5

private theorem source_99 : pack 2 (original .c3 99) = (⟨606014238987330348363187859758202748900640686032765103603131057698992208725152955103168343763464800376551570134386067051924809177190779137444059120022385959414608884974054993208132659867580018925418829486939502871564810353215340011642765610873116502755742043638757773493017947211587923959064490845546564092218018940397452949185767132601966019030140765489812186670378258530304, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 99 =
    (fun b => source_99_data.getD b.val zero) from funext source_99_chunks]
  decide +kernel

theorem orbit_c3_step_99 : checkStep 2 (original .c3) witness_c3 99 = true := by
  unfold checkStep
  rw [source_99]
  decide +kernel

private def source_100_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨45295321096555962960634780465131270760692535761582901774807380758474649670964499902707199439195288903876284953196772980019875931186613435510168529571240217442843118862232306076689379889109175261984521659503919205396917142472402100309319102472196248847822139104738891094206375159684103737999114522043815973247503233754840294998710219284588245546674384607096012017297189137301443619135160320, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_100_0 : sourceChunk .c3 100 0 =
    source_100_data.getD 0 zero := by decide +kernel

private theorem source_100_1 : sourceChunk .c3 100 1 =
    source_100_data.getD 1 zero := by decide +kernel

private theorem source_100_2 : sourceChunk .c3 100 2 =
    source_100_data.getD 2 zero := by decide +kernel

private theorem source_100_3 : sourceChunk .c3 100 3 =
    source_100_data.getD 3 zero := by decide +kernel

private theorem source_100_4 : sourceChunk .c3 100 4 =
    source_100_data.getD 4 zero := by decide +kernel

private theorem source_100_5 : sourceChunk .c3 100 5 =
    source_100_data.getD 5 zero := by decide +kernel

private theorem source_100_chunks (b : Fin 6) : sourceChunk .c3 100 b =
    source_100_data.getD b.val zero := by
  fin_cases b
  · exact source_100_0
  · exact source_100_1
  · exact source_100_2
  · exact source_100_3
  · exact source_100_4
  · exact source_100_5

private theorem source_100 : pack 2 (original .c3 100) = (⟨45295321096555962960634780465131270760692535761582901774807380758474649670964499902707199439195288903876284953196772980019875931186613435510168529571240217442843118862232306076689379889109175261984521659503919205396917142472402100309319102472196248847822139104738891094206375159684103737999114522043815973247503233754840294998710219284588245546674384607096012017297189137301443619135160320, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 100 =
    (fun b => source_100_data.getD b.val zero) from funext source_100_chunks]
  decide +kernel

theorem orbit_c3_step_100 : checkStep 2 (original .c3) witness_c3 100 = true := by
  unfold checkStep
  rw [source_100]
  decide +kernel

private def source_101_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨45296100997894250441872178875582177210894528254574892398289605310160499811751764730233321166998325785911940207541209648122308300516521647821173799073134248528965103057420329935685302230522217985230095569742615428698965196900936716694795258536775753747116633967796972347277304528309473194844967238658661074874809811705854745784547840372867942965240476985096037982090767124930739672943951872, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_101_0 : sourceChunk .c3 101 0 =
    source_101_data.getD 0 zero := by decide +kernel

private theorem source_101_1 : sourceChunk .c3 101 1 =
    source_101_data.getD 1 zero := by decide +kernel

private theorem source_101_2 : sourceChunk .c3 101 2 =
    source_101_data.getD 2 zero := by decide +kernel

private theorem source_101_3 : sourceChunk .c3 101 3 =
    source_101_data.getD 3 zero := by decide +kernel

private theorem source_101_4 : sourceChunk .c3 101 4 =
    source_101_data.getD 4 zero := by decide +kernel

private theorem source_101_5 : sourceChunk .c3 101 5 =
    source_101_data.getD 5 zero := by decide +kernel

private theorem source_101_chunks (b : Fin 6) : sourceChunk .c3 101 b =
    source_101_data.getD b.val zero := by
  fin_cases b
  · exact source_101_0
  · exact source_101_1
  · exact source_101_2
  · exact source_101_3
  · exact source_101_4
  · exact source_101_5

private theorem source_101 : pack 2 (original .c3 101) = (⟨45296100997894250441872178875582177210894528254574892398289605310160499811751764730233321166998325785911940207541209648122308300516521647821173799073134248528965103057420329935685302230522217985230095569742615428698965196900936716694795258536775753747116633967796972347277304528309473194844967238658661074874809811705854745784547840372867942965240476985096037982090767124930739672943951872, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 101 =
    (fun b => source_101_data.getD b.val zero) from funext source_101_chunks]
  decide +kernel

theorem orbit_c3_step_101 : checkStep 2 (original .c3) witness_c3 101 = true := by
  unfold checkStep
  rw [source_101]
  decide +kernel

private def source_102_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨336068835761637651654244435026314582732881774141995937529492722692296852754871149105257218821871685725189808517786201718037129983827083998393379777243540158266468643007787600235128832259221014445814700070157758697261380625426087296168315208622682591150929997466132920676417113358044638032673451632618338465867370517534048022835775330861484163778335320996452891178448401044129881990393857468465004796706816, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_102_0 : sourceChunk .c3 102 0 =
    source_102_data.getD 0 zero := by decide +kernel

private theorem source_102_1 : sourceChunk .c3 102 1 =
    source_102_data.getD 1 zero := by decide +kernel

private theorem source_102_2 : sourceChunk .c3 102 2 =
    source_102_data.getD 2 zero := by decide +kernel

private theorem source_102_3 : sourceChunk .c3 102 3 =
    source_102_data.getD 3 zero := by decide +kernel

private theorem source_102_4 : sourceChunk .c3 102 4 =
    source_102_data.getD 4 zero := by decide +kernel

private theorem source_102_5 : sourceChunk .c3 102 5 =
    source_102_data.getD 5 zero := by decide +kernel

private theorem source_102_chunks (b : Fin 6) : sourceChunk .c3 102 b =
    source_102_data.getD b.val zero := by
  fin_cases b
  · exact source_102_0
  · exact source_102_1
  · exact source_102_2
  · exact source_102_3
  · exact source_102_4
  · exact source_102_5

private theorem source_102 : pack 2 (original .c3 102) = (⟨336068835761637651654244435026314582732881774141995937529492722692296852754871149105257218821871685725189808517786201718037129983827083998393379777243540158266468643007787600235128832259221014445814700070157758697261380625426087296168315208622682591150929997466132920676417113358044638032673451632618338465867370517534048022835775330861484163778335320996452891178448401044129881990393857468465004796706816, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 102 =
    (fun b => source_102_data.getD b.val zero) from funext source_102_chunks]
  decide +kernel

theorem orbit_c3_step_102 : checkStep 2 (original .c3) witness_c3 102 = true := by
  unfold checkStep
  rw [source_102]
  decide +kernel

private def source_103_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨336072350695644554451018942661488812306662736535425331746905563328648151348720714616226472851057731636160653447046981486801026645421461923761470497220536608012594815256652026982855124961293490619665563281844806045073307949847378122889650060433299418604451239059469875538309990446527167018798973884063191072463094472843796135323870577485244078890525123426132694801307308250907708099148099888588283218755584, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_103_0 : sourceChunk .c3 103 0 =
    source_103_data.getD 0 zero := by decide +kernel

private theorem source_103_1 : sourceChunk .c3 103 1 =
    source_103_data.getD 1 zero := by decide +kernel

private theorem source_103_2 : sourceChunk .c3 103 2 =
    source_103_data.getD 2 zero := by decide +kernel

private theorem source_103_3 : sourceChunk .c3 103 3 =
    source_103_data.getD 3 zero := by decide +kernel

private theorem source_103_4 : sourceChunk .c3 103 4 =
    source_103_data.getD 4 zero := by decide +kernel

private theorem source_103_5 : sourceChunk .c3 103 5 =
    source_103_data.getD 5 zero := by decide +kernel

private theorem source_103_chunks (b : Fin 6) : sourceChunk .c3 103 b =
    source_103_data.getD b.val zero := by
  fin_cases b
  · exact source_103_0
  · exact source_103_1
  · exact source_103_2
  · exact source_103_3
  · exact source_103_4
  · exact source_103_5

private theorem source_103 : pack 2 (original .c3 103) = (⟨336072350695644554451018942661488812306662736535425331746905563328648151348720714616226472851057731636160653447046981486801026645421461923761470497220536608012594815256652026982855124961293490619665563281844806045073307949847378122889650060433299418604451239059469875538309990446527167018798973884063191072463094472843796135323870577485244078890525123426132694801307308250907708099148099888588283218755584, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 103 =
    (fun b => source_103_data.getD b.val zero) from funext source_103_chunks]
  decide +kernel

theorem orbit_c3_step_103 : checkStep 2 (original .c3) witness_c3 103 = true := by
  unfold checkStep
  rw [source_103]
  decide +kernel

private def source_104_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨90104188802703205399045985580654289305502893253486313901546979411798437081736729392997867294696991181902214852980339174111102972412705411005005536647752482863867292904864272863050181765357276033160188428948768450704279390352450982162093384984972267551825250992413173619166835777932616126965118851803839406160936196091893233376128767486052892722631907321481777290732903807942879605032797424959378742185306786850855190528, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_104_0 : sourceChunk .c3 104 0 =
    source_104_data.getD 0 zero := by decide +kernel

private theorem source_104_1 : sourceChunk .c3 104 1 =
    source_104_data.getD 1 zero := by decide +kernel

private theorem source_104_2 : sourceChunk .c3 104 2 =
    source_104_data.getD 2 zero := by decide +kernel

private theorem source_104_3 : sourceChunk .c3 104 3 =
    source_104_data.getD 3 zero := by decide +kernel

private theorem source_104_4 : sourceChunk .c3 104 4 =
    source_104_data.getD 4 zero := by decide +kernel

private theorem source_104_5 : sourceChunk .c3 104 5 =
    source_104_data.getD 5 zero := by decide +kernel

private theorem source_104_chunks (b : Fin 6) : sourceChunk .c3 104 b =
    source_104_data.getD b.val zero := by
  fin_cases b
  · exact source_104_0
  · exact source_104_1
  · exact source_104_2
  · exact source_104_3
  · exact source_104_4
  · exact source_104_5

private theorem source_104 : pack 2 (original .c3 104) = (⟨90104188802703205399045985580654289305502893253486313901546979411798437081736729392997867294696991181902214852980339174111102972412705411005005536647752482863867292904864272863050181765357276033160188428948768450704279390352450982162093384984972267551825250992413173619166835777932616126965118851803839406160936196091893233376128767486052892722631907321481777290732903807942879605032797424959378742185306786850855190528, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 104 =
    (fun b => source_104_data.getD b.val zero) from funext source_104_chunks]
  decide +kernel

theorem orbit_c3_step_104 : checkStep 2 (original .c3) witness_c3 104 = true := by
  unfold checkStep
  rw [source_104]
  decide +kernel

private def source_105_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨90104395744155117781071002820250469430023446796482982404485017057703414373336599062731596294394240849273328865386405940253317532901426957764055513527696796754409940158784695503780207035205912915353968236770521576427824257724369027755807488888003914887602263583756552772933744559029091872635631529701665174188753749114131395414613999627954477377693656026079486418143183766897773353459770263293356176880598963711046057984, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_105_0 : sourceChunk .c3 105 0 =
    source_105_data.getD 0 zero := by decide +kernel

private theorem source_105_1 : sourceChunk .c3 105 1 =
    source_105_data.getD 1 zero := by decide +kernel

private theorem source_105_2 : sourceChunk .c3 105 2 =
    source_105_data.getD 2 zero := by decide +kernel

private theorem source_105_3 : sourceChunk .c3 105 3 =
    source_105_data.getD 3 zero := by decide +kernel

private theorem source_105_4 : sourceChunk .c3 105 4 =
    source_105_data.getD 4 zero := by decide +kernel

private theorem source_105_5 : sourceChunk .c3 105 5 =
    source_105_data.getD 5 zero := by decide +kernel

private theorem source_105_chunks (b : Fin 6) : sourceChunk .c3 105 b =
    source_105_data.getD b.val zero := by
  fin_cases b
  · exact source_105_0
  · exact source_105_1
  · exact source_105_2
  · exact source_105_3
  · exact source_105_4
  · exact source_105_5

private theorem source_105 : pack 2 (original .c3 105) = (⟨90104395744155117781071002820250469430023446796482982404485017057703414373336599062731596294394240849273328865386405940253317532901426957764055513527696796754409940158784695503780207035205912915353968236770521576427824257724369027755807488888003914887602263583756552772933744559029091872635631529701665174188753749114131395414613999627954477377693656026079486418143183766897773353459770263293356176880598963711046057984, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 105 =
    (fun b => source_105_data.getD b.val zero) from funext source_105_chunks]
  decide +kernel

theorem orbit_c3_step_105 : checkStep 2 (original .c3) witness_c3 105 = true := by
  unfold checkStep
  rw [source_105]
  decide +kernel

private def source_106_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨505059708836224447203085135746088771677005295003994072257209755233924268898375675461663861223322001479312388600252945857123515619149434774315056753120497720123224864088033799825751663576187685698980629532594858111397499594286830801508810609550220462299705996307937617966808867787611792257362427936608800047507210532774363544255261399886149402834594828791587869762856049845242701796572783394129098211765830370918577901383743872958464, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_106_0 : sourceChunk .c3 106 0 =
    source_106_data.getD 0 zero := by decide +kernel

private theorem source_106_1 : sourceChunk .c3 106 1 =
    source_106_data.getD 1 zero := by decide +kernel

private theorem source_106_2 : sourceChunk .c3 106 2 =
    source_106_data.getD 2 zero := by decide +kernel

private theorem source_106_3 : sourceChunk .c3 106 3 =
    source_106_data.getD 3 zero := by decide +kernel

private theorem source_106_4 : sourceChunk .c3 106 4 =
    source_106_data.getD 4 zero := by decide +kernel

private theorem source_106_5 : sourceChunk .c3 106 5 =
    source_106_data.getD 5 zero := by decide +kernel

private theorem source_106_chunks (b : Fin 6) : sourceChunk .c3 106 b =
    source_106_data.getD b.val zero := by
  fin_cases b
  · exact source_106_0
  · exact source_106_1
  · exact source_106_2
  · exact source_106_3
  · exact source_106_4
  · exact source_106_5

private theorem source_106 : pack 2 (original .c3 106) = (⟨505059708836224447203085135746088771677005295003994072257209755233924268898375675461663861223322001479312388600252945857123515619149434774315056753120497720123224864088033799825751663576187685698980629532594858111397499594286830801508810609550220462299705996307937617966808867787611792257362427936608800047507210532774363544255261399886149402834594828791587869762856049845242701796572783394129098211765830370918577901383743872958464, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 106 =
    (fun b => source_106_data.getD b.val zero) from funext source_106_chunks]
  decide +kernel

theorem orbit_c3_step_106 : checkStep 2 (original .c3) witness_c3 106 = true := by
  unfold checkStep
  rw [source_106]
  decide +kernel

private def source_107_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨505425230310792559155594018452899519900312247055628088217613200686714259199302355064646221611106212308036113562897291716122616630319243130368751530579423844200856906223657720187227714920747906022543719607378076901789434769206582235852630132259736615546321335002935226136341602435151289074173299368585365843484887751520004028421274083110927906113779461321080011841457287390288149135366551100402308039392306407861610681817455900229632, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_107_0 : sourceChunk .c3 107 0 =
    source_107_data.getD 0 zero := by decide +kernel

private theorem source_107_1 : sourceChunk .c3 107 1 =
    source_107_data.getD 1 zero := by decide +kernel

private theorem source_107_2 : sourceChunk .c3 107 2 =
    source_107_data.getD 2 zero := by decide +kernel

private theorem source_107_3 : sourceChunk .c3 107 3 =
    source_107_data.getD 3 zero := by decide +kernel

private theorem source_107_4 : sourceChunk .c3 107 4 =
    source_107_data.getD 4 zero := by decide +kernel

private theorem source_107_5 : sourceChunk .c3 107 5 =
    source_107_data.getD 5 zero := by decide +kernel

private theorem source_107_chunks (b : Fin 6) : sourceChunk .c3 107 b =
    source_107_data.getD b.val zero := by
  fin_cases b
  · exact source_107_0
  · exact source_107_1
  · exact source_107_2
  · exact source_107_3
  · exact source_107_4
  · exact source_107_5

private theorem source_107 : pack 2 (original .c3 107) = (⟨505425230310792559155594018452899519900312247055628088217613200686714259199302355064646221611106212308036113562897291716122616630319243130368751530579423844200856906223657720187227714920747906022543719607378076901789434769206582235852630132259736615546321335002935226136341602435151289074173299368585365843484887751520004028421274083110927906113779461321080011841457287390288149135366551100402308039392306407861610681817455900229632, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 107 =
    (fun b => source_107_data.getD b.val zero) from funext source_107_chunks]
  decide +kernel

theorem orbit_c3_step_107 : checkStep 2 (original .c3) witness_c3 107 = true := by
  unfold checkStep
  rw [source_107]
  decide +kernel

private def source_108_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7059607353774131556221002410346965696181930109555587034224705083798064232652981515778972054849682145082710984277732653172355047123774247045512122410705831742856144115118146211559194298750508388115174740316649589753472274752582258690844665846516939705107975849695459293595564865056168867249972800246691893423622742537208294729008947538760112308936084983977118715917305272925189138948754730725407950560700364983640337424623824527333845703933401497600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_108_0 : sourceChunk .c3 108 0 =
    source_108_data.getD 0 zero := by decide +kernel

private theorem source_108_1 : sourceChunk .c3 108 1 =
    source_108_data.getD 1 zero := by decide +kernel

private theorem source_108_2 : sourceChunk .c3 108 2 =
    source_108_data.getD 2 zero := by decide +kernel

private theorem source_108_3 : sourceChunk .c3 108 3 =
    source_108_data.getD 3 zero := by decide +kernel

private theorem source_108_4 : sourceChunk .c3 108 4 =
    source_108_data.getD 4 zero := by decide +kernel

private theorem source_108_5 : sourceChunk .c3 108 5 =
    source_108_data.getD 5 zero := by decide +kernel

private theorem source_108_chunks (b : Fin 6) : sourceChunk .c3 108 b =
    source_108_data.getD b.val zero := by
  fin_cases b
  · exact source_108_0
  · exact source_108_1
  · exact source_108_2
  · exact source_108_3
  · exact source_108_4
  · exact source_108_5

private theorem source_108 : pack 2 (original .c3 108) = (⟨7059607353774131556221002410346965696181930109555587034224705083798064232652981515778972054849682145082710984277732653172355047123774247045512122410705831742856144115118146211559194298750508388115174740316649589753472274752582258690844665846516939705107975849695459293595564865056168867249972800246691893423622742537208294729008947538760112308936084983977118715917305272925189138948754730725407950560700364983640337424623824527333845703933401497600, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 108 =
    (fun b => source_108_data.getD b.val zero) from funext source_108_chunks]
  decide +kernel

theorem orbit_c3_step_108 : checkStep 2 (original .c3) witness_c3 108 = true := by
  unfold checkStep
  rw [source_108]
  decide +kernel

private def source_109_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7059720567553266076736121195721995111526246275306932651716958366628324530487342436744100050868390499285102336603228248446850169250979659794077792028241590761725562567605948801250547544436806500143036995907774421353247160685122996716067617149125902253499715510297759856923683057302544551727098528827329308667766324099994553820568483366050417333945176508641447490365011420610256453155544768613011342541690061276487068694923413554918621001398257451008, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_109_0 : sourceChunk .c3 109 0 =
    source_109_data.getD 0 zero := by decide +kernel

private theorem source_109_1 : sourceChunk .c3 109 1 =
    source_109_data.getD 1 zero := by decide +kernel

private theorem source_109_2 : sourceChunk .c3 109 2 =
    source_109_data.getD 2 zero := by decide +kernel

private theorem source_109_3 : sourceChunk .c3 109 3 =
    source_109_data.getD 3 zero := by decide +kernel

private theorem source_109_4 : sourceChunk .c3 109 4 =
    source_109_data.getD 4 zero := by decide +kernel

private theorem source_109_5 : sourceChunk .c3 109 5 =
    source_109_data.getD 5 zero := by decide +kernel

private theorem source_109_chunks (b : Fin 6) : sourceChunk .c3 109 b =
    source_109_data.getD b.val zero := by
  fin_cases b
  · exact source_109_0
  · exact source_109_1
  · exact source_109_2
  · exact source_109_3
  · exact source_109_4
  · exact source_109_5

private theorem source_109 : pack 2 (original .c3 109) = (⟨7059720567553266076736121195721995111526246275306932651716958366628324530487342436744100050868390499285102336603228248446850169250979659794077792028241590761725562567605948801250547544436806500143036995907774421353247160685122996716067617149125902253499715510297759856923683057302544551727098528827329308667766324099994553820568483366050417333945176508641447490365011420610256453155544768613011342541690061276487068694923413554918621001398257451008, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 109 =
    (fun b => source_109_data.getD b.val zero) from funext source_109_chunks]
  decide +kernel

theorem orbit_c3_step_109 : checkStep 2 (original .c3) witness_c3 109 = true := by
  unfold checkStep
  rw [source_109]
  decide +kernel

private def source_110_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨316982120933090042070539654181083134850165648398976145161331497920822048060620727053899942182303663857083659328209646138078536698771092163139684899323188479317954716605817185898317376946944591770495206156669656163672076415672245791323761093489812475142472229079146274641978973791579336518677879182332651323505772216705820443948619336438876208982523559866268677198576738111963736153761825835548640843064082019058012493304939486089712170053759768515837952, 0⟩ : Row), (⟨1689270936293181576935933469108375480959554366628928210829181430348302265216111950835140140415565664781064838928946944395619334018753528302370899874066332557922201597459982730086468378003494704615130502957814940842674311715689333216807113218767585759587321017799273871218862009909667512579072841571111645690634416506281386406500609291428971227579515091698909508397197227056363775891085333185144637992804066656961487388999388955327217250565689580067887659410784256, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_110_0 : sourceChunk .c3 110 0 =
    source_110_data.getD 0 zero := by decide +kernel

private theorem source_110_1 : sourceChunk .c3 110 1 =
    source_110_data.getD 1 zero := by decide +kernel

private theorem source_110_2 : sourceChunk .c3 110 2 =
    source_110_data.getD 2 zero := by decide +kernel

private theorem source_110_3 : sourceChunk .c3 110 3 =
    source_110_data.getD 3 zero := by decide +kernel

private theorem source_110_4 : sourceChunk .c3 110 4 =
    source_110_data.getD 4 zero := by decide +kernel

private theorem source_110_5 : sourceChunk .c3 110 5 =
    source_110_data.getD 5 zero := by decide +kernel

private theorem source_110_chunks (b : Fin 6) : sourceChunk .c3 110 b =
    source_110_data.getD b.val zero := by
  fin_cases b
  · exact source_110_0
  · exact source_110_1
  · exact source_110_2
  · exact source_110_3
  · exact source_110_4
  · exact source_110_5

private theorem source_110 : pack 2 (original .c3 110) = (⟨1689270936610163697869023511178915135140637501479093859228157575509633763136933998895760867469465606963368502786030603723828980156832065001141992037206017457245390076777937446692285563901812081562075094728310146999343967879361409632479359010091346853077133492941746100298008284551646486370652178089789524872967067829787158623206429735377590564018391300681433068263465904254940514003049069338906463828352707500025569408057401448632156736655401750121647427926622208, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 110 =
    (fun b => source_110_data.getD b.val zero) from funext source_110_chunks]
  decide +kernel

theorem orbit_c3_step_110 : checkStep 2 (original .c3) witness_c3 110 = true := by
  unfold checkStep
  rw [source_110]
  decide +kernel

private def source_111_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1689297595281163881873160145923390923869604356466534278600260772695652179935260065396067540831092646099141728069057734963040558596165574951794390468322856732247146848091868795261451612900710881588311499414622699145801567030724363904983998431942873279873568444497776565627129306411631214133255589385442180164624058267574221280394760323455240998104308542385231397727086418427527658816625459740648679415152223718013241005837997853653734106926237373205683802283704320, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_111_0 : sourceChunk .c3 111 0 =
    source_111_data.getD 0 zero := by decide +kernel

private theorem source_111_1 : sourceChunk .c3 111 1 =
    source_111_data.getD 1 zero := by decide +kernel

private theorem source_111_2 : sourceChunk .c3 111 2 =
    source_111_data.getD 2 zero := by decide +kernel

private theorem source_111_3 : sourceChunk .c3 111 3 =
    source_111_data.getD 3 zero := by decide +kernel

private theorem source_111_4 : sourceChunk .c3 111 4 =
    source_111_data.getD 4 zero := by decide +kernel

private theorem source_111_5 : sourceChunk .c3 111 5 =
    source_111_data.getD 5 zero := by decide +kernel

private theorem source_111_chunks (b : Fin 6) : sourceChunk .c3 111 b =
    source_111_data.getD b.val zero := by
  fin_cases b
  · exact source_111_0
  · exact source_111_1
  · exact source_111_2
  · exact source_111_3
  · exact source_111_4
  · exact source_111_5

private theorem source_111 : pack 2 (original .c3 111) = (⟨1689297595281163881873160145923390923869604356466534278600260772695652179935260065396067540831092646099141728069057734963040558596165574951794390468322856732247146848091868795261451612900710881588311499414622699145801567030724363904983998431942873279873568444497776565627129306411631214133255589385442180164624058267574221280394760323455240998104308542385231397727086418427527658816625459740648679415152223718013241005837997853653734106926237373205683802283704320, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 111 =
    (fun b => source_111_data.getD b.val zero) from funext source_111_chunks]
  decide +kernel

theorem orbit_c3_step_111 : checkStep 2 (original .c3) witness_c3 111 = true := by
  unfold checkStep
  rw [source_111]
  decide +kernel

private def source_112_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨565241184570525479966277211880655164274112154850567131707074953525760001172975892141591128793418220247817860530347195908080615011773058047631226366945844750803970179704824049722140564931512289557576137715175540906402026684837926837723118482914532024706533100778501041142843038851189229037214944579244457705637203256417037520496798251157494005131813154570570967256874079036593131117850245200148338030461883782315923750948177722499155554644402809070130376237707910580276306116608, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_112_0 : sourceChunk .c3 112 0 =
    source_112_data.getD 0 zero := by decide +kernel

private theorem source_112_1 : sourceChunk .c3 112 1 =
    source_112_data.getD 1 zero := by decide +kernel

private theorem source_112_2 : sourceChunk .c3 112 2 =
    source_112_data.getD 2 zero := by decide +kernel

private theorem source_112_3 : sourceChunk .c3 112 3 =
    source_112_data.getD 3 zero := by decide +kernel

private theorem source_112_4 : sourceChunk .c3 112 4 =
    source_112_data.getD 4 zero := by decide +kernel

private theorem source_112_5 : sourceChunk .c3 112 5 =
    source_112_data.getD 5 zero := by decide +kernel

private theorem source_112_chunks (b : Fin 6) : sourceChunk .c3 112 b =
    source_112_data.getD b.val zero := by
  fin_cases b
  · exact source_112_0
  · exact source_112_1
  · exact source_112_2
  · exact source_112_3
  · exact source_112_4
  · exact source_112_5

private theorem source_112 : pack 2 (original .c3 112) = (⟨565241184570525479966277211880655164274112154850567131707074953525760001172975892141591128793418220247817860530347195908080615011773058047631226366945844750803970179704824049722140564931512289557576137715175540906402026684837926837723118482914532024706533100778501041142843038851189229037214944579244457705637203256417037520496798251157494005131813154570570967256874079036593131117850245200148338030461883782315923750948177722499155554644402809070130376237707910580276306116608, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 112 =
    (fun b => source_112_data.getD b.val zero) from funext source_112_chunks]
  decide +kernel

theorem orbit_c3_step_112 : checkStep 2 (original .c3) witness_c3 112 = true := by
  unfold checkStep
  rw [source_112]
  decide +kernel

private def source_113_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨565251420519433503237645878782711059092345952908207305016315925893726751219126707433376732355244138945664727974133332102613264960327337708575826276473973324163262178895868491031829094017418318380139112357071504339763568859041775676883327177630915958508605521255237047400487555456042529019365632954259380204440855110021813681027521397245691812034511167140018198272260970241759134084499005940835259694894563645688498314139154928773122152661654028521193291614182767926914901344256, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_113_0 : sourceChunk .c3 113 0 =
    source_113_data.getD 0 zero := by decide +kernel

private theorem source_113_1 : sourceChunk .c3 113 1 =
    source_113_data.getD 1 zero := by decide +kernel

private theorem source_113_2 : sourceChunk .c3 113 2 =
    source_113_data.getD 2 zero := by decide +kernel

private theorem source_113_3 : sourceChunk .c3 113 3 =
    source_113_data.getD 3 zero := by decide +kernel

private theorem source_113_4 : sourceChunk .c3 113 4 =
    source_113_data.getD 4 zero := by decide +kernel

private theorem source_113_5 : sourceChunk .c3 113 5 =
    source_113_data.getD 5 zero := by decide +kernel

private theorem source_113_chunks (b : Fin 6) : sourceChunk .c3 113 b =
    source_113_data.getD b.val zero := by
  fin_cases b
  · exact source_113_0
  · exact source_113_1
  · exact source_113_2
  · exact source_113_3
  · exact source_113_4
  · exact source_113_5

private theorem source_113 : pack 2 (original .c3 113) = (⟨565251420519433503237645878782711059092345952908207305016315925893726751219126707433376732355244138945664727974133332102613264960327337708575826276473973324163262178895868491031829094017418318380139112357071504339763568859041775676883327177630915958508605521255237047400487555456042529019365632954259380204440855110021813681027521397245691812034511167140018198272260970241759134084499005940835259694894563645688498314139154928773122152661654028521193291614182767926914901344256, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 113 =
    (fun b => source_113_data.getD b.val zero) from funext source_113_chunks]
  decide +kernel

theorem orbit_c3_step_113 : checkStep 2 (original .c3) witness_c3 113 = true := by
  unfold checkStep
  rw [source_113]
  decide +kernel

private def source_114_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨108376270835601922009986670240190779244011485397143919426499088209978366358639727814893682852269764296754891572188214090352800676494728705087067762417048100874057620230206806287923447514051518392774927417090628258926334172303529595051551695142572871265805004095524901425129055941472171042792526342194284557646129396197214547473849169245726346754258276531048570971887669448417971083167639466878413277814228258683943266092843370373100819639628242540837052728373758764856787431115205984678576128, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_114_0 : sourceChunk .c3 114 0 =
    source_114_data.getD 0 zero := by decide +kernel

private theorem source_114_1 : sourceChunk .c3 114 1 =
    source_114_data.getD 1 zero := by decide +kernel

private theorem source_114_2 : sourceChunk .c3 114 2 =
    source_114_data.getD 2 zero := by decide +kernel

private theorem source_114_3 : sourceChunk .c3 114 3 =
    source_114_data.getD 3 zero := by decide +kernel

private theorem source_114_4 : sourceChunk .c3 114 4 =
    source_114_data.getD 4 zero := by decide +kernel

private theorem source_114_5 : sourceChunk .c3 114 5 =
    source_114_data.getD 5 zero := by decide +kernel

private theorem source_114_chunks (b : Fin 6) : sourceChunk .c3 114 b =
    source_114_data.getD b.val zero := by
  fin_cases b
  · exact source_114_0
  · exact source_114_1
  · exact source_114_2
  · exact source_114_3
  · exact source_114_4
  · exact source_114_5

private theorem source_114 : pack 2 (original .c3 114) = (⟨108376270835601922009986670240190779244011485397143919426499088209978366358639727814893682852269764296754891572188214090352800676494728705087067762417048100874057620230206806287923447514051518392774927417090628258926334172303529595051551695142572871265805004095524901425129055941472171042792526342194284557646129396197214547473849169245726346754258276531048570971887669448417971083167639466878413277814228258683943266092843370373100819639628242540837052728373758764856787431115205984678576128, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 114 =
    (fun b => source_114_data.getD b.val zero) from funext source_114_chunks]
  decide +kernel

theorem orbit_c3_step_114 : checkStep 2 (original .c3) witness_c3 114 = true := by
  unfold checkStep
  rw [source_114]
  decide +kernel

private def source_115_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨108379156978128134747154948247384587387454749683813453913473447601624135149626353311270967879161705706374788870633026830878745128165835511264990269434538809823500824487996430165349799644526626590798171900427348266761830899207294325646776660528662537273041575880179252277578069976682864262481090499631185055391766743589760178335250868928079140625870305895408145778214764693982023513708910128227807544809519083998977667251232103532496598165188382600156985303740182396132014480609835004314255360, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_115_0 : sourceChunk .c3 115 0 =
    source_115_data.getD 0 zero := by decide +kernel

private theorem source_115_1 : sourceChunk .c3 115 1 =
    source_115_data.getD 1 zero := by decide +kernel

private theorem source_115_2 : sourceChunk .c3 115 2 =
    source_115_data.getD 2 zero := by decide +kernel

private theorem source_115_3 : sourceChunk .c3 115 3 =
    source_115_data.getD 3 zero := by decide +kernel

private theorem source_115_4 : sourceChunk .c3 115 4 =
    source_115_data.getD 4 zero := by decide +kernel

private theorem source_115_5 : sourceChunk .c3 115 5 =
    source_115_data.getD 5 zero := by decide +kernel

private theorem source_115_chunks (b : Fin 6) : sourceChunk .c3 115 b =
    source_115_data.getD b.val zero := by
  fin_cases b
  · exact source_115_0
  · exact source_115_1
  · exact source_115_2
  · exact source_115_3
  · exact source_115_4
  · exact source_115_5

private theorem source_115 : pack 2 (original .c3 115) = (⟨108379156978128134747154948247384587387454749683813453913473447601624135149626353311270967879161705706374788870633026830878745128165835511264990269434538809823500824487996430165349799644526626590798171900427348266761830899207294325646776660528662537273041575880179252277578069976682864262481090499631185055391766743589760178335250868928079140625870305895408145778214764693982023513708910128227807544809519083998977667251232103532496598165188382600156985303740182396132014480609835004314255360, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 115 =
    (fun b => source_115_data.getD b.val zero) from funext source_115_chunks]
  decide +kernel

theorem orbit_c3_step_115 : checkStep 2 (original .c3) witness_c3 115 = true := by
  unfold checkStep
  rw [source_115]
  decide +kernel

private def source_116_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨26882443142651510072058402086322800565514886998716946712623896006370547417098524595501752871336412843508220298881741598128132497880860179833021380093200383521616346178492730856223339422673572547385433479805748115924357163174934327720796250094265709484130219976693794560671084535944768785338526040969088261798348308862396994937575899615417704314170303297829895843370562850192627274596642956150729358362317037657296909694452469590126202571369067509234519680991633732096098590672514731808783808351138249441280, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_116_0 : sourceChunk .c3 116 0 =
    source_116_data.getD 0 zero := by decide +kernel

private theorem source_116_1 : sourceChunk .c3 116 1 =
    source_116_data.getD 1 zero := by decide +kernel

private theorem source_116_2 : sourceChunk .c3 116 2 =
    source_116_data.getD 2 zero := by decide +kernel

private theorem source_116_3 : sourceChunk .c3 116 3 =
    source_116_data.getD 3 zero := by decide +kernel

private theorem source_116_4 : sourceChunk .c3 116 4 =
    source_116_data.getD 4 zero := by decide +kernel

private theorem source_116_5 : sourceChunk .c3 116 5 =
    source_116_data.getD 5 zero := by decide +kernel

private theorem source_116_chunks (b : Fin 6) : sourceChunk .c3 116 b =
    source_116_data.getD b.val zero := by
  fin_cases b
  · exact source_116_0
  · exact source_116_1
  · exact source_116_2
  · exact source_116_3
  · exact source_116_4
  · exact source_116_5

private theorem source_116 : pack 2 (original .c3 116) = (⟨26882443142651510072058402086322800565514886998716946712623896006370547417098524595501752871336412843508220298881741598128132497880860179833021380093200383521616346178492730856223339422673572547385433479805748115924357163174934327720796250094265709484130219976693794560671084535944768785338526040969088261798348308862396994937575899615417704314170303297829895843370562850192627274596642956150729358362317037657296909694452469590126202571369067509234519680991633732096098590672514731808783808351138249441280, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 116 =
    (fun b => source_116_data.getD b.val zero) from funext source_116_chunks]
  decide +kernel

theorem orbit_c3_step_116 : checkStep 2 (original .c3) witness_c3 116 = true := by
  unfold checkStep
  rw [source_116]
  decide +kernel

private def source_117_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨26882906455299147515346971056887953296537403212768711100122227802816073853876628063792222748930853444137995273351875046825515677504497994360748170571898025698495057865025928889685423879386758688371772318895652631544064278978805540663905484519202344715746719546389625589280338420578608869470491030058896364162331370984276583808019699378075832557792765658901922001148346353264927829100199901582231987704119470055195309611864351692130531058286737991673883070265264486436437364327762560165237734039782573473792, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_117_0 : sourceChunk .c3 117 0 =
    source_117_data.getD 0 zero := by decide +kernel

private theorem source_117_1 : sourceChunk .c3 117 1 =
    source_117_data.getD 1 zero := by decide +kernel

private theorem source_117_2 : sourceChunk .c3 117 2 =
    source_117_data.getD 2 zero := by decide +kernel

private theorem source_117_3 : sourceChunk .c3 117 3 =
    source_117_data.getD 3 zero := by decide +kernel

private theorem source_117_4 : sourceChunk .c3 117 4 =
    source_117_data.getD 4 zero := by decide +kernel

private theorem source_117_5 : sourceChunk .c3 117 5 =
    source_117_data.getD 5 zero := by decide +kernel

private theorem source_117_chunks (b : Fin 6) : sourceChunk .c3 117 b =
    source_117_data.getD b.val zero := by
  fin_cases b
  · exact source_117_0
  · exact source_117_1
  · exact source_117_2
  · exact source_117_3
  · exact source_117_4
  · exact source_117_5

private theorem source_117 : pack 2 (original .c3 117) = (⟨26882906455299147515346971056887953296537403212768711100122227802816073853876628063792222748930853444137995273351875046825515677504497994360748170571898025698495057865025928889685423879386758688371772318895652631544064278978805540663905484519202344715746719546389625589280338420578608869470491030058896364162331370984276583808019699378075832557792765658901922001148346353264927829100199901582231987704119470055195309611864351692130531058286737991673883070265264486436437364327762560165237734039782573473792, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 117 =
    (fun b => source_117_data.getD b.val zero) from funext source_117_chunks]
  decide +kernel

theorem orbit_c3_step_117 : checkStep 2 (original .c3) witness_c3 117 = true := by
  unfold checkStep
  rw [source_117]
  decide +kernel

private def source_118_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨5042027510321447597425158709653594339509898762670911222168040997431539470597633569011745630585209168723571122307451934740503649591198663281701748934875144836201542023849427216458323698036186888648940765597125483404233335650083027702184689876980154858835761027264509414784396286067304466184718655276551694820633658555209545697703404104784987113805094956265103986901189932977649511205586352669982000410457405126259166770733627430415140960666781391246757109479380792223642151656231081402022291596734689567616537580005228544, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_118_0 : sourceChunk .c3 118 0 =
    source_118_data.getD 0 zero := by decide +kernel

private theorem source_118_1 : sourceChunk .c3 118 1 =
    source_118_data.getD 1 zero := by decide +kernel

private theorem source_118_2 : sourceChunk .c3 118 2 =
    source_118_data.getD 2 zero := by decide +kernel

private theorem source_118_3 : sourceChunk .c3 118 3 =
    source_118_data.getD 3 zero := by decide +kernel

private theorem source_118_4 : sourceChunk .c3 118 4 =
    source_118_data.getD 4 zero := by decide +kernel

private theorem source_118_5 : sourceChunk .c3 118 5 =
    source_118_data.getD 5 zero := by decide +kernel

private theorem source_118_chunks (b : Fin 6) : sourceChunk .c3 118 b =
    source_118_data.getD b.val zero := by
  fin_cases b
  · exact source_118_0
  · exact source_118_1
  · exact source_118_2
  · exact source_118_3
  · exact source_118_4
  · exact source_118_5

private theorem source_118 : pack 2 (original .c3 118) = (⟨5042027510321447597425158709653594339509898762670911222168040997431539470597633569011745630585209168723571122307451934740503649591198663281701748934875144836201542023849427216458323698036186888648940765597125483404233335650083027702184689876980154858835761027264509414784396286067304466184718655276551694820633658555209545697703404104784987113805094956265103986901189932977649511205586352669982000410457405126259166770733627430415140960666781391246757109479380792223642151656231081402022291596734689567616537580005228544, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 118 =
    (fun b => source_118_data.getD b.val zero) from funext source_118_chunks]
  decide +kernel

theorem orbit_c3_step_118 : checkStep 2 (original .c3) witness_c3 118 = true := by
  unfold checkStep
  rw [source_118]
  decide +kernel

private def source_119_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨5042157878967656950953541028453196354595485955424946699856927881466619235320831221143914126004950790767045801987611041768796047825691366822895778085347583080517597534445862529306235065481799086472199731665010728121544008370125310329252608293513059032664891249796067660926225331956101062493859913911553642807090849077183418891606162926194155785099858762870270520049919381415154888152592591655928945671800369309798684892491262787093178750652197777380616983804093834380919839785226018914134676836026603747278149770924785664, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_119_0 : sourceChunk .c3 119 0 =
    source_119_data.getD 0 zero := by decide +kernel

private theorem source_119_1 : sourceChunk .c3 119 1 =
    source_119_data.getD 1 zero := by decide +kernel

private theorem source_119_2 : sourceChunk .c3 119 2 =
    source_119_data.getD 2 zero := by decide +kernel

private theorem source_119_3 : sourceChunk .c3 119 3 =
    source_119_data.getD 3 zero := by decide +kernel

private theorem source_119_4 : sourceChunk .c3 119 4 =
    source_119_data.getD 4 zero := by decide +kernel

private theorem source_119_5 : sourceChunk .c3 119 5 =
    source_119_data.getD 5 zero := by decide +kernel

private theorem source_119_chunks (b : Fin 6) : sourceChunk .c3 119 b =
    source_119_data.getD b.val zero := by
  fin_cases b
  · exact source_119_0
  · exact source_119_1
  · exact source_119_2
  · exact source_119_3
  · exact source_119_4
  · exact source_119_5

private theorem source_119 : pack 2 (original .c3 119) = (⟨5042157878967656950953541028453196354595485955424946699856927881466619235320831221143914126004950790767045801987611041768796047825691366822895778085347583080517597534445862529306235065481799086472199731665010728121544008370125310329252608293513059032664891249796067660926225331956101062493859913911553642807090849077183418891606162926194155785099858762870270520049919381415154888152592591655928945671800369309798684892491262787093178750652197777380616983804093834380919839785226018914134676836026603747278149770924785664, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 119 =
    (fun b => source_119_data.getD b.val zero) from funext source_119_chunks]
  decide +kernel

theorem orbit_c3_step_119 : checkStep 2 (original .c3) witness_c3 119 = true := by
  unfold checkStep
  rw [source_119]
  decide +kernel

end Brent.Paper2.Orbit
