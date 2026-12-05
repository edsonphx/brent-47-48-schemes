import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C5

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_72_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨9248174740074794933676192776457692996621664219642658712700749716446447355285613401715124319806516630124203725269721137070403665868494633801673902629403286341575222155356984445105128603648, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_72_0 : sourceChunk .c5 72 0 =
    source_72_data.getD 0 zero := by decide +kernel

private theorem source_72_1 : sourceChunk .c5 72 1 =
    source_72_data.getD 1 zero := by decide +kernel

private theorem source_72_2 : sourceChunk .c5 72 2 =
    source_72_data.getD 2 zero := by decide +kernel

private theorem source_72_3 : sourceChunk .c5 72 3 =
    source_72_data.getD 3 zero := by decide +kernel

private theorem source_72_4 : sourceChunk .c5 72 4 =
    source_72_data.getD 4 zero := by decide +kernel

private theorem source_72_5 : sourceChunk .c5 72 5 =
    source_72_data.getD 5 zero := by decide +kernel

private theorem source_72_chunks (b : Fin 6) : sourceChunk .c5 72 b =
    source_72_data.getD b.val zero := by
  fin_cases b
  · exact source_72_0
  · exact source_72_1
  · exact source_72_2
  · exact source_72_3
  · exact source_72_4
  · exact source_72_5

private theorem source_72 : pack 2 (original .c5 72) = (⟨9248174740074794933676192776457692996621664219642658712700749716446447355285613401715124319806516630124203725269721137070403665868494633801673902629403286341575222155356984445105128603648, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 72 =
    (fun b => source_72_data.getD b.val zero) from funext source_72_chunks]
  decide +kernel

theorem orbit_c5_step_72 : checkStep 2 (original .c5) witness_c5 72 = true := by
  unfold checkStep
  rw [source_72]
  decide +kernel

private def source_73_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨9248915549126955507157234270807998351677117056654479879311523684043068118656896811331809412141254659690975019843468149473233358911524370561108998048906546880625495729399705255527600619520, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_73_0 : sourceChunk .c5 73 0 =
    source_73_data.getD 0 zero := by decide +kernel

private theorem source_73_1 : sourceChunk .c5 73 1 =
    source_73_data.getD 1 zero := by decide +kernel

private theorem source_73_2 : sourceChunk .c5 73 2 =
    source_73_data.getD 2 zero := by decide +kernel

private theorem source_73_3 : sourceChunk .c5 73 3 =
    source_73_data.getD 3 zero := by decide +kernel

private theorem source_73_4 : sourceChunk .c5 73 4 =
    source_73_data.getD 4 zero := by decide +kernel

private theorem source_73_5 : sourceChunk .c5 73 5 =
    source_73_data.getD 5 zero := by decide +kernel

private theorem source_73_chunks (b : Fin 6) : sourceChunk .c5 73 b =
    source_73_data.getD b.val zero := by
  fin_cases b
  · exact source_73_0
  · exact source_73_1
  · exact source_73_2
  · exact source_73_3
  · exact source_73_4
  · exact source_73_5

private theorem source_73 : pack 2 (original .c5 73) = (⟨9248915549126955507157234270807998351677117056654479879311523684043068118656896811331809412141254659690975019843468149473233358911524370561108998048906546880625495729399705255527600619520, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 73 =
    (fun b => source_73_data.getD b.val zero) from funext source_73_chunks]
  decide +kernel

theorem orbit_c5_step_73 : checkStep 2 (original .c5) witness_c5 73 = true := by
  unfold checkStep
  rw [source_73]
  decide +kernel

private def source_74_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨76545051746843009239896862594717695405426634591330829500711805207204976496740141209634080553677506445517116244840382789615256661428113293209165326216499105714733276255451181081489383185408024129830912, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_74_0 : sourceChunk .c5 74 0 =
    source_74_data.getD 0 zero := by decide +kernel

private theorem source_74_1 : sourceChunk .c5 74 1 =
    source_74_data.getD 1 zero := by decide +kernel

private theorem source_74_2 : sourceChunk .c5 74 2 =
    source_74_data.getD 2 zero := by decide +kernel

private theorem source_74_3 : sourceChunk .c5 74 3 =
    source_74_data.getD 3 zero := by decide +kernel

private theorem source_74_4 : sourceChunk .c5 74 4 =
    source_74_data.getD 4 zero := by decide +kernel

private theorem source_74_5 : sourceChunk .c5 74 5 =
    source_74_data.getD 5 zero := by decide +kernel

private theorem source_74_chunks (b : Fin 6) : sourceChunk .c5 74 b =
    source_74_data.getD b.val zero := by
  fin_cases b
  · exact source_74_0
  · exact source_74_1
  · exact source_74_2
  · exact source_74_3
  · exact source_74_4
  · exact source_74_5

private theorem source_74 : pack 2 (original .c5 74) = (⟨76545051746843009239896862594717695405426634591330829500711805207204976496740141209634080553677506445517116244840382789615256661428113293209165326216499105714733276255451181081489383185408024129830912, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 74 =
    (fun b => source_74_data.getD b.val zero) from funext source_74_chunks]
  decide +kernel

theorem orbit_c5_step_74 : checkStep 2 (original .c5) witness_c5 74 = true := by
  unfold checkStep
  rw [source_74]
  decide +kernel

private def source_75_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨76635629862602629018985845701788586704332976869021061304573906687437860033590691459879486399681868300708439600227025837611742610725569006961871831621005092552847743932861901224823593525485468641132544, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_75_0 : sourceChunk .c5 75 0 =
    source_75_data.getD 0 zero := by decide +kernel

private theorem source_75_1 : sourceChunk .c5 75 1 =
    source_75_data.getD 1 zero := by decide +kernel

private theorem source_75_2 : sourceChunk .c5 75 2 =
    source_75_data.getD 2 zero := by decide +kernel

private theorem source_75_3 : sourceChunk .c5 75 3 =
    source_75_data.getD 3 zero := by decide +kernel

private theorem source_75_4 : sourceChunk .c5 75 4 =
    source_75_data.getD 4 zero := by decide +kernel

private theorem source_75_5 : sourceChunk .c5 75 5 =
    source_75_data.getD 5 zero := by decide +kernel

private theorem source_75_chunks (b : Fin 6) : sourceChunk .c5 75 b =
    source_75_data.getD b.val zero := by
  fin_cases b
  · exact source_75_0
  · exact source_75_1
  · exact source_75_2
  · exact source_75_3
  · exact source_75_4
  · exact source_75_5

private theorem source_75 : pack 2 (original .c5 75) = (⟨76635629862602629018985845701788586704332976869021061304573906687437860033590691459879486399681868300708439600227025837611742610725569006961871831621005092552847743932861901224823593525485468641132544, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 75 =
    (fun b => source_75_data.getD b.val zero) from funext source_75_chunks]
  decide +kernel

theorem orbit_c5_step_75 : checkStep 2 (original .c5) witness_c5 75 = true := by
  unfold checkStep
  rw [source_75]
  decide +kernel

private def source_76_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨336648723859132783373631965805849378079977235529400846208654210782837898166163928745652969902724719917957909718034235065794982562173346297142758429449852534480565822190309006030849236643454542989772048072886452224, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_76_0 : sourceChunk .c5 76 0 =
    source_76_data.getD 0 zero := by decide +kernel

private theorem source_76_1 : sourceChunk .c5 76 1 =
    source_76_data.getD 1 zero := by decide +kernel

private theorem source_76_2 : sourceChunk .c5 76 2 =
    source_76_data.getD 2 zero := by decide +kernel

private theorem source_76_3 : sourceChunk .c5 76 3 =
    source_76_data.getD 3 zero := by decide +kernel

private theorem source_76_4 : sourceChunk .c5 76 4 =
    source_76_data.getD 4 zero := by decide +kernel

private theorem source_76_5 : sourceChunk .c5 76 5 =
    source_76_data.getD 5 zero := by decide +kernel

private theorem source_76_chunks (b : Fin 6) : sourceChunk .c5 76 b =
    source_76_data.getD b.val zero := by
  fin_cases b
  · exact source_76_0
  · exact source_76_1
  · exact source_76_2
  · exact source_76_3
  · exact source_76_4
  · exact source_76_5

private theorem source_76 : pack 2 (original .c5 76) = (⟨336648723859132783373631965805849378079977235529400846208654210782837898166163928745652969902724719917957909718034235065794982562173346297142758429449852534480565822190309006030849236643454542989772048072886452224, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 76 =
    (fun b => source_76_data.getD b.val zero) from funext source_76_chunks]
  decide +kernel

theorem orbit_c5_step_76 : checkStep 2 (original .c5) witness_c5 76 = true := by
  unfold checkStep
  rw [source_76]
  decide +kernel

private def source_77_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨336653834550562260296926517533510734720871698884396821513612144086343260933757603358265003699242494460998811357350929545173979034551070267361140231078332339124526849350336790655944402051235212814266353358406156288, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_77_0 : sourceChunk .c5 77 0 =
    source_77_data.getD 0 zero := by decide +kernel

private theorem source_77_1 : sourceChunk .c5 77 1 =
    source_77_data.getD 1 zero := by decide +kernel

private theorem source_77_2 : sourceChunk .c5 77 2 =
    source_77_data.getD 2 zero := by decide +kernel

private theorem source_77_3 : sourceChunk .c5 77 3 =
    source_77_data.getD 3 zero := by decide +kernel

private theorem source_77_4 : sourceChunk .c5 77 4 =
    source_77_data.getD 4 zero := by decide +kernel

private theorem source_77_5 : sourceChunk .c5 77 5 =
    source_77_data.getD 5 zero := by decide +kernel

private theorem source_77_chunks (b : Fin 6) : sourceChunk .c5 77 b =
    source_77_data.getD b.val zero := by
  fin_cases b
  · exact source_77_0
  · exact source_77_1
  · exact source_77_2
  · exact source_77_3
  · exact source_77_4
  · exact source_77_5

private theorem source_77 : pack 2 (original .c5 77) = (⟨336653834550562260296926517533510734720871698884396821513612144086343260933757603358265003699242494460998811357350929545173979034551070267361140231078332339124526849350336790655944402051235212814266353358406156288, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 77 =
    (fun b => source_77_data.getD b.val zero) from funext source_77_chunks]
  decide +kernel

theorem orbit_c5_step_77 : checkStep 2 (original .c5) witness_c5 77 = true := by
  unfold checkStep
  rw [source_77]
  decide +kernel

private def source_78_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨219125833108515751403894914224815343271919117597733343555902718572877149399589246102071404557223627577460606251007473859483754566186751397592397853709783974445864584223487003980682669874980714354315297612060816840566243328, 0⟩ : Row), (⟨12129047596099288555851402253613301212944422008724192274523844047078523067862319424459987568973800608988185396071336509423215469094646987433158494336259227650034804500162889887111447543996862850197367181200909912116350366045437952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_78_0 : sourceChunk .c5 78 0 =
    source_78_data.getD 0 zero := by decide +kernel

private theorem source_78_1 : sourceChunk .c5 78 1 =
    source_78_data.getD 1 zero := by decide +kernel

private theorem source_78_2 : sourceChunk .c5 78 2 =
    source_78_data.getD 2 zero := by decide +kernel

private theorem source_78_3 : sourceChunk .c5 78 3 =
    source_78_data.getD 3 zero := by decide +kernel

private theorem source_78_4 : sourceChunk .c5 78 4 =
    source_78_data.getD 4 zero := by decide +kernel

private theorem source_78_5 : sourceChunk .c5 78 5 =
    source_78_data.getD 5 zero := by decide +kernel

private theorem source_78_chunks (b : Fin 6) : sourceChunk .c5 78 b =
    source_78_data.getD b.val zero := by
  fin_cases b
  · exact source_78_0
  · exact source_78_1
  · exact source_78_2
  · exact source_78_3
  · exact source_78_4
  · exact source_78_5

private theorem source_78 : pack 2 (original .c5 78) = (⟨12129047815225121664367153657508215437759765280643309872257187602981241640739468824049233671045205166211812973531942760430689328578401553619909891928657081359818778946027474110598451524679532725178081535516207524177167206611681280, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 78 =
    (fun b => source_78_data.getD b.val zero) from funext source_78_chunks]
  decide +kernel

theorem orbit_c5_step_78 : checkStep 2 (original .c5) witness_c5 78 = true := by
  unfold checkStep
  rw [source_78]
  decide +kernel

private def source_79_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨6154452692603662221191107474864127232181779418007674743713228963183132819933410004402868400494692598838592903420644265694608288312121021987109080689226079284235613984458844757615313109281378593667160678718289499392896334299136, 0⟩ : Row), (⟨12129047596099288555851402253613301212944422008724192274523844047078523067862319424459987568973800608988185396071336509423215469094646987433158494336259227650034804500162889887111447543996862850197367181200909912116350366045437952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_79_0 : sourceChunk .c5 79 0 =
    source_79_data.getD 0 zero := by decide +kernel

private theorem source_79_1 : sourceChunk .c5 79 1 =
    source_79_data.getD 1 zero := by decide +kernel

private theorem source_79_2 : sourceChunk .c5 79 2 =
    source_79_data.getD 2 zero := by decide +kernel

private theorem source_79_3 : sourceChunk .c5 79 3 =
    source_79_data.getD 3 zero := by decide +kernel

private theorem source_79_4 : sourceChunk .c5 79 4 =
    source_79_data.getD 4 zero := by decide +kernel

private theorem source_79_5 : sourceChunk .c5 79 5 =
    source_79_data.getD 5 zero := by decide +kernel

private theorem source_79_chunks (b : Fin 6) : sourceChunk .c5 79 b =
    source_79_data.getD b.val zero := by
  fin_cases b
  · exact source_79_0
  · exact source_79_1
  · exact source_79_2
  · exact source_79_3
  · exact source_79_4
  · exact source_79_5

private theorem source_79 : pack 2 (original .c5 79) = (⟨12135202048791892218072593361088165340176603788142199949267557276041706200682252834464390437374295301587023988974757153688910077382959108455145603416948453729319040114147348731869062857106144228791034341879628201615743262379737088, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 79 =
    (fun b => source_79_data.getD b.val zero) from funext source_79_chunks]
  decide +kernel

theorem orbit_c5_step_79 : checkStep 2 (original .c5) witness_c5 79 = true := by
  unfold checkStep
  rw [source_79]
  decide +kernel

private def source_80_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3640735893145149514205440703361397742172059099301226636617936841008953125183086961186447525042306731493686709496033450227815328922002992897384462990073560351507288625459360951332643965842036411106386084170361198038226850935819205940419793780736, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_80_0 : sourceChunk .c5 80 0 =
    source_80_data.getD 0 zero := by decide +kernel

private theorem source_80_1 : sourceChunk .c5 80 1 =
    source_80_data.getD 1 zero := by decide +kernel

private theorem source_80_2 : sourceChunk .c5 80 2 =
    source_80_data.getD 2 zero := by decide +kernel

private theorem source_80_3 : sourceChunk .c5 80 3 =
    source_80_data.getD 3 zero := by decide +kernel

private theorem source_80_4 : sourceChunk .c5 80 4 =
    source_80_data.getD 4 zero := by decide +kernel

private theorem source_80_5 : sourceChunk .c5 80 5 =
    source_80_data.getD 5 zero := by decide +kernel

private theorem source_80_chunks (b : Fin 6) : sourceChunk .c5 80 b =
    source_80_data.getD b.val zero := by
  fin_cases b
  · exact source_80_0
  · exact source_80_1
  · exact source_80_2
  · exact source_80_3
  · exact source_80_4
  · exact source_80_5

private theorem source_80 : pack 2 (original .c5 80) = (⟨3640735893145149514205440703361397742172059099301226636617936841008953125183086961186447525042306731493686709496033450227815328922002992897384462990073560351507288625459360951332643965842036411106386084170361198038226850935819205940419793780736, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 80 =
    (fun b => source_80_data.getD b.val zero) from funext source_80_chunks]
  decide +kernel

theorem orbit_c5_step_80 : checkStep 2 (original .c5) witness_c5 80 = true := by
  unfold checkStep
  rw [source_80]
  decide +kernel

private def source_81_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3642466780339158125311885064651893763430689939562171985789135408074325980430729258829033320247054355660589052528604018983871323610463319431271384674670934170755483058994832192079846082971985158737804223041982776437266095862019483521095552729088, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_81_0 : sourceChunk .c5 81 0 =
    source_81_data.getD 0 zero := by decide +kernel

private theorem source_81_1 : sourceChunk .c5 81 1 =
    source_81_data.getD 1 zero := by decide +kernel

private theorem source_81_2 : sourceChunk .c5 81 2 =
    source_81_data.getD 2 zero := by decide +kernel

private theorem source_81_3 : sourceChunk .c5 81 3 =
    source_81_data.getD 3 zero := by decide +kernel

private theorem source_81_4 : sourceChunk .c5 81 4 =
    source_81_data.getD 4 zero := by decide +kernel

private theorem source_81_5 : sourceChunk .c5 81 5 =
    source_81_data.getD 5 zero := by decide +kernel

private theorem source_81_chunks (b : Fin 6) : sourceChunk .c5 81 b =
    source_81_data.getD b.val zero := by
  fin_cases b
  · exact source_81_0
  · exact source_81_1
  · exact source_81_2
  · exact source_81_3
  · exact source_81_4
  · exact source_81_5

private theorem source_81 : pack 2 (original .c5 81) = (⟨3642466780339158125311885064651893763430689939562171985789135408074325980430729258829033320247054355660589052528604018983871323610463319431271384674670934170755483058994832192079846082971985158737804223041982776437266095862019483521095552729088, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 81 =
    (fun b => source_81_data.getD b.val zero) from funext source_81_chunks]
  decide +kernel

theorem orbit_c5_step_81 : checkStep 2 (original .c5) witness_c5 81 = true := by
  unfold checkStep
  rw [source_81]
  decide +kernel

private def source_82_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨37261682900566676396379841288755143505573417636088548143942229332631430019777708846247654133445586640319451008446481901963141094412908055942958388311720136057176156861660900785954544779419714712891321649694228759065669981120920814256643631105310643979615731712, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_82_0 : sourceChunk .c5 82 0 =
    source_82_data.getD 0 zero := by decide +kernel

private theorem source_82_1 : sourceChunk .c5 82 1 =
    source_82_data.getD 1 zero := by decide +kernel

private theorem source_82_2 : sourceChunk .c5 82 2 =
    source_82_data.getD 2 zero := by decide +kernel

private theorem source_82_3 : sourceChunk .c5 82 3 =
    source_82_data.getD 3 zero := by decide +kernel

private theorem source_82_4 : sourceChunk .c5 82 4 =
    source_82_data.getD 4 zero := by decide +kernel

private theorem source_82_5 : sourceChunk .c5 82 5 =
    source_82_data.getD 5 zero := by decide +kernel

private theorem source_82_chunks (b : Fin 6) : sourceChunk .c5 82 b =
    source_82_data.getD b.val zero := by
  fin_cases b
  · exact source_82_0
  · exact source_82_1
  · exact source_82_2
  · exact source_82_3
  · exact source_82_4
  · exact source_82_5

private theorem source_82 : pack 2 (original .c5 82) = (⟨37261682900566676396379841288755143505573417636088548143942229332631430019777708846247654133445586640319451008446481901963141094412908055942958388311720136057176156861660900785954544779419714712891321649694228759065669981120920814256643631105310643979615731712, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 82 =
    (fun b => source_82_data.getD b.val zero) from funext source_82_chunks]
  decide +kernel

theorem orbit_c5_step_82 : checkStep 2 (original .c5) witness_c5 82 = true := by
  unfold checkStep
  rw [source_82]
  decide +kernel

private def source_83_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨37261690232124331545994416763445006137664244427449801504103631688213754894802287144813448460496601777101449845634523747408586828495120962679722006158807175926099557499845120059644318837888423906315706301848772316587263409101752649242011500407691432373564473344, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_83_0 : sourceChunk .c5 83 0 =
    source_83_data.getD 0 zero := by decide +kernel

private theorem source_83_1 : sourceChunk .c5 83 1 =
    source_83_data.getD 1 zero := by decide +kernel

private theorem source_83_2 : sourceChunk .c5 83 2 =
    source_83_data.getD 2 zero := by decide +kernel

private theorem source_83_3 : sourceChunk .c5 83 3 =
    source_83_data.getD 3 zero := by decide +kernel

private theorem source_83_4 : sourceChunk .c5 83 4 =
    source_83_data.getD 4 zero := by decide +kernel

private theorem source_83_5 : sourceChunk .c5 83 5 =
    source_83_data.getD 5 zero := by decide +kernel

private theorem source_83_chunks (b : Fin 6) : sourceChunk .c5 83 b =
    source_83_data.getD b.val zero := by
  fin_cases b
  · exact source_83_0
  · exact source_83_1
  · exact source_83_2
  · exact source_83_3
  · exact source_83_4
  · exact source_83_5

private theorem source_83 : pack 2 (original .c5 83) = (⟨37261690232124331545994416763445006137664244427449801504103631688213754894802287144813448460496601777101449845634523747408586828495120962679722006158807175926099557499845120059644318837888423906315706301848772316587263409101752649242011500407691432373564473344, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 83 =
    (fun b => source_83_data.getD b.val zero) from funext source_83_chunks]
  decide +kernel

theorem orbit_c5_step_83 : checkStep 2 (original .c5) witness_c5 83 = true := by
  unfold checkStep
  rw [source_83]
  decide +kernel

private def source_84_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨9232475226197735662950016537336124345388912700510721277356333228934433206365438498555561175459230988014808852924203461205133501386411281430423396056892335116735733296304457201210996107261628475520171739162718244497009486421227920754286897156576779569074011575029586043338752, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_84_0 : sourceChunk .c5 84 0 =
    source_84_data.getD 0 zero := by decide +kernel

private theorem source_84_1 : sourceChunk .c5 84 1 =
    source_84_data.getD 1 zero := by decide +kernel

private theorem source_84_2 : sourceChunk .c5 84 2 =
    source_84_data.getD 2 zero := by decide +kernel

private theorem source_84_3 : sourceChunk .c5 84 3 =
    source_84_data.getD 3 zero := by decide +kernel

private theorem source_84_4 : sourceChunk .c5 84 4 =
    source_84_data.getD 4 zero := by decide +kernel

private theorem source_84_5 : sourceChunk .c5 84 5 =
    source_84_data.getD 5 zero := by decide +kernel

private theorem source_84_chunks (b : Fin 6) : sourceChunk .c5 84 b =
    source_84_data.getD b.val zero := by
  fin_cases b
  · exact source_84_0
  · exact source_84_1
  · exact source_84_2
  · exact source_84_3
  · exact source_84_4
  · exact source_84_5

private theorem source_84 : pack 2 (original .c5 84) = (⟨9232475226197735662950016537336124345388912700510721277356333228934433206365438498555561175459230988014808852924203461205133501386411281430423396056892335116735733296304457201210996107261628475520171739162718244497009486421227920754286897156576779569074011575029586043338752, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 84 =
    (fun b => source_84_data.getD b.val zero) from funext source_84_chunks]
  decide +kernel

theorem orbit_c5_step_84 : checkStep 2 (original .c5) witness_c5 84 = true := by
  unfold checkStep
  rw [source_84]
  decide +kernel

private def source_85_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨9232616102518886072393462821223035198253715276787695012146850790668032609501750300114310722742243718177475712768355766607284504886422122587730180393965799366791414465288194372735286987532413561181577316012491012161861262435313489699236026897924184125140806537257879404019712, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_85_0 : sourceChunk .c5 85 0 =
    source_85_data.getD 0 zero := by decide +kernel

private theorem source_85_1 : sourceChunk .c5 85 1 =
    source_85_data.getD 1 zero := by decide +kernel

private theorem source_85_2 : sourceChunk .c5 85 2 =
    source_85_data.getD 2 zero := by decide +kernel

private theorem source_85_3 : sourceChunk .c5 85 3 =
    source_85_data.getD 3 zero := by decide +kernel

private theorem source_85_4 : sourceChunk .c5 85 4 =
    source_85_data.getD 4 zero := by decide +kernel

private theorem source_85_5 : sourceChunk .c5 85 5 =
    source_85_data.getD 5 zero := by decide +kernel

private theorem source_85_chunks (b : Fin 6) : sourceChunk .c5 85 b =
    source_85_data.getD b.val zero := by
  fin_cases b
  · exact source_85_0
  · exact source_85_1
  · exact source_85_2
  · exact source_85_3
  · exact source_85_4
  · exact source_85_5

private theorem source_85 : pack 2 (original .c5 85) = (⟨9232616102518886072393462821223035198253715276787695012146850790668032609501750300114310722742243718177475712768355766607284504886422122587730180393965799366791414465288194372735286987532413561181577316012491012161861262435313489699236026897924184125140806537257879404019712, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 85 =
    (fun b => source_85_data.getD b.val zero) from funext source_85_chunks]
  decide +kernel

theorem orbit_c5_step_85 : checkStep 2 (original .c5) witness_c5 85 = true := by
  unfold checkStep
  rw [source_85]
  decide +kernel

private def source_86_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨6796262079925266522372489879884411763855136508347288534684242064536500836526711577619000959931868272194590335264270898994390803821383836289980393886029872577553163951124467249541442771035761291392116680214842617973293783953154579779027424828542818826326664465338830768302010753000818081792, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_86_0 : sourceChunk .c5 86 0 =
    source_86_data.getD 0 zero := by decide +kernel

private theorem source_86_1 : sourceChunk .c5 86 1 =
    source_86_data.getD 1 zero := by decide +kernel

private theorem source_86_2 : sourceChunk .c5 86 2 =
    source_86_data.getD 2 zero := by decide +kernel

private theorem source_86_3 : sourceChunk .c5 86 3 =
    source_86_data.getD 3 zero := by decide +kernel

private theorem source_86_4 : sourceChunk .c5 86 4 =
    source_86_data.getD 4 zero := by decide +kernel

private theorem source_86_5 : sourceChunk .c5 86 5 =
    source_86_data.getD 5 zero := by decide +kernel

private theorem source_86_chunks (b : Fin 6) : sourceChunk .c5 86 b =
    source_86_data.getD b.val zero := by
  fin_cases b
  · exact source_86_0
  · exact source_86_1
  · exact source_86_2
  · exact source_86_3
  · exact source_86_4
  · exact source_86_5

private theorem source_86 : pack 2 (original .c5 86) = (⟨6796262079925266522372489879884411763855136508347288534684242064536500836526711577619000959931868272194590335264270898994390803821383836289980393886029872577553163951124467249541442771035761291392116680214842617973293783953154579779027424828542818826326664465338830768302010753000818081792, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 86 =
    (fun b => source_86_data.getD b.val zero) from funext source_86_chunks]
  decide +kernel

theorem orbit_c5_step_86 : checkStep 2 (original .c5) witness_c5 86 = true := by
  unfold checkStep
  rw [source_86]
  decide +kernel

private def source_87_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨6796281832488190898535239572886024411982951699442349070385541544730244864207837866747071523965545612203249502108905540659471979145525466639705040498165549005600261270953740492489331434895413416807953977212799757434145479891422600897259468875911423826757904732414958334190649387315416268800, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_87_0 : sourceChunk .c5 87 0 =
    source_87_data.getD 0 zero := by decide +kernel

private theorem source_87_1 : sourceChunk .c5 87 1 =
    source_87_data.getD 1 zero := by decide +kernel

private theorem source_87_2 : sourceChunk .c5 87 2 =
    source_87_data.getD 2 zero := by decide +kernel

private theorem source_87_3 : sourceChunk .c5 87 3 =
    source_87_data.getD 3 zero := by decide +kernel

private theorem source_87_4 : sourceChunk .c5 87 4 =
    source_87_data.getD 4 zero := by decide +kernel

private theorem source_87_5 : sourceChunk .c5 87 5 =
    source_87_data.getD 5 zero := by decide +kernel

private theorem source_87_chunks (b : Fin 6) : sourceChunk .c5 87 b =
    source_87_data.getD b.val zero := by
  fin_cases b
  · exact source_87_0
  · exact source_87_1
  · exact source_87_2
  · exact source_87_3
  · exact source_87_4
  · exact source_87_5

private theorem source_87 : pack 2 (original .c5 87) = (⟨6796281832488190898535239572886024411982951699442349070385541544730244864207837866747071523965545612203249502108905540659471979145525466639705040498165549005600261270953740492489331434895413416807953977212799757434145479891422600897259468875911423826757904732414958334190649387315416268800, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 87 =
    (fun b => source_87_data.getD b.val zero) from funext source_87_chunks]
  decide +kernel

theorem orbit_c5_step_87 : checkStep 2 (original .c5) witness_c5 87 = true := by
  unfold checkStep
  rw [source_87]
  decide +kernel

private def source_88_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1912726575916503231827811763069233322681501956007967296419546556260994341370468671923006394506571719635432333835170040604490822208585078070431287329925771790604706128721023656932095633297433318063651780384390494475593561255577215556195017627519725692641433008266141342598677856272595932662465875115245568, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_88_0 : sourceChunk .c5 88 0 =
    source_88_data.getD 0 zero := by decide +kernel

private theorem source_88_1 : sourceChunk .c5 88 1 =
    source_88_data.getD 1 zero := by decide +kernel

private theorem source_88_2 : sourceChunk .c5 88 2 =
    source_88_data.getD 2 zero := by decide +kernel

private theorem source_88_3 : sourceChunk .c5 88 3 =
    source_88_data.getD 3 zero := by decide +kernel

private theorem source_88_4 : sourceChunk .c5 88 4 =
    source_88_data.getD 4 zero := by decide +kernel

private theorem source_88_5 : sourceChunk .c5 88 5 =
    source_88_data.getD 5 zero := by decide +kernel

private theorem source_88_chunks (b : Fin 6) : sourceChunk .c5 88 b =
    source_88_data.getD b.val zero := by
  fin_cases b
  · exact source_88_0
  · exact source_88_1
  · exact source_88_2
  · exact source_88_3
  · exact source_88_4
  · exact source_88_5

private theorem source_88 : pack 2 (original .c5 88) = (⟨1912726575916503231827811763069233322681501956007967296419546556260994341370468671923006394506571719635432333835170040604490822208585078070431287329925771790604706128721023656932095633297433318063651780384390494475593561255577215556195017627519725692641433008266141342598677856272595932662465875115245568, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 88 =
    (fun b => source_88_data.getD b.val zero) from funext source_88_chunks]
  decide +kernel

theorem orbit_c5_step_88 : checkStep 2 (original .c5) witness_c5 88 = true := by
  unfold checkStep
  rw [source_88]
  decide +kernel

private def source_89_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1912747590198877972762006285491140969017134621338499461954558578180796909220308932330887475551568985295907475483292758541711094534798087712755763374342830179627753433646198135609627461728564948302074425599702969651603210248382740457260773894832835421927365415317552051798645716110509898135040230898532352, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_89_0 : sourceChunk .c5 89 0 =
    source_89_data.getD 0 zero := by decide +kernel

private theorem source_89_1 : sourceChunk .c5 89 1 =
    source_89_data.getD 1 zero := by decide +kernel

private theorem source_89_2 : sourceChunk .c5 89 2 =
    source_89_data.getD 2 zero := by decide +kernel

private theorem source_89_3 : sourceChunk .c5 89 3 =
    source_89_data.getD 3 zero := by decide +kernel

private theorem source_89_4 : sourceChunk .c5 89 4 =
    source_89_data.getD 4 zero := by decide +kernel

private theorem source_89_5 : sourceChunk .c5 89 5 =
    source_89_data.getD 5 zero := by decide +kernel

private theorem source_89_chunks (b : Fin 6) : sourceChunk .c5 89 b =
    source_89_data.getD b.val zero := by
  fin_cases b
  · exact source_89_0
  · exact source_89_1
  · exact source_89_2
  · exact source_89_3
  · exact source_89_4
  · exact source_89_5

private theorem source_89 : pack 2 (original .c5 89) = (⟨1912747590198877972762006285491140969017134621338499461954558578180796909220308932330887475551568985295907475483292758541711094534798087712755763374342830179627753433646198135609627461728564948302074425599702969651603210248382740457260773894832835421927365415317552051798645716110509898135040230898532352, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 89 =
    (fun b => source_89_data.getD b.val zero) from funext source_89_chunks]
  decide +kernel

theorem orbit_c5_step_89 : checkStep 2 (original .c5) witness_c5 89 = true := by
  unfold checkStep
  rw [source_89]
  decide +kernel

private def source_90_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨193025830644225968194853315629886585433416211107068074556476663130451944850642234114266248707902139291708655504660097669342114972173702779672559145676903988483872417428870153625871983217924386739576237541017746816218195202319149995939717806584012841606528406477705969506201589365391903479248610815970399190451941801984, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_90_0 : sourceChunk .c5 90 0 =
    source_90_data.getD 0 zero := by decide +kernel

private theorem source_90_1 : sourceChunk .c5 90 1 =
    source_90_data.getD 1 zero := by decide +kernel

private theorem source_90_2 : sourceChunk .c5 90 2 =
    source_90_data.getD 2 zero := by decide +kernel

private theorem source_90_3 : sourceChunk .c5 90 3 =
    source_90_data.getD 3 zero := by decide +kernel

private theorem source_90_4 : sourceChunk .c5 90 4 =
    source_90_data.getD 4 zero := by decide +kernel

private theorem source_90_5 : sourceChunk .c5 90 5 =
    source_90_data.getD 5 zero := by decide +kernel

private theorem source_90_chunks (b : Fin 6) : sourceChunk .c5 90 b =
    source_90_data.getD b.val zero := by
  fin_cases b
  · exact source_90_0
  · exact source_90_1
  · exact source_90_2
  · exact source_90_3
  · exact source_90_4
  · exact source_90_5

private theorem source_90 : pack 2 (original .c5 90) = (⟨193025830644225968194853315629886585433416211107068074556476663130451944850642234114266248707902139291708655504660097669342114972173702779672559145676903988483872417428870153625871983217924386739576237541017746816218195202319149995939717806584012841606528406477705969506201589365391903479248610815970399190451941801984, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 90 =
    (fun b => source_90_data.getD b.val zero) from funext source_90_chunks]
  decide +kernel

theorem orbit_c5_step_90 : checkStep 2 (original .c5) witness_c5 90 = true := by
  unfold checkStep
  rw [source_90]
  decide +kernel

private def source_91_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨193028891673804150714475666841926417216924476747151927977123734046193868895802889458271378260376349754186581233759973239360127509871513393617637235334591361675577267566341911724705174124085903791187893218491566800761030050475059614464041009522067753306850980826295117693055375339463642804765694261508240500967742636032, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_91_0 : sourceChunk .c5 91 0 =
    source_91_data.getD 0 zero := by decide +kernel

private theorem source_91_1 : sourceChunk .c5 91 1 =
    source_91_data.getD 1 zero := by decide +kernel

private theorem source_91_2 : sourceChunk .c5 91 2 =
    source_91_data.getD 2 zero := by decide +kernel

private theorem source_91_3 : sourceChunk .c5 91 3 =
    source_91_data.getD 3 zero := by decide +kernel

private theorem source_91_4 : sourceChunk .c5 91 4 =
    source_91_data.getD 4 zero := by decide +kernel

private theorem source_91_5 : sourceChunk .c5 91 5 =
    source_91_data.getD 5 zero := by decide +kernel

private theorem source_91_chunks (b : Fin 6) : sourceChunk .c5 91 b =
    source_91_data.getD b.val zero := by
  fin_cases b
  · exact source_91_0
  · exact source_91_1
  · exact source_91_2
  · exact source_91_3
  · exact source_91_4
  · exact source_91_5

private theorem source_91 : pack 2 (original .c5 91) = (⟨193028891673804150714475666841926417216924476747151927977123734046193868895802889458271378260376349754186581233759973239360127509871513393617637235334591361675577267566341911724705174124085903791187893218491566800761030050475059614464041009522067753306850980826295117693055375339463642804765694261508240500967742636032, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 91 =
    (fun b => source_91_data.getD b.val zero) from funext source_91_chunks]
  decide +kernel

theorem orbit_c5_step_91 : checkStep 2 (original .c5) witness_c5 91 = true := by
  unfold checkStep
  rw [source_91]
  decide +kernel

private def source_92_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨20825475506864357466135055663867373646567930710937514664020365614812844208981580817640788839571615905078851406767102905636803477960768163327543938884458832704656165360395652318944671712562920744919824402212417498581395731006066905007761847443474073202504057017143121116591727673572119969352406568844046195651625668653607874256175104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_92_0 : sourceChunk .c5 92 0 =
    source_92_data.getD 0 zero := by decide +kernel

private theorem source_92_1 : sourceChunk .c5 92 1 =
    source_92_data.getD 1 zero := by decide +kernel

private theorem source_92_2 : sourceChunk .c5 92 2 =
    source_92_data.getD 2 zero := by decide +kernel

private theorem source_92_3 : sourceChunk .c5 92 3 =
    source_92_data.getD 3 zero := by decide +kernel

private theorem source_92_4 : sourceChunk .c5 92 4 =
    source_92_data.getD 4 zero := by decide +kernel

private theorem source_92_5 : sourceChunk .c5 92 5 =
    source_92_data.getD 5 zero := by decide +kernel

private theorem source_92_chunks (b : Fin 6) : sourceChunk .c5 92 b =
    source_92_data.getD b.val zero := by
  fin_cases b
  · exact source_92_0
  · exact source_92_1
  · exact source_92_2
  · exact source_92_3
  · exact source_92_4
  · exact source_92_5

private theorem source_92 : pack 2 (original .c5 92) = (⟨20825475506864357466135055663867373646567930710937514664020365614812844208981580817640788839571615905078851406767102905636803477960768163327543938884458832704656165360395652318944671712562920744919824402212417498581395731006066905007761847443474073202504057017143121116591727673572119969352406568844046195651625668653607874256175104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 92 =
    (fun b => source_92_data.getD b.val zero) from funext source_92_chunks]
  decide +kernel

theorem orbit_c5_step_92 : checkStep 2 (original .c5) witness_c5 92 = true := by
  unfold checkStep
  rw [source_92]
  decide +kernel

private def source_93_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨20827153408894134239454284203260714301111039844966768791922661929764556729782203276066814010404976837501096226693405725487748155013338045468855074121356003930607257869748066036794985557948920963802467258558986557733467543262979027996190097856660945007153650061210980038768893420558441816766491985237447401753173098094049805509591040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_93_0 : sourceChunk .c5 93 0 =
    source_93_data.getD 0 zero := by decide +kernel

private theorem source_93_1 : sourceChunk .c5 93 1 =
    source_93_data.getD 1 zero := by decide +kernel

private theorem source_93_2 : sourceChunk .c5 93 2 =
    source_93_data.getD 2 zero := by decide +kernel

private theorem source_93_3 : sourceChunk .c5 93 3 =
    source_93_data.getD 3 zero := by decide +kernel

private theorem source_93_4 : sourceChunk .c5 93 4 =
    source_93_data.getD 4 zero := by decide +kernel

private theorem source_93_5 : sourceChunk .c5 93 5 =
    source_93_data.getD 5 zero := by decide +kernel

private theorem source_93_chunks (b : Fin 6) : sourceChunk .c5 93 b =
    source_93_data.getD b.val zero := by
  fin_cases b
  · exact source_93_0
  · exact source_93_1
  · exact source_93_2
  · exact source_93_3
  · exact source_93_4
  · exact source_93_5

private theorem source_93 : pack 2 (original .c5 93) = (⟨20827153408894134239454284203260714301111039844966768791922661929764556729782203276066814010404976837501096226693405725487748155013338045468855074121356003930607257869748066036794985557948920963802467258558986557733467543262979027996190097856660945007153650061210980038768893420558441816766491985237447401753173098094049805509591040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 93 =
    (fun b => source_93_data.getD b.val zero) from funext source_93_chunks]
  decide +kernel

theorem orbit_c5_step_93 : checkStep 2 (original .c5) witness_c5 93 = true := by
  unfold checkStep
  rw [source_93]
  decide +kernel

private def source_94_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨10709912241848597544382060542327146695932828284287419425857127891869860673748646128791707549767497375815582988773849584922398534316329877583656726757331439734632486804011950648804152720390967462595035764331716450216811310637609028143189575930671484818634071033739830495767614139528416680729388916824710571028426920643142375027719515668480, 0⟩ : Row), (⟨8245793778561569392638155610892690897093288858178039837790315889610360875407048947367327209925651898396578527431039107012538923336920003583451037164430552174540612094574887317156552501868269976290479653052687192744849127983292860310907763663768835476865313781156519531889854525748554531117716152793987079097658285885825872119143165558300631629824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_94_0 : sourceChunk .c5 94 0 =
    source_94_data.getD 0 zero := by decide +kernel

private theorem source_94_1 : sourceChunk .c5 94 1 =
    source_94_data.getD 1 zero := by decide +kernel

private theorem source_94_2 : sourceChunk .c5 94 2 =
    source_94_data.getD 2 zero := by decide +kernel

private theorem source_94_3 : sourceChunk .c5 94 3 =
    source_94_data.getD 3 zero := by decide +kernel

private theorem source_94_4 : sourceChunk .c5 94 4 =
    source_94_data.getD 4 zero := by decide +kernel

private theorem source_94_5 : sourceChunk .c5 94 5 =
    source_94_data.getD 5 zero := by decide +kernel

private theorem source_94_chunks (b : Fin 6) : sourceChunk .c5 94 b =
    source_94_data.getD b.val zero := by
  fin_cases b
  · exact source_94_0
  · exact source_94_1
  · exact source_94_2
  · exact source_94_3
  · exact source_94_4
  · exact source_94_5

private theorem source_94 : pack 2 (original .c5 94) = (⟨8245793789271481634486753155274751439420435554110868122077735315467488767276909621115973338717359448164075903246622095786388508259318537899780914748087278931872051829207374121168503150672422696681447115647722957076565578200104170948516791806958411407536798599790590565629685021516168670646132833523375995922368856914252792762285540586020147298304, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 94 =
    (fun b => source_94_data.getD b.val zero) from funext source_94_chunks]
  decide +kernel

theorem orbit_c5_step_94 : checkStep 2 (original .c5) witness_c5 94 = true := by
  unfold checkStep
  rw [source_94]
  decide +kernel

private def source_95_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1937019764219224790156913349826815269431674543094809323276061115238135424505105785039023844429637343565690064089092712460562220107830342950403078435237669640524491743212883500201378603185100899624461117771288519120771442031994784019913185847284459301015915933042524356055300020165305741071555348198281159693120580099281272358260169649422336, 0⟩ : Row), (⟨8246267778692107744116217537924177929535690962066232449954129325742089736781516079135901465172288797887709896293780908523352802091958155008549488741271175039582058087848520587471895898044108212745917168243859460994233975583225395505114989478658523909258974146467193467261689234459371452993178368690957952604971425980720755065790833929226607919104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_95_0 : sourceChunk .c5 95 0 =
    source_95_data.getD 0 zero := by decide +kernel

private theorem source_95_1 : sourceChunk .c5 95 1 =
    source_95_data.getD 1 zero := by decide +kernel

private theorem source_95_2 : sourceChunk .c5 95 2 =
    source_95_data.getD 2 zero := by decide +kernel

private theorem source_95_3 : sourceChunk .c5 95 3 =
    source_95_data.getD 3 zero := by decide +kernel

private theorem source_95_4 : sourceChunk .c5 95 4 =
    source_95_data.getD 4 zero := by decide +kernel

private theorem source_95_5 : sourceChunk .c5 95 5 =
    source_95_data.getD 5 zero := by decide +kernel

private theorem source_95_chunks (b : Fin 6) : sourceChunk .c5 95 b =
    source_95_data.getD b.val zero := by
  fin_cases b
  · exact source_95_0
  · exact source_95_1
  · exact source_95_2
  · exact source_95_3
  · exact source_95_4
  · exact source_95_5

private theorem source_95 : pack 2 (original .c5 95) = (⟨8246269715711871963341007694837527756350960393740775544763452601803204974916940584241686504196133227525053461983844997616065262654178262838892439144349610277251698612340263800355396099422711397846816792704977232282753096354667427499899009391844371193718275162383126509786045289759391618298919440246306150886131119101300854347063192189396257341440, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 95 =
    (fun b => source_95_data.getD b.val zero) from funext source_95_chunks]
  decide +kernel

theorem orbit_c5_step_95 : checkStep 2 (original .c5) witness_c5 95 = true := by
  unfold checkStep
  rw [source_95]
  decide +kernel

end Brent.Paper2.Orbit
