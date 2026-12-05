import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.Gamma47B

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_72_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3442836469655193095797823431244162353284653174767431119340559687419649175211515103853679787191583713436450784185726977422092681467275995460939529313506557193324274605817882984938070867968, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_72_0 : sourceChunk .gamma47B 72 0 =
    source_72_data.getD 0 zero := by decide +kernel

private theorem source_72_1 : sourceChunk .gamma47B 72 1 =
    source_72_data.getD 1 zero := by decide +kernel

private theorem source_72_2 : sourceChunk .gamma47B 72 2 =
    source_72_data.getD 2 zero := by decide +kernel

private theorem source_72_3 : sourceChunk .gamma47B 72 3 =
    source_72_data.getD 3 zero := by decide +kernel

private theorem source_72_4 : sourceChunk .gamma47B 72 4 =
    source_72_data.getD 4 zero := by decide +kernel

private theorem source_72_5 : sourceChunk .gamma47B 72 5 =
    source_72_data.getD 5 zero := by decide +kernel

private theorem source_72_chunks (b : Fin 6) : sourceChunk .gamma47B 72 b =
    source_72_data.getD b.val zero := by
  fin_cases b
  · exact source_72_0
  · exact source_72_1
  · exact source_72_2
  · exact source_72_3
  · exact source_72_4
  · exact source_72_5

private theorem source_72 : pack 2 (original .gamma47B 72) = (⟨3442836469655193095797823431244162353284653174767431119340559687419649175211515103853679787191583713436450784185726977422092681467275995460939529313506557193324274605817882984938070867968, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 72 =
    (fun b => source_72_data.getD b.val zero) from funext source_72_chunks]
  decide +kernel

theorem orbit_gamma47B_step_72 : checkStep 2 (original .gamma47B) witness_gamma47B 72 = true := by
  unfold checkStep
  rw [source_72]
  decide +kernel

private def source_73_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3443400933228013676279298395855309380615746250933150655173349438076145356633296749596541274832718315418757400148612913091954994957059575433912359488807297280422719838942212807356055552000, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_73_0 : sourceChunk .gamma47B 73 0 =
    source_73_data.getD 0 zero := by decide +kernel

private theorem source_73_1 : sourceChunk .gamma47B 73 1 =
    source_73_data.getD 1 zero := by decide +kernel

private theorem source_73_2 : sourceChunk .gamma47B 73 2 =
    source_73_data.getD 2 zero := by decide +kernel

private theorem source_73_3 : sourceChunk .gamma47B 73 3 =
    source_73_data.getD 3 zero := by decide +kernel

private theorem source_73_4 : sourceChunk .gamma47B 73 4 =
    source_73_data.getD 4 zero := by decide +kernel

private theorem source_73_5 : sourceChunk .gamma47B 73 5 =
    source_73_data.getD 5 zero := by decide +kernel

private theorem source_73_chunks (b : Fin 6) : sourceChunk .gamma47B 73 b =
    source_73_data.getD b.val zero := by
  fin_cases b
  · exact source_73_0
  · exact source_73_1
  · exact source_73_2
  · exact source_73_3
  · exact source_73_4
  · exact source_73_5

private theorem source_73 : pack 2 (original .gamma47B 73) = (⟨3443400933228013676279298395855309380615746250933150655173349438076145356633296749596541274832718315418757400148612913091954994957059575433912359488807297280422719838942212807356055552000, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 73 =
    (fun b => source_73_data.getD b.val zero) from funext source_73_chunks]
  decide +kernel

theorem orbit_gamma47B_step_73 : checkStep 2 (original .gamma47B) witness_gamma47B 73 = true := by
  unfold checkStep
  rw [source_73]
  decide +kernel

private def source_74_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨50531694369882523478352011849832032896878023690469631332377729003942652079571800166372207111706142032085957266989561569939450624495034092510393673707727497365603857272862974123015090582216577839529984, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_74_0 : sourceChunk .gamma47B 74 0 =
    source_74_data.getD 0 zero := by decide +kernel

private theorem source_74_1 : sourceChunk .gamma47B 74 1 =
    source_74_data.getD 1 zero := by decide +kernel

private theorem source_74_2 : sourceChunk .gamma47B 74 2 =
    source_74_data.getD 2 zero := by decide +kernel

private theorem source_74_3 : sourceChunk .gamma47B 74 3 =
    source_74_data.getD 3 zero := by decide +kernel

private theorem source_74_4 : sourceChunk .gamma47B 74 4 =
    source_74_data.getD 4 zero := by decide +kernel

private theorem source_74_5 : sourceChunk .gamma47B 74 5 =
    source_74_data.getD 5 zero := by decide +kernel

private theorem source_74_chunks (b : Fin 6) : sourceChunk .gamma47B 74 b =
    source_74_data.getD b.val zero := by
  fin_cases b
  · exact source_74_0
  · exact source_74_1
  · exact source_74_2
  · exact source_74_3
  · exact source_74_4
  · exact source_74_5

private theorem source_74 : pack 2 (original .gamma47B 74) = (⟨50531694369882523478352011849832032896878023690469631332377729003942652079571800166372207111706142032085957266989561569939450624495034092510393673707727497365603857272862974123015090582216577839529984, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 74 =
    (fun b => source_74_data.getD b.val zero) from funext source_74_chunks]
  decide +kernel

theorem orbit_gamma47B_step_74 : checkStep 2 (original .gamma47B) witness_gamma47B 74 = true := by
  unfold checkStep
  rw [source_74]
  decide +kernel

private def source_75_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨50711052971046467146893883715511745245890445962302989778154944600428581958907059448565024282860206101914032292110306183439944641352796970305026512291935159592145342598068211452616338027905007323447296, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_75_0 : sourceChunk .gamma47B 75 0 =
    source_75_data.getD 0 zero := by decide +kernel

private theorem source_75_1 : sourceChunk .gamma47B 75 1 =
    source_75_data.getD 1 zero := by decide +kernel

private theorem source_75_2 : sourceChunk .gamma47B 75 2 =
    source_75_data.getD 2 zero := by decide +kernel

private theorem source_75_3 : sourceChunk .gamma47B 75 3 =
    source_75_data.getD 3 zero := by decide +kernel

private theorem source_75_4 : sourceChunk .gamma47B 75 4 =
    source_75_data.getD 4 zero := by decide +kernel

private theorem source_75_5 : sourceChunk .gamma47B 75 5 =
    source_75_data.getD 5 zero := by decide +kernel

private theorem source_75_chunks (b : Fin 6) : sourceChunk .gamma47B 75 b =
    source_75_data.getD b.val zero := by
  fin_cases b
  · exact source_75_0
  · exact source_75_1
  · exact source_75_2
  · exact source_75_3
  · exact source_75_4
  · exact source_75_5

private theorem source_75 : pack 2 (original .gamma47B 75) = (⟨50711052971046467146893883715511745245890445962302989778154944600428581958907059448565024282860206101914032292110306183439944641352796970305026512291935159592145342598068211452616338027905007323447296, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 75 =
    (fun b => source_75_data.getD b.val zero) from funext source_75_chunks]
  decide +kernel

theorem orbit_gamma47B_step_75 : checkStep 2 (original .gamma47B) witness_gamma47B 75 = true := by
  unfold checkStep
  rw [source_75]
  decide +kernel

private def source_76_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3641444800861993458020969064545591131030702902897757018988053233153006703822931413257930825870311534888495021546811105505967928331476415753672465200065879472957706503937965709231627721416204669265520341726255076343808, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_76_0 : sourceChunk .gamma47B 76 0 =
    source_76_data.getD 0 zero := by decide +kernel

private theorem source_76_1 : sourceChunk .gamma47B 76 1 =
    source_76_data.getD 1 zero := by decide +kernel

private theorem source_76_2 : sourceChunk .gamma47B 76 2 =
    source_76_data.getD 2 zero := by decide +kernel

private theorem source_76_3 : sourceChunk .gamma47B 76 3 =
    source_76_data.getD 3 zero := by decide +kernel

private theorem source_76_4 : sourceChunk .gamma47B 76 4 =
    source_76_data.getD 4 zero := by decide +kernel

private theorem source_76_5 : sourceChunk .gamma47B 76 5 =
    source_76_data.getD 5 zero := by decide +kernel

private theorem source_76_chunks (b : Fin 6) : sourceChunk .gamma47B 76 b =
    source_76_data.getD b.val zero := by
  fin_cases b
  · exact source_76_0
  · exact source_76_1
  · exact source_76_2
  · exact source_76_3
  · exact source_76_4
  · exact source_76_5

private theorem source_76 : pack 2 (original .gamma47B 76) = (⟨3641444800861993458020969064545591131030702902897757018988053233153006703822931413257930825870311534888495021546811105505967928331476415753672465200065879472957706503937965709231627721416204669265520341726255076343808, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 76 =
    (fun b => source_76_data.getD b.val zero) from funext source_76_chunks]
  decide +kernel

theorem orbit_gamma47B_step_76 : checkStep 2 (original .gamma47B) witness_gamma47B 76 = true := by
  unfold checkStep
  rw [source_76]
  decide +kernel

private def source_77_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3641451070363910311899525161119309672961220601790286778206827821286074489852746312608091876935169187695212909414357223700512855922442466241892850371574663762709985189492331587420972356245768217279149547759982203633664, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_77_0 : sourceChunk .gamma47B 77 0 =
    source_77_data.getD 0 zero := by decide +kernel

private theorem source_77_1 : sourceChunk .gamma47B 77 1 =
    source_77_data.getD 1 zero := by decide +kernel

private theorem source_77_2 : sourceChunk .gamma47B 77 2 =
    source_77_data.getD 2 zero := by decide +kernel

private theorem source_77_3 : sourceChunk .gamma47B 77 3 =
    source_77_data.getD 3 zero := by decide +kernel

private theorem source_77_4 : sourceChunk .gamma47B 77 4 =
    source_77_data.getD 4 zero := by decide +kernel

private theorem source_77_5 : sourceChunk .gamma47B 77 5 =
    source_77_data.getD 5 zero := by decide +kernel

private theorem source_77_chunks (b : Fin 6) : sourceChunk .gamma47B 77 b =
    source_77_data.getD b.val zero := by
  fin_cases b
  · exact source_77_0
  · exact source_77_1
  · exact source_77_2
  · exact source_77_3
  · exact source_77_4
  · exact source_77_5

private theorem source_77 : pack 2 (original .gamma47B 77) = (⟨3641451070363910311899525161119309672961220601790286778206827821286074489852746312608091876935169187695212909414357223700512855922442466241892850371574663762709985189492331587420972356245768217279149547759982203633664, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 77 =
    (fun b => source_77_data.getD b.val zero) from funext source_77_chunks]
  decide +kernel

theorem orbit_gamma47B_step_77 : checkStep 2 (original .gamma47B) witness_gamma47B 77 = true := by
  unfold checkStep
  rw [source_77]
  decide +kernel

private def source_78_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨9884048855478761239321880947716197521729738691480521336391906758019428406264194749670558723483304989398142529243993988023431539030574368316692935809704311372507786320189506422004212253724462347033150758175920856280072192, 0⟩ : Row), (⟨6088213344135775700886348396833239085403743078597885575298101406443711774298078304855892197707552258808522747637370083831574952260398976113909634852380120129021376477620825587866488317982800297852975323376237983230277429831401472, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_78_0 : sourceChunk .gamma47B 78 0 =
    source_78_data.getD 0 zero := by decide +kernel

private theorem source_78_1 : sourceChunk .gamma47B 78 1 =
    source_78_data.getD 1 zero := by decide +kernel

private theorem source_78_2 : sourceChunk .gamma47B 78 2 =
    source_78_data.getD 2 zero := by decide +kernel

private theorem source_78_3 : sourceChunk .gamma47B 78 3 =
    source_78_data.getD 3 zero := by decide +kernel

private theorem source_78_4 : sourceChunk .gamma47B 78 4 =
    source_78_data.getD 4 zero := by decide +kernel

private theorem source_78_5 : sourceChunk .gamma47B 78 5 =
    source_78_data.getD 5 zero := by decide +kernel

private theorem source_78_chunks (b : Fin 6) : sourceChunk .gamma47B 78 b =
    source_78_data.getD b.val zero := by
  fin_cases b
  · exact source_78_0
  · exact source_78_1
  · exact source_78_2
  · exact source_78_3
  · exact source_78_4
  · exact source_78_5

private theorem source_78 : pack 2 (original .gamma47B 78) = (⟨6088213354019824556365109636155120033119940600327624266778622742835618532317506711120086947378110982291827737035512613075568940283830515144484003169073055938725687850128611908055994739987012551577437670409388741406198286111473664, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 78 =
    (fun b => source_78_data.getD b.val zero) from funext source_78_chunks]
  decide +kernel

theorem orbit_gamma47B_step_78 : checkStep 2 (original .gamma47B) witness_gamma47B 78 = true := by
  unfold checkStep
  rw [source_78]
  decide +kernel

private def source_79_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨15558193253985329828631883990698161646912719836160479774706982720801434259529772113209436087495128870351925123700690111580032617011746793571429692349640530862961650505408970821832532100116281924705054785194050178748364332466176, 0⟩ : Row), (⟨6088213344135775700886348396833239085403743078597885575298101406443711774298078304855892197707552258808522747637370083831574952260398976113909634852380120129021376477620825587866488317982800297852975323376237983230277429831401472, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_79_0 : sourceChunk .gamma47B 79 0 =
    source_79_data.getD 0 zero := by decide +kernel

private theorem source_79_1 : sourceChunk .gamma47B 79 1 =
    source_79_data.getD 1 zero := by decide +kernel

private theorem source_79_2 : sourceChunk .gamma47B 79 2 =
    source_79_data.getD 2 zero := by decide +kernel

private theorem source_79_3 : sourceChunk .gamma47B 79 3 =
    source_79_data.getD 3 zero := by decide +kernel

private theorem source_79_4 : sourceChunk .gamma47B 79 4 =
    source_79_data.getD 4 zero := by decide +kernel

private theorem source_79_5 : sourceChunk .gamma47B 79 5 =
    source_79_data.getD 5 zero := by decide +kernel

private theorem source_79_chunks (b : Fin 6) : sourceChunk .gamma47B 79 b =
    source_79_data.getD b.val zero := by
  fin_cases b
  · exact source_79_0
  · exact source_79_1
  · exact source_79_2
  · exact source_79_3
  · exact source_79_4
  · exact source_79_5

private theorem source_79 : pack 2 (original .gamma47B 79) = (⟨6103771537389761030714980280823937247050655798434046055072808389164513208557608076969101633795047387678874672761070773943154984877410722907481064544729760659884338128126234558688320850082916579777680378161432033409025794163867648, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 79 =
    (fun b => source_79_data.getD b.val zero) from funext source_79_chunks]
  decide +kernel

theorem orbit_gamma47B_step_79 : checkStep 2 (original .gamma47B) witness_gamma47B 79 = true := by
  unfold checkStep
  rw [source_79]
  decide +kernel

private def source_80_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨5141039131744996696805289820784413985412627741181532913706775153330853604198423428405071955401318504078906348834141959467498517434805505930467564945533221124220325564978367877876680165418841192996134825976170267053316040832941646610356066320384, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_80_0 : sourceChunk .gamma47B 80 0 =
    source_80_data.getD 0 zero := by decide +kernel

private theorem source_80_1 : sourceChunk .gamma47B 80 1 =
    source_80_data.getD 1 zero := by decide +kernel

private theorem source_80_2 : sourceChunk .gamma47B 80 2 =
    source_80_data.getD 2 zero := by decide +kernel

private theorem source_80_3 : sourceChunk .gamma47B 80 3 =
    source_80_data.getD 3 zero := by decide +kernel

private theorem source_80_4 : sourceChunk .gamma47B 80 4 =
    source_80_data.getD 4 zero := by decide +kernel

private theorem source_80_5 : sourceChunk .gamma47B 80 5 =
    source_80_data.getD 5 zero := by decide +kernel

private theorem source_80_chunks (b : Fin 6) : sourceChunk .gamma47B 80 b =
    source_80_data.getD b.val zero := by
  fin_cases b
  · exact source_80_0
  · exact source_80_1
  · exact source_80_2
  · exact source_80_3
  · exact source_80_4
  · exact source_80_5

private theorem source_80 : pack 2 (original .gamma47B 80) = (⟨5141039131744996696805289820784413985412627741181532913706775153330853604198423428405071955401318504078906348834141959467498517434805505930467564945533221124220325564978367877876680165418841192996134825976170267053316040832941646610356066320384, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 80 =
    (fun b => source_80_data.getD b.val zero) from funext source_80_chunks]
  decide +kernel

theorem orbit_gamma47B_step_80 : checkStep 2 (original .gamma47B) witness_gamma47B 80 = true := by
  unfold checkStep
  rw [source_80]
  decide +kernel

private def source_81_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨5142318785000159056558319366754059446341569628807502557036201170186029685094028121676769421158930661909055580780145878631965812087569741708262267418829219697739832478865082259503954716708301473249580248159273529933076494662585076470148893769728, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_81_0 : sourceChunk .gamma47B 81 0 =
    source_81_data.getD 0 zero := by decide +kernel

private theorem source_81_1 : sourceChunk .gamma47B 81 1 =
    source_81_data.getD 1 zero := by decide +kernel

private theorem source_81_2 : sourceChunk .gamma47B 81 2 =
    source_81_data.getD 2 zero := by decide +kernel

private theorem source_81_3 : sourceChunk .gamma47B 81 3 =
    source_81_data.getD 3 zero := by decide +kernel

private theorem source_81_4 : sourceChunk .gamma47B 81 4 =
    source_81_data.getD 4 zero := by decide +kernel

private theorem source_81_5 : sourceChunk .gamma47B 81 5 =
    source_81_data.getD 5 zero := by decide +kernel

private theorem source_81_chunks (b : Fin 6) : sourceChunk .gamma47B 81 b =
    source_81_data.getD b.val zero := by
  fin_cases b
  · exact source_81_0
  · exact source_81_1
  · exact source_81_2
  · exact source_81_3
  · exact source_81_4
  · exact source_81_5

private theorem source_81 : pack 2 (original .gamma47B 81) = (⟨5142318785000159056558319366754059446341569628807502557036201170186029685094028121676769421158930661909055580780145878631965812087569741708262267418829219697739832478865082259503954716708301473249580248159273529933076494662585076470148893769728, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 81 =
    (fun b => source_81_data.getD b.val zero) from funext source_81_chunks]
  decide +kernel

theorem orbit_gamma47B_step_81 : checkStep 2 (original .gamma47B) witness_gamma47B 81 = true := by
  unfold checkStep
  rw [source_81]
  decide +kernel

private def source_82_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨65827784435402197639124179808328178165183450564399564583225723307858078511503726402078480853988689827810365279225003379223229685306055864044152674283551569254166514705633503906371314633973913677562838152421099776595687095038859477964778680893800004993584988160, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_82_0 : sourceChunk .gamma47B 82 0 =
    source_82_data.getD 0 zero := by decide +kernel

private theorem source_82_1 : sourceChunk .gamma47B 82 1 =
    source_82_data.getD 1 zero := by decide +kernel

private theorem source_82_2 : sourceChunk .gamma47B 82 2 =
    source_82_data.getD 2 zero := by decide +kernel

private theorem source_82_3 : sourceChunk .gamma47B 82 3 =
    source_82_data.getD 3 zero := by decide +kernel

private theorem source_82_4 : sourceChunk .gamma47B 82 4 =
    source_82_data.getD 4 zero := by decide +kernel

private theorem source_82_5 : sourceChunk .gamma47B 82 5 =
    source_82_data.getD 5 zero := by decide +kernel

private theorem source_82_chunks (b : Fin 6) : sourceChunk .gamma47B 82 b =
    source_82_data.getD b.val zero := by
  fin_cases b
  · exact source_82_0
  · exact source_82_1
  · exact source_82_2
  · exact source_82_3
  · exact source_82_4
  · exact source_82_5

private theorem source_82 : pack 2 (original .gamma47B 82) = (⟨65827784435402197639124179808328178165183450564399564583225723307858078511503726402078480853988689827810365279225003379223229685306055864044152674283551569254166514705633503906371314633973913677562838152421099776595687095038859477964778680893800004993584988160, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 82 =
    (fun b => source_82_data.getD b.val zero) from funext source_82_chunks]
  decide +kernel

theorem orbit_gamma47B_step_82 : checkStep 2 (original .gamma47B) witness_gamma47B 82 = true := by
  unfold checkStep
  rw [source_82]
  decide +kernel

private def source_83_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨65828921341374568410454496480533640497935240727742091216040105099724726543554962922799197162796775336222581573430090648461536140841382978778848183861289146450200110709091959682493927316391977454074121975644396485600541294819672974324586313229919155052133482496, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_83_0 : sourceChunk .gamma47B 83 0 =
    source_83_data.getD 0 zero := by decide +kernel

private theorem source_83_1 : sourceChunk .gamma47B 83 1 =
    source_83_data.getD 1 zero := by decide +kernel

private theorem source_83_2 : sourceChunk .gamma47B 83 2 =
    source_83_data.getD 2 zero := by decide +kernel

private theorem source_83_3 : sourceChunk .gamma47B 83 3 =
    source_83_data.getD 3 zero := by decide +kernel

private theorem source_83_4 : sourceChunk .gamma47B 83 4 =
    source_83_data.getD 4 zero := by decide +kernel

private theorem source_83_5 : sourceChunk .gamma47B 83 5 =
    source_83_data.getD 5 zero := by decide +kernel

private theorem source_83_chunks (b : Fin 6) : sourceChunk .gamma47B 83 b =
    source_83_data.getD b.val zero := by
  fin_cases b
  · exact source_83_0
  · exact source_83_1
  · exact source_83_2
  · exact source_83_3
  · exact source_83_4
  · exact source_83_5

private theorem source_83 : pack 2 (original .gamma47B 83) = (⟨65828921341374568410454496480533640497935240727742091216040105099724726543554962922799197162796775336222581573430090648461536140841382978778848183861289146450200110709091959682493927316391977454074121975644396485600541294819672974324586313229919155052133482496, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 83 =
    (fun b => source_83_data.getD b.val zero) from funext source_83_chunks]
  decide +kernel

theorem orbit_gamma47B_step_83 : checkStep 2 (original .gamma47B) witness_gamma47B 83 = true := by
  unfold checkStep
  rw [source_83]
  decide +kernel

private def source_84_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1221945250896012443907390853526576592085472422515250433366117668286918095868784627838509729638332042282566156046409150636398256590650652463212350282135736649238297239625764960911141579736472230276816777973186519858453193401905748633474923687145458280921971728256728140087296, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_84_0 : sourceChunk .gamma47B 84 0 =
    source_84_data.getD 0 zero := by decide +kernel

private theorem source_84_1 : sourceChunk .gamma47B 84 1 =
    source_84_data.getD 1 zero := by decide +kernel

private theorem source_84_2 : sourceChunk .gamma47B 84 2 =
    source_84_data.getD 2 zero := by decide +kernel

private theorem source_84_3 : sourceChunk .gamma47B 84 3 =
    source_84_data.getD 3 zero := by decide +kernel

private theorem source_84_4 : sourceChunk .gamma47B 84 4 =
    source_84_data.getD 4 zero := by decide +kernel

private theorem source_84_5 : sourceChunk .gamma47B 84 5 =
    source_84_data.getD 5 zero := by decide +kernel

private theorem source_84_chunks (b : Fin 6) : sourceChunk .gamma47B 84 b =
    source_84_data.getD b.val zero := by
  fin_cases b
  · exact source_84_0
  · exact source_84_1
  · exact source_84_2
  · exact source_84_3
  · exact source_84_4
  · exact source_84_5

private theorem source_84 : pack 2 (original .gamma47B 84) = (⟨1221945250896012443907390853526576592085472422515250433366117668286918095868784627838509729638332042282566156046409150636398256590650652463212350282135736649238297239625764960911141579736472230276816777973186519858453193401905748633474923687145458280921971728256728140087296, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 84 =
    (fun b => source_84_data.getD b.val zero) from funext source_84_chunks]
  decide +kernel

theorem orbit_gamma47B_step_84 : checkStep 2 (original .gamma47B) witness_gamma47B 84 = true := by
  unfold checkStep
  rw [source_84]
  decide +kernel

private def source_85_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1222259062433947345067711224200852725864897640261247264500560146688317393784612661824289264805322257953097204286437010526990774002238840676671721422686069887366720876060484240470264351051645305496400561891663239175421969375726167196142978261480603215014609092099740817948672, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_85_0 : sourceChunk .gamma47B 85 0 =
    source_85_data.getD 0 zero := by decide +kernel

private theorem source_85_1 : sourceChunk .gamma47B 85 1 =
    source_85_data.getD 1 zero := by decide +kernel

private theorem source_85_2 : sourceChunk .gamma47B 85 2 =
    source_85_data.getD 2 zero := by decide +kernel

private theorem source_85_3 : sourceChunk .gamma47B 85 3 =
    source_85_data.getD 3 zero := by decide +kernel

private theorem source_85_4 : sourceChunk .gamma47B 85 4 =
    source_85_data.getD 4 zero := by decide +kernel

private theorem source_85_5 : sourceChunk .gamma47B 85 5 =
    source_85_data.getD 5 zero := by decide +kernel

private theorem source_85_chunks (b : Fin 6) : sourceChunk .gamma47B 85 b =
    source_85_data.getD b.val zero := by
  fin_cases b
  · exact source_85_0
  · exact source_85_1
  · exact source_85_2
  · exact source_85_3
  · exact source_85_4
  · exact source_85_5

private theorem source_85 : pack 2 (original .gamma47B 85) = (⟨1222259062433947345067711224200852725864897640261247264500560146688317393784612661824289264805322257953097204286437010526990774002238840676671721422686069887366720876060484240470264351051645305496400561891663239175421969375726167196142978261480603215014609092099740817948672, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 85 =
    (fun b => source_85_data.getD b.val zero) from funext source_85_chunks]
  decide +kernel

theorem orbit_gamma47B_step_85 : checkStep 2 (original .gamma47B) witness_gamma47B 85 = true := by
  unfold checkStep
  rw [source_85]
  decide +kernel

private def source_86_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨458149909612138531006647687757700579175424043756509239195390780151201639529282640382049230058495288542292974962676232435879691221953047306417440708031236241052525984946986989709201216750683938919429599209689496485951986354580828779719572943242049978276325571516779471333370838846718083072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_86_0 : sourceChunk .gamma47B 86 0 =
    source_86_data.getD 0 zero := by decide +kernel

private theorem source_86_1 : sourceChunk .gamma47B 86 1 =
    source_86_data.getD 1 zero := by decide +kernel

private theorem source_86_2 : sourceChunk .gamma47B 86 2 =
    source_86_data.getD 2 zero := by decide +kernel

private theorem source_86_3 : sourceChunk .gamma47B 86 3 =
    source_86_data.getD 3 zero := by decide +kernel

private theorem source_86_4 : sourceChunk .gamma47B 86 4 =
    source_86_data.getD 4 zero := by decide +kernel

private theorem source_86_5 : sourceChunk .gamma47B 86 5 =
    source_86_data.getD 5 zero := by decide +kernel

private theorem source_86_chunks (b : Fin 6) : sourceChunk .gamma47B 86 b =
    source_86_data.getD b.val zero := by
  fin_cases b
  · exact source_86_0
  · exact source_86_1
  · exact source_86_2
  · exact source_86_3
  · exact source_86_4
  · exact source_86_5

private theorem source_86 : pack 2 (original .gamma47B 86) = (⟨458149909612138531006647687757700579175424043756509239195390780151201639529282640382049230058495288542292974962676232435879691221953047306417440708031236241052525984946986989709201216750683938919429599209689496485951986354580828779719572943242049978276325571516779471333370838846718083072, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 86 =
    (fun b => source_86_data.getD b.val zero) from funext source_86_chunks]
  decide +kernel

theorem orbit_gamma47B_step_86 : checkStep 2 (original .gamma47B) witness_gamma47B 86 = true := by
  unfold checkStep
  rw [source_86]
  decide +kernel

private def source_87_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨458233901361290121095769206619153696788224683138102733928666786886058421841155540322358889275089172830751689221875370239281899568067843114242024355735799437252229727428069729114490914472170088356133241454170217218397995425316312554268903769415395686046572096858690471299456994902905192448, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_87_0 : sourceChunk .gamma47B 87 0 =
    source_87_data.getD 0 zero := by decide +kernel

private theorem source_87_1 : sourceChunk .gamma47B 87 1 =
    source_87_data.getD 1 zero := by decide +kernel

private theorem source_87_2 : sourceChunk .gamma47B 87 2 =
    source_87_data.getD 2 zero := by decide +kernel

private theorem source_87_3 : sourceChunk .gamma47B 87 3 =
    source_87_data.getD 3 zero := by decide +kernel

private theorem source_87_4 : sourceChunk .gamma47B 87 4 =
    source_87_data.getD 4 zero := by decide +kernel

private theorem source_87_5 : sourceChunk .gamma47B 87 5 =
    source_87_data.getD 5 zero := by decide +kernel

private theorem source_87_chunks (b : Fin 6) : sourceChunk .gamma47B 87 b =
    source_87_data.getD b.val zero := by
  fin_cases b
  · exact source_87_0
  · exact source_87_1
  · exact source_87_2
  · exact source_87_3
  · exact source_87_4
  · exact source_87_5

private theorem source_87 : pack 2 (original .gamma47B 87) = (⟨458233901361290121095769206619153696788224683138102733928666786886058421841155540322358889275089172830751689221875370239281899568067843114242024355735799437252229727428069729114490914472170088356133241454170217218397995425316312554268903769415395686046572096858690471299456994902905192448, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 87 =
    (fun b => source_87_data.getD b.val zero) from funext source_87_chunks]
  decide +kernel

theorem orbit_gamma47B_step_87 : checkStep 2 (original .gamma47B) witness_gamma47B 87 = true := by
  unfold checkStep
  rw [source_87]
  decide +kernel

private def source_88_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨376702276074342593706127721887341410707849863514924686607677717372374520722379242450374252786742357131291516384608498613402949978872812782176139447248459889984943352385316009041139864208425096823639467115627131952266295838202242045922621229766069857669524968248330966471377132778361978693725120888832, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_88_0 : sourceChunk .gamma47B 88 0 =
    source_88_data.getD 0 zero := by decide +kernel

private theorem source_88_1 : sourceChunk .gamma47B 88 1 =
    source_88_data.getD 1 zero := by decide +kernel

private theorem source_88_2 : sourceChunk .gamma47B 88 2 =
    source_88_data.getD 2 zero := by decide +kernel

private theorem source_88_3 : sourceChunk .gamma47B 88 3 =
    source_88_data.getD 3 zero := by decide +kernel

private theorem source_88_4 : sourceChunk .gamma47B 88 4 =
    source_88_data.getD 4 zero := by decide +kernel

private theorem source_88_5 : sourceChunk .gamma47B 88 5 =
    source_88_data.getD 5 zero := by decide +kernel

private theorem source_88_chunks (b : Fin 6) : sourceChunk .gamma47B 88 b =
    source_88_data.getD b.val zero := by
  fin_cases b
  · exact source_88_0
  · exact source_88_1
  · exact source_88_2
  · exact source_88_3
  · exact source_88_4
  · exact source_88_5

private theorem source_88 : pack 2 (original .gamma47B 88) = (⟨376702276074342593706127721887341410707849863514924686607677717372374520722379242450374252786742357131291516384608498613402949978872812782176139447248459889984943352385316009041139864208425096823639467115627131952266295838202242045922621229766069857669524968248330966471377132778361978693725120888832, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 88 =
    (fun b => source_88_data.getD b.val zero) from funext source_88_chunks]
  decide +kernel

theorem orbit_gamma47B_step_88 : checkStep 2 (original .gamma47B) witness_gamma47B 88 = true := by
  unfold checkStep
  rw [source_88]
  decide +kernel

private def source_89_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨378097097589449730002901087071844072262547099452119791433548796128246060058099737170310846475316568361759821846827747431805963221962532670690200197746882073433857893898376425338814230846987021861129039494279666993742011659492862795899300297524284712191192202828064826464194997774184158921403911897088, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_89_0 : sourceChunk .gamma47B 89 0 =
    source_89_data.getD 0 zero := by decide +kernel

private theorem source_89_1 : sourceChunk .gamma47B 89 1 =
    source_89_data.getD 1 zero := by decide +kernel

private theorem source_89_2 : sourceChunk .gamma47B 89 2 =
    source_89_data.getD 2 zero := by decide +kernel

private theorem source_89_3 : sourceChunk .gamma47B 89 3 =
    source_89_data.getD 3 zero := by decide +kernel

private theorem source_89_4 : sourceChunk .gamma47B 89 4 =
    source_89_data.getD 4 zero := by decide +kernel

private theorem source_89_5 : sourceChunk .gamma47B 89 5 =
    source_89_data.getD 5 zero := by decide +kernel

private theorem source_89_chunks (b : Fin 6) : sourceChunk .gamma47B 89 b =
    source_89_data.getD b.val zero := by
  fin_cases b
  · exact source_89_0
  · exact source_89_1
  · exact source_89_2
  · exact source_89_3
  · exact source_89_4
  · exact source_89_5

private theorem source_89 : pack 2 (original .gamma47B 89) = (⟨378097097589449730002901087071844072262547099452119791433548796128246060058099737170310846475316568361759821846827747431805963221962532670690200197746882073433857893898376425338814230846987021861129039494279666993742011659492862795899300297524284712191192202828064826464194997774184158921403911897088, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 89 =
    (fun b => source_89_data.getD b.val zero) from funext source_89_chunks]
  decide +kernel

theorem orbit_gamma47B_step_89 : checkStep 2 (original .gamma47B) witness_gamma47B 89 = true := by
  unfold checkStep
  rw [source_89]
  decide +kernel

private def source_90_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨9436870753800142756768571318561358455493491002945509482737243275923387403629115933241545056850267530900276401099224693382024046147458953967839624943061114809721730962963099618433327018200301908805620060886268893570100249405072213605860866357819379780508536196229349223383388120400484550183868647411335434675391823872, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_90_0 : sourceChunk .gamma47B 90 0 =
    source_90_data.getD 0 zero := by decide +kernel

private theorem source_90_1 : sourceChunk .gamma47B 90 1 =
    source_90_data.getD 1 zero := by decide +kernel

private theorem source_90_2 : sourceChunk .gamma47B 90 2 =
    source_90_data.getD 2 zero := by decide +kernel

private theorem source_90_3 : sourceChunk .gamma47B 90 3 =
    source_90_data.getD 3 zero := by decide +kernel

private theorem source_90_4 : sourceChunk .gamma47B 90 4 =
    source_90_data.getD 4 zero := by decide +kernel

private theorem source_90_5 : sourceChunk .gamma47B 90 5 =
    source_90_data.getD 5 zero := by decide +kernel

private theorem source_90_chunks (b : Fin 6) : sourceChunk .gamma47B 90 b =
    source_90_data.getD b.val zero := by
  fin_cases b
  · exact source_90_0
  · exact source_90_1
  · exact source_90_2
  · exact source_90_3
  · exact source_90_4
  · exact source_90_5

private theorem source_90 : pack 2 (original .gamma47B 90) = (⟨9436870753800142756768571318561358455493491002945509482737243275923387403629115933241545056850267530900276401099224693382024046147458953967839624943061114809721730962963099618433327018200301908805620060886268893570100249405072213605860866357819379780508536196229349223383388120400484550183868647411335434675391823872, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 90 =
    (fun b => source_90_data.getD b.val zero) from funext source_90_chunks]
  decide +kernel

theorem orbit_gamma47B_step_90 : checkStep 2 (original .gamma47B) witness_gamma47B 90 = true := by
  unfold checkStep
  rw [source_90]
  decide +kernel

private def source_91_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨9439158848457625255536072232829153218566206878385034352218058770874263703410690623270764512110201127943259171177695562799764964553683777719895779582822428775047418957204591226793858327944683143680146671562436331344753983519399368435175170025606290354679223718948256575207997399115494526719833564262384232723145293824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_91_0 : sourceChunk .gamma47B 91 0 =
    source_91_data.getD 0 zero := by decide +kernel

private theorem source_91_1 : sourceChunk .gamma47B 91 1 =
    source_91_data.getD 1 zero := by decide +kernel

private theorem source_91_2 : sourceChunk .gamma47B 91 2 =
    source_91_data.getD 2 zero := by decide +kernel

private theorem source_91_3 : sourceChunk .gamma47B 91 3 =
    source_91_data.getD 3 zero := by decide +kernel

private theorem source_91_4 : sourceChunk .gamma47B 91 4 =
    source_91_data.getD 4 zero := by decide +kernel

private theorem source_91_5 : sourceChunk .gamma47B 91 5 =
    source_91_data.getD 5 zero := by decide +kernel

private theorem source_91_chunks (b : Fin 6) : sourceChunk .gamma47B 91 b =
    source_91_data.getD b.val zero := by
  fin_cases b
  · exact source_91_0
  · exact source_91_1
  · exact source_91_2
  · exact source_91_3
  · exact source_91_4
  · exact source_91_5

private theorem source_91 : pack 2 (original .gamma47B 91) = (⟨9439158848457625255536072232829153218566206878385034352218058770874263703410690623270764512110201127943259171177695562799764964553683777719895779582822428775047418957204591226793858327944683143680146671562436331344753983519399368435175170025606290354679223718948256575207997399115494526719833564262384232723145293824, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 91 =
    (fun b => source_91_data.getD b.val zero) from funext source_91_chunks]
  decide +kernel

theorem orbit_gamma47B_step_91 : checkStep 2 (original .gamma47B) witness_gamma47B 91 = true := by
  unfold checkStep
  rw [source_91]
  decide +kernel

private def source_92_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨118111617945032784209551673063100534167838323402454743327813039403061930003860941961572800110730826929487046133632240873445360291677545847186584863288594419820333641385244721730126462026153217876288979311907206510705765529964703389070468265071189185019151164438753391215043109049770600628501221440734522632841768203333570495749554176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_92_0 : sourceChunk .gamma47B 92 0 =
    source_92_data.getD 0 zero := by decide +kernel

private theorem source_92_1 : sourceChunk .gamma47B 92 1 =
    source_92_data.getD 1 zero := by decide +kernel

private theorem source_92_2 : sourceChunk .gamma47B 92 2 =
    source_92_data.getD 2 zero := by decide +kernel

private theorem source_92_3 : sourceChunk .gamma47B 92 3 =
    source_92_data.getD 3 zero := by decide +kernel

private theorem source_92_4 : sourceChunk .gamma47B 92 4 =
    source_92_data.getD 4 zero := by decide +kernel

private theorem source_92_5 : sourceChunk .gamma47B 92 5 =
    source_92_data.getD 5 zero := by decide +kernel

private theorem source_92_chunks (b : Fin 6) : sourceChunk .gamma47B 92 b =
    source_92_data.getD b.val zero := by
  fin_cases b
  · exact source_92_0
  · exact source_92_1
  · exact source_92_2
  · exact source_92_3
  · exact source_92_4
  · exact source_92_5

private theorem source_92 : pack 2 (original .gamma47B 92) = (⟨118111617945032784209551673063100534167838323402454743327813039403061930003860941961572800110730826929487046133632240873445360291677545847186584863288594419820333641385244721730126462026153217876288979311907206510705765529964703389070468265071189185019151164438753391215043109049770600628501221440734522632841768203333570495749554176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 92 =
    (fun b => source_92_data.getD b.val zero) from funext source_92_chunks]
  decide +kernel

theorem orbit_gamma47B_step_92 : checkStep 2 (original .gamma47B) witness_gamma47B 92 = true := by
  unfold checkStep
  rw [source_92]
  decide +kernel

private def source_93_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨118111871855892339923786508908224970731177319513953715123106387611404814660940655837954289691743659511441639659363785828709696717341574356333055197765363446649479553613520230647595613028109159327942448705030371706035334479518845149285011710992929465074298740675622273477739607399565927032224043541675147282849355905971771630765998080, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_93_0 : sourceChunk .gamma47B 93 0 =
    source_93_data.getD 0 zero := by decide +kernel

private theorem source_93_1 : sourceChunk .gamma47B 93 1 =
    source_93_data.getD 1 zero := by decide +kernel

private theorem source_93_2 : sourceChunk .gamma47B 93 2 =
    source_93_data.getD 2 zero := by decide +kernel

private theorem source_93_3 : sourceChunk .gamma47B 93 3 =
    source_93_data.getD 3 zero := by decide +kernel

private theorem source_93_4 : sourceChunk .gamma47B 93 4 =
    source_93_data.getD 4 zero := by decide +kernel

private theorem source_93_5 : sourceChunk .gamma47B 93 5 =
    source_93_data.getD 5 zero := by decide +kernel

private theorem source_93_chunks (b : Fin 6) : sourceChunk .gamma47B 93 b =
    source_93_data.getD b.val zero := by
  fin_cases b
  · exact source_93_0
  · exact source_93_1
  · exact source_93_2
  · exact source_93_3
  · exact source_93_4
  · exact source_93_5

private theorem source_93 : pack 2 (original .gamma47B 93) = (⟨118111871855892339923786508908224970731177319513953715123106387611404814660940655837954289691743659511441639659363785828709696717341574356333055197765363446649479553613520230647595613028109159327942448705030371706035334479518845149285011710992929465074298740675622273477739607399565927032224043541675147282849355905971771630765998080, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 93 =
    (fun b => source_93_data.getD b.val zero) from funext source_93_chunks]
  decide +kernel

theorem orbit_gamma47B_step_93 : checkStep 2 (original .gamma47B) witness_gamma47B 93 = true := by
  unfold checkStep
  rw [source_93]
  decide +kernel

private def source_94_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2673566160698487154849596363468111985660829008792691432161006236318649066730029315673611734521910566503313756653731688184158822426126017736082488891410133352586218601115158621785484715224222437598298091980697560279367141709899883608310027660290596717508854339632049406634196208288932264738898994618051733863468100197888342077739559288832, 0⟩ : Row), (⟨11564086384718053339981221401782833090795648139457520438123638618562685180599720331552390401151109505233779870539183099024037210914772687841903429865307913843149608698176169229369767822690287156017970615991594026592249926034074626034846760700750747421653200411449866479577021476058279611276588795219006783217216267131480272773835711806858334306304, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_94_0 : sourceChunk .gamma47B 94 0 =
    source_94_data.getD 0 zero := by decide +kernel

private theorem source_94_1 : sourceChunk .gamma47B 94 1 =
    source_94_data.getD 1 zero := by decide +kernel

private theorem source_94_2 : sourceChunk .gamma47B 94 2 =
    source_94_data.getD 2 zero := by decide +kernel

private theorem source_94_3 : sourceChunk .gamma47B 94 3 =
    source_94_data.getD 3 zero := by decide +kernel

private theorem source_94_4 : sourceChunk .gamma47B 94 4 =
    source_94_data.getD 4 zero := by decide +kernel

private theorem source_94_5 : sourceChunk .gamma47B 94 5 =
    source_94_data.getD 5 zero := by decide +kernel

private theorem source_94_chunks (b : Fin 6) : sourceChunk .gamma47B 94 b =
    source_94_data.getD b.val zero := by
  fin_cases b
  · exact source_94_0
  · exact source_94_1
  · exact source_94_2
  · exact source_94_3
  · exact source_94_4
  · exact source_94_5

private theorem source_94 : pack 2 (original .gamma47B 94) = (⟨11564086387391619500679708556632429454263760125118349446916330050723691416918369398282419716824721239755690437042496855677768899098931510268029447601390402734559742050762387830484926444475771871242193053589892118572947486313441767744746644309060775081943797128958720819209070882692475819565521059957905777835268000994948372971724053884597893595136, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 94 =
    (fun b => source_94_data.getD b.val zero) from funext source_94_chunks]
  decide +kernel

theorem orbit_gamma47B_step_94 : checkStep 2 (original .gamma47B) witness_gamma47B 94 = true := by
  unfold checkStep
  rw [source_94]
  decide +kernel

private def source_95_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨982752674493577283241375155426840099932246643187807671368001595231112825668031611527151803423860122838475106045201449704255832260590394585130973617877935332324925957953595305249228850145382074074175125928080204553920805148585588951279483996048733027721310289558339562998644863172103648043656757541775000138421470785664763181764350778015744, 0⟩ : Row), (⟨11564148369350508355174506423010027548884269953042899472021983452518372800933304494937511649914131253628773972621233949990835948905816138412877842763817841448578105481911952041641774266805589079246758598747362707824861790720219649867935397922697860524350832920759723840356415245658924901060303084990149128214326446990043449774551176132287115821056, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_95_0 : sourceChunk .gamma47B 95 0 =
    source_95_data.getD 0 zero := by decide +kernel

private theorem source_95_1 : sourceChunk .gamma47B 95 1 =
    source_95_data.getD 1 zero := by decide +kernel

private theorem source_95_2 : sourceChunk .gamma47B 95 2 =
    source_95_data.getD 2 zero := by decide +kernel

private theorem source_95_3 : sourceChunk .gamma47B 95 3 =
    source_95_data.getD 3 zero := by decide +kernel

private theorem source_95_4 : sourceChunk .gamma47B 95 4 =
    source_95_data.getD 4 zero := by decide +kernel

private theorem source_95_5 : sourceChunk .gamma47B 95 5 =
    source_95_data.getD 5 zero := by decide +kernel

private theorem source_95_chunks (b : Fin 6) : sourceChunk .gamma47B 95 b =
    source_95_data.getD b.val zero := by
  fin_cases b
  · exact source_95_0
  · exact source_95_1
  · exact source_95_2
  · exact source_95_3
  · exact source_95_4
  · exact source_95_5

private theorem source_95 : pack 2 (original .gamma47B 95) = (⟨11564149352103182848751789664385182975724369885289542659829654820519968032046130162969123177065934677488896811096339995192285653161648399003272427894791459326513437806837909995237079516034439224628832672922488635905066344641024798453524349202181856573083860642070013398695978244303788073163951128646906669989326585411514235439314357896637893836800, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 95 =
    (fun b => source_95_data.getD b.val zero) from funext source_95_chunks]
  decide +kernel

theorem orbit_gamma47B_step_95 : checkStep 2 (original .gamma47B) witness_gamma47B 95 = true := by
  unfold checkStep
  rw [source_95]
  decide +kernel

end Brent.Paper2.Orbit
