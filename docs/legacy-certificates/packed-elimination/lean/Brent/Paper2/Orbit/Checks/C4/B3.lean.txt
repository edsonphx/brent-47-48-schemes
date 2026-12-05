import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C4

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_72_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨69561018380207758135412533571074632418865555135400329224416735346568550525574790540462409003673366901750610288210385969499054262818537822335141545975323388954357861223759968173921304313856, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_72_0 : sourceChunk .c4 72 0 =
    source_72_data.getD 0 zero := by decide +kernel

private theorem source_72_1 : sourceChunk .c4 72 1 =
    source_72_data.getD 1 zero := by decide +kernel

private theorem source_72_2 : sourceChunk .c4 72 2 =
    source_72_data.getD 2 zero := by decide +kernel

private theorem source_72_3 : sourceChunk .c4 72 3 =
    source_72_data.getD 3 zero := by decide +kernel

private theorem source_72_4 : sourceChunk .c4 72 4 =
    source_72_data.getD 4 zero := by decide +kernel

private theorem source_72_5 : sourceChunk .c4 72 5 =
    source_72_data.getD 5 zero := by decide +kernel

private theorem source_72_chunks (b : Fin 6) : sourceChunk .c4 72 b =
    source_72_data.getD b.val zero := by
  fin_cases b
  · exact source_72_0
  · exact source_72_1
  · exact source_72_2
  · exact source_72_3
  · exact source_72_4
  · exact source_72_5

private theorem source_72 : pack 2 (original .c4 72) = (⟨69561018380207758135412533571074632418865555135400329224416735346568550525574790540462409003673366901750610288210385969499054262818537822335141545975323388954357861223759968173921304313856, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 72 =
    (fun b => source_72_data.getD b.val zero) from funext source_72_chunks]
  decide +kernel

theorem orbit_c4_step_72 : checkStep 2 (original .c4) witness_c4 72 = true := by
  unfold checkStep
  rw [source_72]
  decide +kernel

private def source_73_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨69561466612176430139868400864534444197513391077285753605105715378193877875864682684147002121272438873819288229497151239913474054673726954118203929100225592367300032739359324203960743493632, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_73_0 : sourceChunk .c4 73 0 =
    source_73_data.getD 0 zero := by decide +kernel

private theorem source_73_1 : sourceChunk .c4 73 1 =
    source_73_data.getD 1 zero := by decide +kernel

private theorem source_73_2 : sourceChunk .c4 73 2 =
    source_73_data.getD 2 zero := by decide +kernel

private theorem source_73_3 : sourceChunk .c4 73 3 =
    source_73_data.getD 3 zero := by decide +kernel

private theorem source_73_4 : sourceChunk .c4 73 4 =
    source_73_data.getD 4 zero := by decide +kernel

private theorem source_73_5 : sourceChunk .c4 73 5 =
    source_73_data.getD 5 zero := by decide +kernel

private theorem source_73_chunks (b : Fin 6) : sourceChunk .c4 73 b =
    source_73_data.getD b.val zero := by
  fin_cases b
  · exact source_73_0
  · exact source_73_1
  · exact source_73_2
  · exact source_73_3
  · exact source_73_4
  · exact source_73_5

private theorem source_73 : pack 2 (original .c4 73) = (⟨69561466612176430139868400864534444197513391077285753605105715378193877875864682684147002121272438873819288229497151239913474054673726954118203929100225592367300032739359324203960743493632, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 73 =
    (fun b => source_73_data.getD b.val zero) from funext source_73_chunks]
  decide +kernel

theorem orbit_c4_step_73 : checkStep 2 (original .c4) witness_c4 73 = true := by
  unfold checkStep
  rw [source_73]
  decide +kernel

private def source_74_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨11002155173249194153662627206088492881593203382028819049083371402229007672892866175580101860055714566167172930116919787361637244402312815263275738179983385297756678505993967873521391351846140120599101440, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_74_0 : sourceChunk .c4 74 0 =
    source_74_data.getD 0 zero := by decide +kernel

private theorem source_74_1 : sourceChunk .c4 74 1 =
    source_74_data.getD 1 zero := by decide +kernel

private theorem source_74_2 : sourceChunk .c4 74 2 =
    source_74_data.getD 2 zero := by decide +kernel

private theorem source_74_3 : sourceChunk .c4 74 3 =
    source_74_data.getD 3 zero := by decide +kernel

private theorem source_74_4 : sourceChunk .c4 74 4 =
    source_74_data.getD 4 zero := by decide +kernel

private theorem source_74_5 : sourceChunk .c4 74 5 =
    source_74_data.getD 5 zero := by decide +kernel

private theorem source_74_chunks (b : Fin 6) : sourceChunk .c4 74 b =
    source_74_data.getD b.val zero := by
  fin_cases b
  · exact source_74_0
  · exact source_74_1
  · exact source_74_2
  · exact source_74_3
  · exact source_74_4
  · exact source_74_5

private theorem source_74 : pack 2 (original .c4 74) = (⟨11002155173249194153662627206088492881593203382028819049083371402229007672892866175580101860055714566167172930116919787361637244402312815263275738179983385297756678505993967873521391351846140120599101440, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 74 =
    (fun b => source_74_data.getD b.val zero) from funext source_74_chunks]
  decide +kernel

theorem orbit_c4_step_74 : checkStep 2 (original .c4) witness_c4 74 = true := by
  unfold checkStep
  rw [source_74]
  decide +kernel

private def source_75_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨11002174372926058858314615651925097650826970208103314591558423015370021473241060058033806871070838129464864264223795192179039571765365925957648220670577290519402557427376243999745730118566324914607882240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_75_0 : sourceChunk .c4 75 0 =
    source_75_data.getD 0 zero := by decide +kernel

private theorem source_75_1 : sourceChunk .c4 75 1 =
    source_75_data.getD 1 zero := by decide +kernel

private theorem source_75_2 : sourceChunk .c4 75 2 =
    source_75_data.getD 2 zero := by decide +kernel

private theorem source_75_3 : sourceChunk .c4 75 3 =
    source_75_data.getD 3 zero := by decide +kernel

private theorem source_75_4 : sourceChunk .c4 75 4 =
    source_75_data.getD 4 zero := by decide +kernel

private theorem source_75_5 : sourceChunk .c4 75 5 =
    source_75_data.getD 5 zero := by decide +kernel

private theorem source_75_chunks (b : Fin 6) : sourceChunk .c4 75 b =
    source_75_data.getD b.val zero := by
  fin_cases b
  · exact source_75_0
  · exact source_75_1
  · exact source_75_2
  · exact source_75_3
  · exact source_75_4
  · exact source_75_5

private theorem source_75 : pack 2 (original .c4 75) = (⟨11002174372926058858314615651925097650826970208103314591558423015370021473241060058033806871070838129464864264223795192179039571765365925957648220670577290519402557427376243999745730118566324914607882240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 75 =
    (fun b => source_75_data.getD b.val zero) from funext source_75_chunks]
  decide +kernel

theorem orbit_c4_step_75 : checkStep 2 (original .c4) witness_c4 75 = true := by
  unfold checkStep
  rw [source_75]
  decide +kernel

private def source_76_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨5127832964150911650025099770131453787963617632938672104025978443909654933956231281607878091180494179570746867055894475181989960688154751286893758231322326276852714554072720275329147247015742668755040489296650091626496, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_76_0 : sourceChunk .c4 76 0 =
    source_76_data.getD 0 zero := by decide +kernel

private theorem source_76_1 : sourceChunk .c4 76 1 =
    source_76_data.getD 1 zero := by decide +kernel

private theorem source_76_2 : sourceChunk .c4 76 2 =
    source_76_data.getD 2 zero := by decide +kernel

private theorem source_76_3 : sourceChunk .c4 76 3 =
    source_76_data.getD 3 zero := by decide +kernel

private theorem source_76_4 : sourceChunk .c4 76 4 =
    source_76_data.getD 4 zero := by decide +kernel

private theorem source_76_5 : sourceChunk .c4 76 5 =
    source_76_data.getD 5 zero := by decide +kernel

private theorem source_76_chunks (b : Fin 6) : sourceChunk .c4 76 b =
    source_76_data.getD b.val zero := by
  fin_cases b
  · exact source_76_0
  · exact source_76_1
  · exact source_76_2
  · exact source_76_3
  · exact source_76_4
  · exact source_76_5

private theorem source_76 : pack 2 (original .c4 76) = (⟨5127832964150911650025099770131453787963617632938672104025978443909654933956231281607878091180494179570746867055894475181989960688154751286893758231322326276852714554072720275329147247015742668755040489296650091626496, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 76 =
    (fun b => source_76_data.getD b.val zero) from funext source_76_chunks]
  decide +kernel

theorem orbit_c4_step_76 : checkStep 2 (original .c4) witness_c4 76 = true := by
  unfold checkStep
  rw [source_76]
  decide +kernel

private def source_77_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨5127833953480748956873772240405302596253636684254906205200158089347134186841773634301574984628643206174743352208827200357226044232898632217940739030070031699018354796357458883493587950424130814516176849924543190401024, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_77_0 : sourceChunk .c4 77 0 =
    source_77_data.getD 0 zero := by decide +kernel

private theorem source_77_1 : sourceChunk .c4 77 1 =
    source_77_data.getD 1 zero := by decide +kernel

private theorem source_77_2 : sourceChunk .c4 77 2 =
    source_77_data.getD 2 zero := by decide +kernel

private theorem source_77_3 : sourceChunk .c4 77 3 =
    source_77_data.getD 3 zero := by decide +kernel

private theorem source_77_4 : sourceChunk .c4 77 4 =
    source_77_data.getD 4 zero := by decide +kernel

private theorem source_77_5 : sourceChunk .c4 77 5 =
    source_77_data.getD 5 zero := by decide +kernel

private theorem source_77_chunks (b : Fin 6) : sourceChunk .c4 77 b =
    source_77_data.getD b.val zero := by
  fin_cases b
  · exact source_77_0
  · exact source_77_1
  · exact source_77_2
  · exact source_77_3
  · exact source_77_4
  · exact source_77_5

private theorem source_77 : pack 2 (original .c4 77) = (⟨5127833953480748956873772240405302596253636684254906205200158089347134186841773634301574984628643206174743352208827200357226044232898632217940739030070031699018354796357458883493587950424130814516176849924543190401024, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 77 =
    (fun b => source_77_data.getD b.val zero) from funext source_77_chunks]
  decide +kernel

theorem orbit_c4_step_77 : checkStep 2 (original .c4) witness_c4 77 = true := by
  unfold checkStep
  rw [source_77]
  decide +kernel

private def source_78_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨216224600018124106084763603187706682615429250102354574458278754870467428784804108580683729396201184260260035396999471159874198210422196644392297137060283713406836071051377807341188129894255788464505343762283732928510820352, 0⟩ : Row), (⟨357877972723187406666498308291672151218655045480071040412561937537529781223039178799447328524389073828094759332909532515344757991431312576470166745972398734588038655437423393602719996185860560699085207043754191488948642538766467072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_78_0 : sourceChunk .c4 78 0 =
    source_78_data.getD 0 zero := by decide +kernel

private theorem source_78_1 : sourceChunk .c4 78 1 =
    source_78_data.getD 1 zero := by decide +kernel

private theorem source_78_2 : sourceChunk .c4 78 2 =
    source_78_data.getD 2 zero := by decide +kernel

private theorem source_78_3 : sourceChunk .c4 78 3 =
    source_78_data.getD 3 zero := by decide +kernel

private theorem source_78_4 : sourceChunk .c4 78 4 =
    source_78_data.getD 4 zero := by decide +kernel

private theorem source_78_5 : sourceChunk .c4 78 5 =
    source_78_data.getD 5 zero := by decide +kernel

private theorem source_78_chunks (b : Fin 6) : sourceChunk .c4 78 b =
    source_78_data.getD b.val zero := by
  fin_cases b
  · exact source_78_0
  · exact source_78_1
  · exact source_78_2
  · exact source_78_3
  · exact source_78_4
  · exact source_78_5

private theorem source_78 : pack 2 (original .c4 78) = (⟨357877972939412006684622414376435754406361728095500290514916511995808536093506607584251437105072803224295943593169567912344229151305510786892363390364695871648322368844259464654097803527048690593340995508259535251232375467277287424, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 78 =
    (fun b => source_78_data.getD b.val zero) from funext source_78_chunks]
  decide +kernel

theorem orbit_c4_step_78 : checkStep 2 (original .c4) witness_c4 78 = true := by
  unfold checkStep
  rw [source_78]
  decide +kernel

private def source_79_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨23349399252832935579574743764762615914647130359814739226486316508681690620439246988981750518615920851754898895598291809147375918214581076897527961184104228319346851011753734119473813596501271599784461649348520510588754770001920, 0⟩ : Row), (⟨357877972723187406666498308291672151218655045480071040412561937537529781223039178799447328524389073828094759332909532515344757991431312576470166745972398734588038655437423393602719996185860560699085207043754191488948642538766467072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_79_0 : sourceChunk .c4 79 0 =
    source_79_data.getD 0 zero := by decide +kernel

private theorem source_79_1 : sourceChunk .c4 79 1 =
    source_79_data.getD 1 zero := by decide +kernel

private theorem source_79_2 : sourceChunk .c4 79 2 =
    source_79_data.getD 2 zero := by decide +kernel

private theorem source_79_3 : sourceChunk .c4 79 3 =
    source_79_data.getD 3 zero := by decide +kernel

private theorem source_79_4 : sourceChunk .c4 79 4 =
    source_79_data.getD 4 zero := by decide +kernel

private theorem source_79_5 : sourceChunk .c4 79 5 =
    source_79_data.getD 5 zero := by decide +kernel

private theorem source_79_chunks (b : Fin 6) : sourceChunk .c4 79 b =
    source_79_data.getD b.val zero := by
  fin_cases b
  · exact source_79_0
  · exact source_79_1
  · exact source_79_2
  · exact source_79_3
  · exact source_79_4
  · exact source_79_5

private theorem source_79 : pack 2 (original .c4 79) = (⟨357901322122440239602077883035436913834569692610430855151788423854038462913659618046436310274907689748946514231805130807153905367349527157547064273933582838816358002288435147336839469999457061970684991505403540009459231293536468992, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 79 =
    (fun b => source_79_data.getD b.val zero) from funext source_79_chunks]
  decide +kernel

theorem orbit_c4_step_79 : checkStep 2 (original .c4) witness_c4 79 = true := by
  unfold checkStep
  rw [source_79]
  decide +kernel

private def source_80_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨435388002476069703354355692185149516336782790767444536282088602918982703459646464375009876565263438533300704197751276385336595990883229691849044863151171885184411634742229326836000917389929718265068421810060892641234737827622461609145733222498304, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_80_0 : sourceChunk .c4 80 0 =
    source_80_data.getD 0 zero := by decide +kernel

private theorem source_80_1 : sourceChunk .c4 80 1 =
    source_80_data.getD 1 zero := by decide +kernel

private theorem source_80_2 : sourceChunk .c4 80 2 =
    source_80_data.getD 2 zero := by decide +kernel

private theorem source_80_3 : sourceChunk .c4 80 3 =
    source_80_data.getD 3 zero := by decide +kernel

private theorem source_80_4 : sourceChunk .c4 80 4 =
    source_80_data.getD 4 zero := by decide +kernel

private theorem source_80_5 : sourceChunk .c4 80 5 =
    source_80_data.getD 5 zero := by decide +kernel

private theorem source_80_chunks (b : Fin 6) : sourceChunk .c4 80 b =
    source_80_data.getD b.val zero := by
  fin_cases b
  · exact source_80_0
  · exact source_80_1
  · exact source_80_2
  · exact source_80_3
  · exact source_80_4
  · exact source_80_5

private theorem source_80 : pack 2 (original .c4 80) = (⟨435388002476069703354355692185149516336782790767444536282088602918982703459646464375009876565263438533300704197751276385336595990883229691849044863151171885184411634742229326836000917389929718265068421810060892641234737827622461609145733222498304, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 80 =
    (fun b => source_80_data.getD b.val zero) from funext source_80_chunks]
  decide +kernel

theorem orbit_c4_step_80 : checkStep 2 (original .c4) witness_c4 80 = true := by
  unfold checkStep
  rw [source_80]
  decide +kernel

private def source_81_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨435394567035564056508749056220639177149739598717613009197247676746287581580060464723597484446374449558267963215534275197497829334912137574841194123777098047877400716186335205170947039052437077259827848744077961761043543088405233822191642203914240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_81_0 : sourceChunk .c4 81 0 =
    source_81_data.getD 0 zero := by decide +kernel

private theorem source_81_1 : sourceChunk .c4 81 1 =
    source_81_data.getD 1 zero := by decide +kernel

private theorem source_81_2 : sourceChunk .c4 81 2 =
    source_81_data.getD 2 zero := by decide +kernel

private theorem source_81_3 : sourceChunk .c4 81 3 =
    source_81_data.getD 3 zero := by decide +kernel

private theorem source_81_4 : sourceChunk .c4 81 4 =
    source_81_data.getD 4 zero := by decide +kernel

private theorem source_81_5 : sourceChunk .c4 81 5 =
    source_81_data.getD 5 zero := by decide +kernel

private theorem source_81_chunks (b : Fin 6) : sourceChunk .c4 81 b =
    source_81_data.getD b.val zero := by
  fin_cases b
  · exact source_81_0
  · exact source_81_1
  · exact source_81_2
  · exact source_81_3
  · exact source_81_4
  · exact source_81_5

private theorem source_81 : pack 2 (original .c4 81) = (⟨435394567035564056508749056220639177149739598717613009197247676746287581580060464723597484446374449558267963215534275197497829334912137574841194123777098047877400716186335205170947039052437077259827848744077961761043543088405233822191642203914240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 81 =
    (fun b => source_81_data.getD b.val zero) from funext source_81_chunks]
  decide +kernel

theorem orbit_c4_step_81 : checkStep 2 (original .c4) witness_c4 81 = true := by
  unfold checkStep
  rw [source_81]
  decide +kernel

private def source_82_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨106210717461629020363847462379354185430391585208244235327093167015944940986733555807376730664844518783673028668284035112009523131549749027841333605604705104438918374523901212272787304341752859678131135461390782809762579161873429499006807359433740621918389665792, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_82_0 : sourceChunk .c4 82 0 =
    source_82_data.getD 0 zero := by decide +kernel

private theorem source_82_1 : sourceChunk .c4 82 1 =
    source_82_data.getD 1 zero := by decide +kernel

private theorem source_82_2 : sourceChunk .c4 82 2 =
    source_82_data.getD 2 zero := by decide +kernel

private theorem source_82_3 : sourceChunk .c4 82 3 =
    source_82_data.getD 3 zero := by decide +kernel

private theorem source_82_4 : sourceChunk .c4 82 4 =
    source_82_data.getD 4 zero := by decide +kernel

private theorem source_82_5 : sourceChunk .c4 82 5 =
    source_82_data.getD 5 zero := by decide +kernel

private theorem source_82_chunks (b : Fin 6) : sourceChunk .c4 82 b =
    source_82_data.getD b.val zero := by
  fin_cases b
  · exact source_82_0
  · exact source_82_1
  · exact source_82_2
  · exact source_82_3
  · exact source_82_4
  · exact source_82_5

private theorem source_82 : pack 2 (original .c4 82) = (⟨106210717461629020363847462379354185430391585208244235327093167015944940986733555807376730664844518783673028668284035112009523131549749027841333605604705104438918374523901212272787304341752859678131135461390782809762579161873429499006807359433740621918389665792, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 82 =
    (fun b => source_82_data.getD b.val zero) from funext source_82_chunks]
  decide +kernel

theorem orbit_c4_step_82 : checkStep 2 (original .c4) witness_c4 82 = true := by
  unfold checkStep
  rw [source_82]
  decide +kernel

private def source_83_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨106212565352943731006856214625407870566471566239341559048450221836067231293358807171046976526987561196031002051903797202777170400911887900387513047326321704188307460678325994537907302086053808104070392206638039072992198025992955370676361506226629656228803903488, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_83_0 : sourceChunk .c4 83 0 =
    source_83_data.getD 0 zero := by decide +kernel

private theorem source_83_1 : sourceChunk .c4 83 1 =
    source_83_data.getD 1 zero := by decide +kernel

private theorem source_83_2 : sourceChunk .c4 83 2 =
    source_83_data.getD 2 zero := by decide +kernel

private theorem source_83_3 : sourceChunk .c4 83 3 =
    source_83_data.getD 3 zero := by decide +kernel

private theorem source_83_4 : sourceChunk .c4 83 4 =
    source_83_data.getD 4 zero := by decide +kernel

private theorem source_83_5 : sourceChunk .c4 83 5 =
    source_83_data.getD 5 zero := by decide +kernel

private theorem source_83_chunks (b : Fin 6) : sourceChunk .c4 83 b =
    source_83_data.getD b.val zero := by
  fin_cases b
  · exact source_83_0
  · exact source_83_1
  · exact source_83_2
  · exact source_83_3
  · exact source_83_4
  · exact source_83_5

private theorem source_83 : pack 2 (original .c4 83) = (⟨106212565352943731006856214625407870566471566239341559048450221836067231293358807171046976526987561196031002051903797202777170400911887900387513047326321704188307460678325994537907302086053808104070392206638039072992198025992955370676361506226629656228803903488, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 83 =
    (fun b => source_83_data.getD b.val zero) from funext source_83_chunks]
  decide +kernel

theorem orbit_c4_step_83 : checkStep 2 (original .c4) witness_c4 83 = true := by
  unfold checkStep
  rw [source_83]
  decide +kernel

private def source_84_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨8526673737452346371322398331646400732944490115805006503626683497872588476771720806861195225485564978104215052080298695780106428092771519199572947871445450486362271477756561403076394924685224263675737715483694983064494746970677300974949306989485748747794994627059537177214976, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_84_0 : sourceChunk .c4 84 0 =
    source_84_data.getD 0 zero := by decide +kernel

private theorem source_84_1 : sourceChunk .c4 84 1 =
    source_84_data.getD 1 zero := by decide +kernel

private theorem source_84_2 : sourceChunk .c4 84 2 =
    source_84_data.getD 2 zero := by decide +kernel

private theorem source_84_3 : sourceChunk .c4 84 3 =
    source_84_data.getD 3 zero := by decide +kernel

private theorem source_84_4 : sourceChunk .c4 84 4 =
    source_84_data.getD 4 zero := by decide +kernel

private theorem source_84_5 : sourceChunk .c4 84 5 =
    source_84_data.getD 5 zero := by decide +kernel

private theorem source_84_chunks (b : Fin 6) : sourceChunk .c4 84 b =
    source_84_data.getD b.val zero := by
  fin_cases b
  · exact source_84_0
  · exact source_84_1
  · exact source_84_2
  · exact source_84_3
  · exact source_84_4
  · exact source_84_5

private theorem source_84 : pack 2 (original .c4 84) = (⟨8526673737452346371322398331646400732944490115805006503626683497872588476771720806861195225485564978104215052080298695780106428092771519199572947871445450486362271477756561403076394924685224263675737715483694983064494746970677300974949306989485748747794994627059537177214976, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 84 =
    (fun b => source_84_data.getD b.val zero) from funext source_84_chunks]
  decide +kernel

theorem orbit_c4_step_84 : checkStep 2 (original .c4) witness_c4 84 = true := by
  unfold checkStep
  rw [source_84]
  decide +kernel

private def source_85_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨8526721244858227676879968484794831110709539196808872596702344898262339956454712653186652344122645805519603011724435594253815650959197131632206312556555953971830326808978492384044332714944208318554361633738576813825500050187471715829245169450606214655116842840654026987536384, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_85_0 : sourceChunk .c4 85 0 =
    source_85_data.getD 0 zero := by decide +kernel

private theorem source_85_1 : sourceChunk .c4 85 1 =
    source_85_data.getD 1 zero := by decide +kernel

private theorem source_85_2 : sourceChunk .c4 85 2 =
    source_85_data.getD 2 zero := by decide +kernel

private theorem source_85_3 : sourceChunk .c4 85 3 =
    source_85_data.getD 3 zero := by decide +kernel

private theorem source_85_4 : sourceChunk .c4 85 4 =
    source_85_data.getD 4 zero := by decide +kernel

private theorem source_85_5 : sourceChunk .c4 85 5 =
    source_85_data.getD 5 zero := by decide +kernel

private theorem source_85_chunks (b : Fin 6) : sourceChunk .c4 85 b =
    source_85_data.getD b.val zero := by
  fin_cases b
  · exact source_85_0
  · exact source_85_1
  · exact source_85_2
  · exact source_85_3
  · exact source_85_4
  · exact source_85_5

private theorem source_85 : pack 2 (original .c4 85) = (⟨8526721244858227676879968484794831110709539196808872596702344898262339956454712653186652344122645805519603011724435594253815650959197131632206312556555953971830326808978492384044332714944208318554361633738576813825500050187471715829245169450606214655116842840654026987536384, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 85 =
    (fun b => source_85_data.getD b.val zero) from funext source_85_chunks]
  decide +kernel

theorem orbit_c4_step_85 : checkStep 2 (original .c4) witness_c4 85 = true := by
  unfold checkStep
  rw [source_85]
  decide +kernel

private def source_86_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3264448219435024070627270094328552823973648372811468414159003755839935328717448448578258667755499471076489450579938012188051139917137014039188184242071329864529234374289121051103012900159318717244595600373193060719658289696819373097829392883751334179682367386996149788630019130269506732032, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_86_0 : sourceChunk .c4 86 0 =
    source_86_data.getD 0 zero := by decide +kernel

private theorem source_86_1 : sourceChunk .c4 86 1 =
    source_86_data.getD 1 zero := by decide +kernel

private theorem source_86_2 : sourceChunk .c4 86 2 =
    source_86_data.getD 2 zero := by decide +kernel

private theorem source_86_3 : sourceChunk .c4 86 3 =
    source_86_data.getD 3 zero := by decide +kernel

private theorem source_86_4 : sourceChunk .c4 86 4 =
    source_86_data.getD 4 zero := by decide +kernel

private theorem source_86_5 : sourceChunk .c4 86 5 =
    source_86_data.getD 5 zero := by decide +kernel

private theorem source_86_chunks (b : Fin 6) : sourceChunk .c4 86 b =
    source_86_data.getD b.val zero := by
  fin_cases b
  · exact source_86_0
  · exact source_86_1
  · exact source_86_2
  · exact source_86_3
  · exact source_86_4
  · exact source_86_5

private theorem source_86 : pack 2 (original .c4 86) = (⟨3264448219435024070627270094328552823973648372811468414159003755839935328717448448578258667755499471076489450579938012188051139917137014039188184242071329864529234374289121051103012900159318717244595600373193060719658289696819373097829392883751334179682367386996149788630019130269506732032, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 86 =
    (fun b => source_86_data.getD b.val zero) from funext source_86_chunks]
  decide +kernel

theorem orbit_c4_step_86 : checkStep 2 (original .c4) witness_c4 86 = true := by
  unfold checkStep
  rw [source_86]
  decide +kernel

private def source_87_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨3264566743069264287698434990238790051410395963372384464267386996232302632995790028621113557167287801255585627725856093515709007425266909057220180836465074569511983936670327968996444279841668063048512647355840603063681175945256636611608862577398910634594265314687516101947485492809578840064, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_87_0 : sourceChunk .c4 87 0 =
    source_87_data.getD 0 zero := by decide +kernel

private theorem source_87_1 : sourceChunk .c4 87 1 =
    source_87_data.getD 1 zero := by decide +kernel

private theorem source_87_2 : sourceChunk .c4 87 2 =
    source_87_data.getD 2 zero := by decide +kernel

private theorem source_87_3 : sourceChunk .c4 87 3 =
    source_87_data.getD 3 zero := by decide +kernel

private theorem source_87_4 : sourceChunk .c4 87 4 =
    source_87_data.getD 4 zero := by decide +kernel

private theorem source_87_5 : sourceChunk .c4 87 5 =
    source_87_data.getD 5 zero := by decide +kernel

private theorem source_87_chunks (b : Fin 6) : sourceChunk .c4 87 b =
    source_87_data.getD b.val zero := by
  fin_cases b
  · exact source_87_0
  · exact source_87_1
  · exact source_87_2
  · exact source_87_3
  · exact source_87_4
  · exact source_87_5

private theorem source_87 : pack 2 (original .c4 87) = (⟨3264566743069264287698434990238790051410395963372384464267386996232302632995790028621113557167287801255585627725856093515709007425266909057220180836465074569511983936670327968996444279841668063048512647355840603063681175945256636611608862577398910634594265314687516101947485492809578840064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 87 =
    (fun b => source_87_data.getD b.val zero) from funext source_87_chunks]
  decide +kernel

theorem orbit_c4_step_87 : checkStep 2 (original .c4) witness_c4 87 = true := by
  unfold checkStep
  rw [source_87]
  decide +kernel

private def source_88_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1371865864148218124080433597492168895501010203801380958053134173051627568301006087906906258728315964677118707617088772000341883823973826856349649983820425604480659285091892835612513843466769094247600249231271056623757056931382605283278730513256652140187608221277983295380146085142943810770247788930269184, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_88_0 : sourceChunk .c4 88 0 =
    source_88_data.getD 0 zero := by decide +kernel

private theorem source_88_1 : sourceChunk .c4 88 1 =
    source_88_data.getD 1 zero := by decide +kernel

private theorem source_88_2 : sourceChunk .c4 88 2 =
    source_88_data.getD 2 zero := by decide +kernel

private theorem source_88_3 : sourceChunk .c4 88 3 =
    source_88_data.getD 3 zero := by decide +kernel

private theorem source_88_4 : sourceChunk .c4 88 4 =
    source_88_data.getD 4 zero := by decide +kernel

private theorem source_88_5 : sourceChunk .c4 88 5 =
    source_88_data.getD 5 zero := by decide +kernel

private theorem source_88_chunks (b : Fin 6) : sourceChunk .c4 88 b =
    source_88_data.getD b.val zero := by
  fin_cases b
  · exact source_88_0
  · exact source_88_1
  · exact source_88_2
  · exact source_88_3
  · exact source_88_4
  · exact source_88_5

private theorem source_88 : pack 2 (original .c4 88) = (⟨1371865864148218124080433597492168895501010203801380958053134173051627568301006087906906258728315964677118707617088772000341883823973826856349649983820425604480659285091892835612513843466769094247600249231271056623757056931382605283278730513256652140187608221277983295380146085142943810770247788930269184, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 88 =
    (fun b => source_88_data.getD b.val zero) from funext source_88_chunks]
  decide +kernel

theorem orbit_c4_step_88 : checkStep 2 (original .c4) witness_c4 88 = true := by
  unfold checkStep
  rw [source_88]
  decide +kernel

private def source_89_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1371907179767916394730767921594930869243975388223377422439148218321186441959233785778974551686509222269750589278467978544769561851303431118334252648494723815455659445296301264530911828759867851590083047952838603113357582238198577170811838383205753736457063352844552845754183170344067848806241786524598272, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_89_0 : sourceChunk .c4 89 0 =
    source_89_data.getD 0 zero := by decide +kernel

private theorem source_89_1 : sourceChunk .c4 89 1 =
    source_89_data.getD 1 zero := by decide +kernel

private theorem source_89_2 : sourceChunk .c4 89 2 =
    source_89_data.getD 2 zero := by decide +kernel

private theorem source_89_3 : sourceChunk .c4 89 3 =
    source_89_data.getD 3 zero := by decide +kernel

private theorem source_89_4 : sourceChunk .c4 89 4 =
    source_89_data.getD 4 zero := by decide +kernel

private theorem source_89_5 : sourceChunk .c4 89 5 =
    source_89_data.getD 5 zero := by decide +kernel

private theorem source_89_chunks (b : Fin 6) : sourceChunk .c4 89 b =
    source_89_data.getD b.val zero := by
  fin_cases b
  · exact source_89_0
  · exact source_89_1
  · exact source_89_2
  · exact source_89_3
  · exact source_89_4
  · exact source_89_5

private theorem source_89 : pack 2 (original .c4 89) = (⟨1371907179767916394730767921594930869243975388223377422439148218321186441959233785778974551686509222269750589278467978544769561851303431118334252648494723815455659445296301264530911828759867851590083047952838603113357582238198577170811838383205753736457063352844552845754183170344067848806241786524598272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 89 =
    (fun b => source_89_data.getD b.val zero) from funext source_89_chunks]
  decide +kernel

theorem orbit_c4_step_89 : checkStep 2 (original .c4) witness_c4 89 = true := by
  unfold checkStep
  rw [source_89]
  decide +kernel

private def source_90_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨675248747631830476195899865845158026880879103583750373736177622974866172942140278370290578780570015775666154601631785775399304566096650554543804548609084691757147871203538027600112305060149813062876362948855724762515497112687730299487679778732316970850744102027742288621817182291028864716430929921535826923871740624896, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_90_0 : sourceChunk .c4 90 0 =
    source_90_data.getD 0 zero := by decide +kernel

private theorem source_90_1 : sourceChunk .c4 90 1 =
    source_90_data.getD 1 zero := by decide +kernel

private theorem source_90_2 : sourceChunk .c4 90 2 =
    source_90_data.getD 2 zero := by decide +kernel

private theorem source_90_3 : sourceChunk .c4 90 3 =
    source_90_data.getD 3 zero := by decide +kernel

private theorem source_90_4 : sourceChunk .c4 90 4 =
    source_90_data.getD 4 zero := by decide +kernel

private theorem source_90_5 : sourceChunk .c4 90 5 =
    source_90_data.getD 5 zero := by decide +kernel

private theorem source_90_chunks (b : Fin 6) : sourceChunk .c4 90 b =
    source_90_data.getD b.val zero := by
  fin_cases b
  · exact source_90_0
  · exact source_90_1
  · exact source_90_2
  · exact source_90_3
  · exact source_90_4
  · exact source_90_5

private theorem source_90 : pack 2 (original .c4 90) = (⟨675248747631830476195899865845158026880879103583750373736177622974866172942140278370290578780570015775666154601631785775399304566096650554543804548609084691757147871203538027600112305060149813062876362948855724762515497112687730299487679778732316970850744102027742288621817182291028864716430929921535826923871740624896, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 90 =
    (fun b => source_90_data.getD b.val zero) from funext source_90_chunks]
  decide +kernel

theorem orbit_c4_step_90 : checkStep 2 (original .c4) witness_c4 90 = true := by
  unfold checkStep
  rw [source_90]
  decide +kernel

private def source_91_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨675249596167567967037204039378194673705872068798817713513856801238951006348653844605119899967882964673159079603956814337889619776201772022295358737455401294732755537210267947144383637271745775030548471197801234788598097911217291869513988932678710281637057236873079547501803157804522481871343412457969411623400480178176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_91_0 : sourceChunk .c4 91 0 =
    source_91_data.getD 0 zero := by decide +kernel

private theorem source_91_1 : sourceChunk .c4 91 1 =
    source_91_data.getD 1 zero := by decide +kernel

private theorem source_91_2 : sourceChunk .c4 91 2 =
    source_91_data.getD 2 zero := by decide +kernel

private theorem source_91_3 : sourceChunk .c4 91 3 =
    source_91_data.getD 3 zero := by decide +kernel

private theorem source_91_4 : sourceChunk .c4 91 4 =
    source_91_data.getD 4 zero := by decide +kernel

private theorem source_91_5 : sourceChunk .c4 91 5 =
    source_91_data.getD 5 zero := by decide +kernel

private theorem source_91_chunks (b : Fin 6) : sourceChunk .c4 91 b =
    source_91_data.getD b.val zero := by
  fin_cases b
  · exact source_91_0
  · exact source_91_1
  · exact source_91_2
  · exact source_91_3
  · exact source_91_4
  · exact source_91_5

private theorem source_91 : pack 2 (original .c4 91) = (⟨675249596167567967037204039378194673705872068798817713513856801238951006348653844605119899967882964673159079603956814337889619776201772022295358737455401294732755537210267947144383637271745775030548471197801234788598097911217291869513988932678710281637057236873079547501803157804522481871343412457969411623400480178176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 91 =
    (fun b => source_91_data.getD b.val zero) from funext source_91_chunks]
  decide +kernel

theorem orbit_c4_step_91 : checkStep 2 (original .c4) witness_c4 91 = true := by
  unfold checkStep
  rw [source_91]
  decide +kernel

private def source_92_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨43338875703557187130565852950182801450571183670901508357629045887624625086260975070573792327061462237374791295273654335529837923374748616659725222687492322617303605724502333498586109347043347303474589970763410517360345884734913545293769645195169225433412996425739619881072091871977955843290459351381559340046409814016876637050634240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_92_0 : sourceChunk .c4 92 0 =
    source_92_data.getD 0 zero := by decide +kernel

private theorem source_92_1 : sourceChunk .c4 92 1 =
    source_92_data.getD 1 zero := by decide +kernel

private theorem source_92_2 : sourceChunk .c4 92 2 =
    source_92_data.getD 2 zero := by decide +kernel

private theorem source_92_3 : sourceChunk .c4 92 3 =
    source_92_data.getD 3 zero := by decide +kernel

private theorem source_92_4 : sourceChunk .c4 92 4 =
    source_92_data.getD 4 zero := by decide +kernel

private theorem source_92_5 : sourceChunk .c4 92 5 =
    source_92_data.getD 5 zero := by decide +kernel

private theorem source_92_chunks (b : Fin 6) : sourceChunk .c4 92 b =
    source_92_data.getD b.val zero := by
  fin_cases b
  · exact source_92_0
  · exact source_92_1
  · exact source_92_2
  · exact source_92_3
  · exact source_92_4
  · exact source_92_5

private theorem source_92 : pack 2 (original .c4 92) = (⟨43338875703557187130565852950182801450571183670901508357629045887624625086260975070573792327061462237374791295273654335529837923374748616659725222687492322617303605724502333498586109347043347303474589970763410517360345884734913545293769645195169225433412996425739619881072091871977955843290459351381559340046409814016876637050634240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 92 =
    (fun b => source_92_data.getD b.val zero) from funext source_92_chunks]
  decide +kernel

theorem orbit_c4_step_92 : checkStep 2 (original .c4) witness_c4 92 = true := by
  unfold checkStep
  rw [source_92]
  decide +kernel

private def source_93_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨43339989999791188047549051130971345202283426875031198165739751527049640792161216991274713379161904146061105351711047097437294832403658291693270060603030555563582447907768738241100112067699297841856813485315663473750163141253773823306736283265598270953884310292093443375240203733230198969057747735050843292118562238146429462748594176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_93_0 : sourceChunk .c4 93 0 =
    source_93_data.getD 0 zero := by decide +kernel

private theorem source_93_1 : sourceChunk .c4 93 1 =
    source_93_data.getD 1 zero := by decide +kernel

private theorem source_93_2 : sourceChunk .c4 93 2 =
    source_93_data.getD 2 zero := by decide +kernel

private theorem source_93_3 : sourceChunk .c4 93 3 =
    source_93_data.getD 3 zero := by decide +kernel

private theorem source_93_4 : sourceChunk .c4 93 4 =
    source_93_data.getD 4 zero := by decide +kernel

private theorem source_93_5 : sourceChunk .c4 93 5 =
    source_93_data.getD 5 zero := by decide +kernel

private theorem source_93_chunks (b : Fin 6) : sourceChunk .c4 93 b =
    source_93_data.getD b.val zero := by
  fin_cases b
  · exact source_93_0
  · exact source_93_1
  · exact source_93_2
  · exact source_93_3
  · exact source_93_4
  · exact source_93_5

private theorem source_93 : pack 2 (original .c4 93) = (⟨43339989999791188047549051130971345202283426875031198165739751527049640792161216991274713379161904146061105351711047097437294832403658291693270060603030555563582447907768738241100112067699297841856813485315663473750163141253773823306736283265598270953884310292093443375240203733230198969057747735050843292118562238146429462748594176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 93 =
    (fun b => source_93_data.getD b.val zero) from funext source_93_chunks]
  decide +kernel

theorem orbit_c4_step_93 : checkStep 2 (original .c4) witness_c4 93 = true := by
  unfold checkStep
  rw [source_93]
  decide +kernel

private def source_94_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2837431295243005063706416039785373929831554506486537094642667649274612438239901052303257584613726577488803804818006903018401689611079603931254509426617680137487048451971997314748113188259425145934269215485285916680817542039054859404169705830983094679222533105042760287190380888914022081647786154587325917519219599754806551306045170384896, 0⟩ : Row), (⟨38242038839446173649126696329892862356114109635448753922828757301034241008085442084405636833897889775561220542093012476149390954167264268373781864684935445165375693628563859337095761376674555233033840999045573272216036764033904062365620452490899840331352943809597306454780092814117984960368217203981169417096565539137682361412870216541043341393920, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_94_0 : sourceChunk .c4 94 0 =
    source_94_data.getD 0 zero := by decide +kernel

private theorem source_94_1 : sourceChunk .c4 94 1 =
    source_94_data.getD 1 zero := by decide +kernel

private theorem source_94_2 : sourceChunk .c4 94 2 =
    source_94_data.getD 2 zero := by decide +kernel

private theorem source_94_3 : sourceChunk .c4 94 3 =
    source_94_data.getD 3 zero := by decide +kernel

private theorem source_94_4 : sourceChunk .c4 94 4 =
    source_94_data.getD 4 zero := by decide +kernel

private theorem source_94_5 : sourceChunk .c4 94 5 =
    source_94_data.getD 5 zero := by decide +kernel

private theorem source_94_chunks (b : Fin 6) : sourceChunk .c4 94 b =
    source_94_data.getD b.val zero := by
  fin_cases b
  · exact source_94_0
  · exact source_94_1
  · exact source_94_2
  · exact source_94_3
  · exact source_94_4
  · exact source_94_5

private theorem source_94 : pack 2 (original .c4 94) = (⟨38242038842283604944369701393599278395899483565280308429315294395676908657360054522645537886201147360174947119581816280967397857185665957984861468616189954591993373766050907789067758691422668421293266144979842487701322680714721604404675311895069546162336038488819839559822853101308365849282239285628955571683891456656901961167676767847088511778816, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 94 =
    (fun b => source_94_data.getD b.val zero) from funext source_94_chunks]
  decide +kernel

theorem orbit_c4_step_94 : checkStep 2 (original .c4) witness_c4 94 = true := by
  unfold checkStep
  rw [source_94]
  decide +kernel

private def source_95_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1637921124155962138735625259044733499887077738646346118946669325385188042780052685878586339039766871397458510075335749507093053767650657641884956029796558887208209929922658842082048083575636790123625209880133674256534675247642648252132473326747888379535517149263899271664408105286839413406094595902958333564035784642774605302940584630026240, 0⟩ : Row), (⟨38242213854878987809672442272181411414246688873807471195012319185144417818439091486904802712758186476911792124442332525937999155553739893515356677574845828992467919841464893159981426630647172428032771773885390725108117323147725306129635428176397571444852141482942786061686616398872748131522234022158512508853111929326566625885478586401077548023808, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_95_0 : sourceChunk .c4 95 0 =
    source_95_data.getD 0 zero := by decide +kernel

private theorem source_95_1 : sourceChunk .c4 95 1 =
    source_95_data.getD 1 zero := by decide +kernel

private theorem source_95_2 : sourceChunk .c4 95 2 =
    source_95_data.getD 2 zero := by decide +kernel

private theorem source_95_3 : sourceChunk .c4 95 3 =
    source_95_data.getD 3 zero := by decide +kernel

private theorem source_95_4 : sourceChunk .c4 95 4 =
    source_95_data.getD 4 zero := by decide +kernel

private theorem source_95_5 : sourceChunk .c4 95 5 =
    source_95_data.getD 5 zero := by decide +kernel

private theorem source_95_chunks (b : Fin 6) : sourceChunk .c4 95 b =
    source_95_data.getD b.val zero := by
  fin_cases b
  · exact source_95_0
  · exact source_95_1
  · exact source_95_2
  · exact source_95_3
  · exact source_95_4
  · exact source_95_5

private theorem source_95 : pack 2 (original .c4 95) = (⟨38242215492800111965634581007806670458980188760885209841358438131813743203627134266957488591344525516678663521900842601273748662646793661166014319459801858789026807049674823082640268712695256003669561897510600605241791579682400553772283680308870898192740521018459935325585888063280853418361647428253108411811445493362351268660083889341662178050048, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 95 =
    (fun b => source_95_data.getD b.val zero) from funext source_95_chunks]
  decide +kernel

theorem orbit_c4_step_95 : checkStep 2 (original .c4) witness_c4 95 = true := by
  unfold checkStep
  rw [source_95]
  decide +kernel

end Brent.Paper2.Orbit
