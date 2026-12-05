import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C4

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_96_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨49131102003173698239572183924537038724102877506528040773595817699386117525990087699296514407161472277332457012077196098239577235764508168939927589042025704420277849460845720550397294133727593604208131585942305782454560683361109897698002831588517281628140652280456360837777077314129163959264267982314843362481694024026223223672690551856590755889782430734745600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_96_0 : sourceChunk .c4 96 0 =
    source_96_data.getD 0 zero := by decide +kernel

private theorem source_96_1 : sourceChunk .c4 96 1 =
    source_96_data.getD 1 zero := by decide +kernel

private theorem source_96_2 : sourceChunk .c4 96 2 =
    source_96_data.getD 2 zero := by decide +kernel

private theorem source_96_3 : sourceChunk .c4 96 3 =
    source_96_data.getD 3 zero := by decide +kernel

private theorem source_96_4 : sourceChunk .c4 96 4 =
    source_96_data.getD 4 zero := by decide +kernel

private theorem source_96_5 : sourceChunk .c4 96 5 =
    source_96_data.getD 5 zero := by decide +kernel

private theorem source_96_chunks (b : Fin 6) : sourceChunk .c4 96 b =
    source_96_data.getD b.val zero := by
  fin_cases b
  · exact source_96_0
  · exact source_96_1
  · exact source_96_2
  · exact source_96_3
  · exact source_96_4
  · exact source_96_5

private theorem source_96 : pack 2 (original .c4 96) = (⟨49131102003173698239572183924537038724102877506528040773595817699386117525990087699296514407161472277332457012077196098239577235764508168939927589042025704420277849460845720550397294133727593604208131585942305782454560683361109897698002831588517281628140652280456360837777077314129163959264267982314843362481694024026223223672690551856590755889782430734745600, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 96 =
    (fun b => source_96_data.getD b.val zero) from funext source_96_chunks]
  decide +kernel

theorem orbit_c4_step_96 : checkStep 2 (original .c4) witness_c4 96 = true := by
  unfold checkStep
  rw [source_96]
  decide +kernel

private def source_97_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨49144167608644131772586611320273872384424470097917318766947721514840132686696343296537899649662844400587862269018299148467757278707590352893241553058510394706337192568757382911955425849662144569672279818319829430979383464924815313828856320206631507043550622750407002287125408626558618297542428977668999379747911978118695675358983657691341887708131756869681152, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_97_0 : sourceChunk .c4 97 0 =
    source_97_data.getD 0 zero := by decide +kernel

private theorem source_97_1 : sourceChunk .c4 97 1 =
    source_97_data.getD 1 zero := by decide +kernel

private theorem source_97_2 : sourceChunk .c4 97 2 =
    source_97_data.getD 2 zero := by decide +kernel

private theorem source_97_3 : sourceChunk .c4 97 3 =
    source_97_data.getD 3 zero := by decide +kernel

private theorem source_97_4 : sourceChunk .c4 97 4 =
    source_97_data.getD 4 zero := by decide +kernel

private theorem source_97_5 : sourceChunk .c4 97 5 =
    source_97_data.getD 5 zero := by decide +kernel

private theorem source_97_chunks (b : Fin 6) : sourceChunk .c4 97 b =
    source_97_data.getD b.val zero := by
  fin_cases b
  · exact source_97_0
  · exact source_97_1
  · exact source_97_2
  · exact source_97_3
  · exact source_97_4
  · exact source_97_5

private theorem source_97 : pack 2 (original .c4 97) = (⟨49144167608644131772586611320273872384424470097917318766947721514840132686696343296537899649662844400587862269018299148467757278707590352893241553058510394706337192568757382911955425849662144569672279818319829430979383464924815313828856320206631507043550622750407002287125408626558618297542428977668999379747911978118695675358983657691341887708131756869681152, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 97 =
    (fun b => source_97_data.getD b.val zero) from funext source_97_chunks]
  decide +kernel

theorem orbit_c4_step_97 : checkStep 2 (original .c4) witness_c4 97 = true := by
  unfold checkStep
  rw [source_97]
  decide +kernel

private def source_98_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4842725558978735551710272725326220190620858016093777136984461950896475002065108985693477794397119721313360003348109259494282867538787057850266136277596266035422166263495520826432796736631739326285064315031405310773694517913318297696242729229925579231437132128120053577595399409748936069220485781053396855612505945888180089031028574325185956725091855686769192837790312425324544, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_98_0 : sourceChunk .c4 98 0 =
    source_98_data.getD 0 zero := by decide +kernel

private theorem source_98_1 : sourceChunk .c4 98 1 =
    source_98_data.getD 1 zero := by decide +kernel

private theorem source_98_2 : sourceChunk .c4 98 2 =
    source_98_data.getD 2 zero := by decide +kernel

private theorem source_98_3 : sourceChunk .c4 98 3 =
    source_98_data.getD 3 zero := by decide +kernel

private theorem source_98_4 : sourceChunk .c4 98 4 =
    source_98_data.getD 4 zero := by decide +kernel

private theorem source_98_5 : sourceChunk .c4 98 5 =
    source_98_data.getD 5 zero := by decide +kernel

private theorem source_98_chunks (b : Fin 6) : sourceChunk .c4 98 b =
    source_98_data.getD b.val zero := by
  fin_cases b
  · exact source_98_0
  · exact source_98_1
  · exact source_98_2
  · exact source_98_3
  · exact source_98_4
  · exact source_98_5

private theorem source_98 : pack 2 (original .c4 98) = (⟨4842725558978735551710272725326220190620858016093777136984461950896475002065108985693477794397119721313360003348109259494282867538787057850266136277596266035422166263495520826432796736631739326285064315031405310773694517913318297696242729229925579231437132128120053577595399409748936069220485781053396855612505945888180089031028574325185956725091855686769192837790312425324544, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 98 =
    (fun b => source_98_data.getD b.val zero) from funext source_98_chunks]
  decide +kernel

theorem orbit_c4_step_98 : checkStep 2 (original .c4) witness_c4 98 = true := by
  unfold checkStep
  rw [source_98]
  decide +kernel

private def source_99_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4842731920149042963883154740500073398557283432671270743689256868605953791849582093670665036148732972518250063913969071651522931351950399629056481808603708167318020907678207688533298111772049011642929971823543996578367384593473819445308156434683415728001710634704083227686150939435436690231040160901822204764686341856174293107304489281243412677324561610612341066717046067167232, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_99_0 : sourceChunk .c4 99 0 =
    source_99_data.getD 0 zero := by decide +kernel

private theorem source_99_1 : sourceChunk .c4 99 1 =
    source_99_data.getD 1 zero := by decide +kernel

private theorem source_99_2 : sourceChunk .c4 99 2 =
    source_99_data.getD 2 zero := by decide +kernel

private theorem source_99_3 : sourceChunk .c4 99 3 =
    source_99_data.getD 3 zero := by decide +kernel

private theorem source_99_4 : sourceChunk .c4 99 4 =
    source_99_data.getD 4 zero := by decide +kernel

private theorem source_99_5 : sourceChunk .c4 99 5 =
    source_99_data.getD 5 zero := by decide +kernel

private theorem source_99_chunks (b : Fin 6) : sourceChunk .c4 99 b =
    source_99_data.getD b.val zero := by
  fin_cases b
  · exact source_99_0
  · exact source_99_1
  · exact source_99_2
  · exact source_99_3
  · exact source_99_4
  · exact source_99_5

private theorem source_99 : pack 2 (original .c4 99) = (⟨4842731920149042963883154740500073398557283432671270743689256868605953791849582093670665036148732972518250063913969071651522931351950399629056481808603708167318020907678207688533298111772049011642929971823543996578367384593473819445308156434683415728001710634704083227686150939435436690231040160901822204764686341856174293107304489281243412677324561610612341066717046067167232, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 99 =
    (fun b => source_99_data.getD b.val zero) from funext source_99_chunks]
  decide +kernel

theorem orbit_c4_step_99 : checkStep 2 (original .c4) witness_c4 99 = true := by
  unfold checkStep
  rw [source_99]
  decide +kernel

private def source_100_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1139772654680047681768202338656426777644082627778529180105014754246903661790856108405043806503750382317187339107170818193276211168511808027863029153938401310883169674047504160928765616661994685280194917032803825653843443528864242894785986701447213757857462788898273948210873885840582686406156024288447234854593285653741233897712496795153303797021142368520591470375582986935048883878135595008, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_100_0 : sourceChunk .c4 100 0 =
    source_100_data.getD 0 zero := by decide +kernel

private theorem source_100_1 : sourceChunk .c4 100 1 =
    source_100_data.getD 1 zero := by decide +kernel

private theorem source_100_2 : sourceChunk .c4 100 2 =
    source_100_data.getD 2 zero := by decide +kernel

private theorem source_100_3 : sourceChunk .c4 100 3 =
    source_100_data.getD 3 zero := by decide +kernel

private theorem source_100_4 : sourceChunk .c4 100 4 =
    source_100_data.getD 4 zero := by decide +kernel

private theorem source_100_5 : sourceChunk .c4 100 5 =
    source_100_data.getD 5 zero := by decide +kernel

private theorem source_100_chunks (b : Fin 6) : sourceChunk .c4 100 b =
    source_100_data.getD b.val zero := by
  fin_cases b
  · exact source_100_0
  · exact source_100_1
  · exact source_100_2
  · exact source_100_3
  · exact source_100_4
  · exact source_100_5

private theorem source_100 : pack 2 (original .c4 100) = (⟨1139772654680047681768202338656426777644082627778529180105014754246903661790856108405043806503750382317187339107170818193276211168511808027863029153938401310883169674047504160928765616661994685280194917032803825653843443528864242894785986701447213757857462788898273948210873885840582686406156024288447234854593285653741233897712496795153303797021142368520591470375582986935048883878135595008, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 100 =
    (fun b => source_100_data.getD b.val zero) from funext source_100_chunks]
  decide +kernel

theorem orbit_c4_step_100 : checkStep 2 (original .c4) witness_c4 100 = true := by
  unfold checkStep
  rw [source_100]
  decide +kernel

private def source_101_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨1139793195756563124386713243640791244234876380771687371339213791109728322464220162794275198122533831709674094613817030122067876149137741915979533079000885498737905012245439524407326066236808848971113141514010465316606199811533588397884051970577333671129986437524625721542285652812472419531103791881942609347994433559516885843517391837806494495739770725879935459484056666383288072436466057216, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_101_0 : sourceChunk .c4 101 0 =
    source_101_data.getD 0 zero := by decide +kernel

private theorem source_101_1 : sourceChunk .c4 101 1 =
    source_101_data.getD 1 zero := by decide +kernel

private theorem source_101_2 : sourceChunk .c4 101 2 =
    source_101_data.getD 2 zero := by decide +kernel

private theorem source_101_3 : sourceChunk .c4 101 3 =
    source_101_data.getD 3 zero := by decide +kernel

private theorem source_101_4 : sourceChunk .c4 101 4 =
    source_101_data.getD 4 zero := by decide +kernel

private theorem source_101_5 : sourceChunk .c4 101 5 =
    source_101_data.getD 5 zero := by decide +kernel

private theorem source_101_chunks (b : Fin 6) : sourceChunk .c4 101 b =
    source_101_data.getD b.val zero := by
  fin_cases b
  · exact source_101_0
  · exact source_101_1
  · exact source_101_2
  · exact source_101_3
  · exact source_101_4
  · exact source_101_5

private theorem source_101 : pack 2 (original .c4 101) = (⟨1139793195756563124386713243640791244234876380771687371339213791109728322464220162794275198122533831709674094613817030122067876149137741915979533079000885498737905012245439524407326066236808848971113141514010465316606199811533588397884051970577333671129986437524625721542285652812472419531103791881942609347994433559516885843517391837806494495739770725879935459484056666383288072436466057216, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 101 =
    (fun b => source_101_data.getD b.val zero) from funext source_101_chunks]
  decide +kernel

theorem orbit_c4_step_101 : checkStep 2 (original .c4) witness_c4 101 = true := by
  unfold checkStep
  rw [source_101]
  decide +kernel

private def source_102_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨76561447040530713177752419569859027859131350232828020862615263051515753384710946045700507477551518274880770007235477494903488961869127556258875227362835898125407900817874452509593954432986505701333455020552031369141365218883493380247477434384748908004038147927888053584576085860963679000552219186658091768630268071842436515817173896176485155831390082860082459118706387532079497586746713242665056737427456, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_102_0 : sourceChunk .c4 102 0 =
    source_102_data.getD 0 zero := by decide +kernel

private theorem source_102_1 : sourceChunk .c4 102 1 =
    source_102_data.getD 1 zero := by decide +kernel

private theorem source_102_2 : sourceChunk .c4 102 2 =
    source_102_data.getD 2 zero := by decide +kernel

private theorem source_102_3 : sourceChunk .c4 102 3 =
    source_102_data.getD 3 zero := by decide +kernel

private theorem source_102_4 : sourceChunk .c4 102 4 =
    source_102_data.getD 4 zero := by decide +kernel

private theorem source_102_5 : sourceChunk .c4 102 5 =
    source_102_data.getD 5 zero := by decide +kernel

private theorem source_102_chunks (b : Fin 6) : sourceChunk .c4 102 b =
    source_102_data.getD b.val zero := by
  fin_cases b
  · exact source_102_0
  · exact source_102_1
  · exact source_102_2
  · exact source_102_3
  · exact source_102_4
  · exact source_102_5

private theorem source_102 : pack 2 (original .c4 102) = (⟨76561447040530713177752419569859027859131350232828020862615263051515753384710946045700507477551518274880770007235477494903488961869127556258875227362835898125407900817874452509593954432986505701333455020552031369141365218883493380247477434384748908004038147927888053584576085860963679000552219186658091768630268071842436515817173896176485155831390082860082459118706387532079497586746713242665056737427456, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 102 =
    (fun b => source_102_data.getD b.val zero) from funext source_102_chunks]
  decide +kernel

theorem orbit_c4_step_102 : checkStep 2 (original .c4) witness_c4 102 = true := by
  unfold checkStep
  rw [source_102]
  decide +kernel

private def source_103_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨76565384135271884963533028249519787922486204912999426015247901717665099673617415158948750334777318569050056543434521639692063608836206295105685987560615104208293572463227579002788897062780274812646391159720221224934440671063124083999572685011338802090053345321495275874563416749362317110221498927016696415151632387662295481436862889365097321094441855298426403150022891413865899992685851123559058060083200, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_103_0 : sourceChunk .c4 103 0 =
    source_103_data.getD 0 zero := by decide +kernel

private theorem source_103_1 : sourceChunk .c4 103 1 =
    source_103_data.getD 1 zero := by decide +kernel

private theorem source_103_2 : sourceChunk .c4 103 2 =
    source_103_data.getD 2 zero := by decide +kernel

private theorem source_103_3 : sourceChunk .c4 103 3 =
    source_103_data.getD 3 zero := by decide +kernel

private theorem source_103_4 : sourceChunk .c4 103 4 =
    source_103_data.getD 4 zero := by decide +kernel

private theorem source_103_5 : sourceChunk .c4 103 5 =
    source_103_data.getD 5 zero := by decide +kernel

private theorem source_103_chunks (b : Fin 6) : sourceChunk .c4 103 b =
    source_103_data.getD b.val zero := by
  fin_cases b
  · exact source_103_0
  · exact source_103_1
  · exact source_103_2
  · exact source_103_3
  · exact source_103_4
  · exact source_103_5

private theorem source_103 : pack 2 (original .c4 103) = (⟨76565384135271884963533028249519787922486204912999426015247901717665099673617415158948750334777318569050056543434521639692063608836206295105685987560615104208293572463227579002788897062780274812646391159720221224934440671063124083999572685011338802090053345321495275874563416749362317110221498927016696415151632387662295481436862889365097321094441855298426403150022891413865899992685851123559058060083200, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 103 =
    (fun b => source_103_data.getD b.val zero) from funext source_103_chunks]
  decide +kernel

theorem orbit_c4_step_103 : checkStep 2 (original .c4) witness_c4 103 = true := by
  unfold checkStep
  rw [source_103]
  decide +kernel

private def source_104_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨54336280939204961561885130168264691104217181454957726233975314259999341815335595021659250540647290284534302600977947626629791193784473858952628843069923151777101132161792964121733349160202908020499546520855830054752036561168335189146831658967395635514039484822708752653209623710651608763707370714857165545805334712559202627035590952817279831464616994763470964893510686764026200490359875347069293339571830240943596896256, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_104_0 : sourceChunk .c4 104 0 =
    source_104_data.getD 0 zero := by decide +kernel

private theorem source_104_1 : sourceChunk .c4 104 1 =
    source_104_data.getD 1 zero := by decide +kernel

private theorem source_104_2 : sourceChunk .c4 104 2 =
    source_104_data.getD 2 zero := by decide +kernel

private theorem source_104_3 : sourceChunk .c4 104 3 =
    source_104_data.getD 3 zero := by decide +kernel

private theorem source_104_4 : sourceChunk .c4 104 4 =
    source_104_data.getD 4 zero := by decide +kernel

private theorem source_104_5 : sourceChunk .c4 104 5 =
    source_104_data.getD 5 zero := by decide +kernel

private theorem source_104_chunks (b : Fin 6) : sourceChunk .c4 104 b =
    source_104_data.getD b.val zero := by
  fin_cases b
  · exact source_104_0
  · exact source_104_1
  · exact source_104_2
  · exact source_104_3
  · exact source_104_4
  · exact source_104_5

private theorem source_104 : pack 2 (original .c4 104) = (⟨54336280939204961561885130168264691104217181454957726233975314259999341815335595021659250540647290284534302600977947626629791193784473858952628843069923151777101132161792964121733349160202908020499546520855830054752036561168335189146831658967395635514039484822708752653209623710651608763707370714857165545805334712559202627035590952817279831464616994763470964893510686764026200490359875347069293339571830240943596896256, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 104 =
    (fun b => source_104_data.getD b.val zero) from funext source_104_chunks]
  decide +kernel

theorem orbit_c4_step_104 : checkStep 2 (original .c4) witness_c4 104 = true := by
  unfold checkStep
  rw [source_104]
  decide +kernel

private def source_105_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨54336466056818861814721910306197341496922892855972354022390893899304376835678369661870594261254170618370702533410857710658128394960995865571810032915571785215914501597248571777564256556197662013301315560668310810468712312286042970807985101343516954496127917665952524196201669677690670089285031095899091082749763665414246183112747664131049995431880697350793796242082650272417305072719351033760720010751042881225935028224, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_105_0 : sourceChunk .c4 105 0 =
    source_105_data.getD 0 zero := by decide +kernel

private theorem source_105_1 : sourceChunk .c4 105 1 =
    source_105_data.getD 1 zero := by decide +kernel

private theorem source_105_2 : sourceChunk .c4 105 2 =
    source_105_data.getD 2 zero := by decide +kernel

private theorem source_105_3 : sourceChunk .c4 105 3 =
    source_105_data.getD 3 zero := by decide +kernel

private theorem source_105_4 : sourceChunk .c4 105 4 =
    source_105_data.getD 4 zero := by decide +kernel

private theorem source_105_5 : sourceChunk .c4 105 5 =
    source_105_data.getD 5 zero := by decide +kernel

private theorem source_105_chunks (b : Fin 6) : sourceChunk .c4 105 b =
    source_105_data.getD b.val zero := by
  fin_cases b
  · exact source_105_0
  · exact source_105_1
  · exact source_105_2
  · exact source_105_3
  · exact source_105_4
  · exact source_105_5

private theorem source_105 : pack 2 (original .c4 105) = (⟨54336466056818861814721910306197341496922892855972354022390893899304376835678369661870594261254170618370702533410857710658128394960995865571810032915571785215914501597248571777564256556197662013301315560668310810468712312286042970807985101343516954496127917665952524196201669677690670089285031095899091082749763665414246183112747664131049995431880697350793796242082650272417305072719351033760720010751042881225935028224, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 105 =
    (fun b => source_105_data.getD b.val zero) from funext source_105_chunks]
  decide +kernel

theorem orbit_c4_step_105 : checkStep 2 (original .c4) witness_c4 105 = true := by
  unfold checkStep
  rw [source_105]
  decide +kernel

private def source_106_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨15123474388339135352379318102778896624006991229239673868675247341014103541911360170748744659210116290758074818209715779546260540973724271317752578669481818934257770717135837354927714263853872998136481551000016932796200669165122290632521204040957585270322472828216388268518811778288811061026215979864725982910066564648583038389080936315845615312298200729798862810299211136086018501031274650547678201863290854207205714256132909767327744, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_106_0 : sourceChunk .c4 106 0 =
    source_106_data.getD 0 zero := by decide +kernel

private theorem source_106_1 : sourceChunk .c4 106 1 =
    source_106_data.getD 1 zero := by decide +kernel

private theorem source_106_2 : sourceChunk .c4 106 2 =
    source_106_data.getD 2 zero := by decide +kernel

private theorem source_106_3 : sourceChunk .c4 106 3 =
    source_106_data.getD 3 zero := by decide +kernel

private theorem source_106_4 : sourceChunk .c4 106 4 =
    source_106_data.getD 4 zero := by decide +kernel

private theorem source_106_5 : sourceChunk .c4 106 5 =
    source_106_data.getD 5 zero := by decide +kernel

private theorem source_106_chunks (b : Fin 6) : sourceChunk .c4 106 b =
    source_106_data.getD b.val zero := by
  fin_cases b
  · exact source_106_0
  · exact source_106_1
  · exact source_106_2
  · exact source_106_3
  · exact source_106_4
  · exact source_106_5

private theorem source_106 : pack 2 (original .c4 106) = (⟨15123474388339135352379318102778896624006991229239673868675247341014103541911360170748744659210116290758074818209715779546260540973724271317752578669481818934257770717135837354927714263853872998136481551000016932796200669165122290632521204040957585270322472828216388268518811778288811061026215979864725982910066564648583038389080936315845615312298200729798862810299211136086018501031274650547678201863290854207205714256132909767327744, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 106 =
    (fun b => source_106_data.getD b.val zero) from funext source_106_chunks]
  decide +kernel

theorem orbit_c4_step_106 : checkStep 2 (original .c4) witness_c4 106 = true := by
  unfold checkStep
  rw [source_106]
  decide +kernel

private def source_107_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨15123525961631036820756639561837869926897618250852433015038348819154755212025332448289769908460331500535378779364150108181518481125502457413076722442837555133502900260704678347072649325478474832878709920037529040336871834610708045037433395678177282230469429348060160431864652807512338206013458770961754237260285968762905042722312864278268264390012994563231826222887380553145883603995131178118932357538486642502935351355307441782784000, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_107_0 : sourceChunk .c4 107 0 =
    source_107_data.getD 0 zero := by decide +kernel

private theorem source_107_1 : sourceChunk .c4 107 1 =
    source_107_data.getD 1 zero := by decide +kernel

private theorem source_107_2 : sourceChunk .c4 107 2 =
    source_107_data.getD 2 zero := by decide +kernel

private theorem source_107_3 : sourceChunk .c4 107 3 =
    source_107_data.getD 3 zero := by decide +kernel

private theorem source_107_4 : sourceChunk .c4 107 4 =
    source_107_data.getD 4 zero := by decide +kernel

private theorem source_107_5 : sourceChunk .c4 107 5 =
    source_107_data.getD 5 zero := by decide +kernel

private theorem source_107_chunks (b : Fin 6) : sourceChunk .c4 107 b =
    source_107_data.getD b.val zero := by
  fin_cases b
  · exact source_107_0
  · exact source_107_1
  · exact source_107_2
  · exact source_107_3
  · exact source_107_4
  · exact source_107_5

private theorem source_107 : pack 2 (original .c4 107) = (⟨15123525961631036820756639561837869926897618250852433015038348819154755212025332448289769908460331500535378779364150108181518481125502457413076722442837555133502900260704678347072649325478474832878709920037529040336871834610708045037433395678177282230469429348060160431864652807512338206013458770961754237260285968762905042722312864278268264390012994563231826222887380553145883603995131178118932357538486642502935351355307441782784000, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 107 =
    (fun b => source_107_data.getD b.val zero) from funext source_107_chunks]
  decide +kernel

theorem orbit_c4_step_107 : checkStep 2 (original .c4) witness_c4 107 = true := by
  unfold checkStep
  rw [source_107]
  decide +kernel

private def source_108_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4549173400290499470260951080127118692778275929295493818082750764581535223336970655090956866876711597334411430178474238447617965085282929724310634503376385078342468654800275715091954429940860270827742579686138666019434856302474148027375190754802815007683371974659953498301369673642718987904248228790138040933848297370571332759692823128102144691324343875704393322178422147831408055693018789543479029677388939105641557496930906215571237518353257988096, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_108_0 : sourceChunk .c4 108 0 =
    source_108_data.getD 0 zero := by decide +kernel

private theorem source_108_1 : sourceChunk .c4 108 1 =
    source_108_data.getD 1 zero := by decide +kernel

private theorem source_108_2 : sourceChunk .c4 108 2 =
    source_108_data.getD 2 zero := by decide +kernel

private theorem source_108_3 : sourceChunk .c4 108 3 =
    source_108_data.getD 3 zero := by decide +kernel

private theorem source_108_4 : sourceChunk .c4 108 4 =
    source_108_data.getD 4 zero := by decide +kernel

private theorem source_108_5 : sourceChunk .c4 108 5 =
    source_108_data.getD 5 zero := by decide +kernel

private theorem source_108_chunks (b : Fin 6) : sourceChunk .c4 108 b =
    source_108_data.getD b.val zero := by
  fin_cases b
  · exact source_108_0
  · exact source_108_1
  · exact source_108_2
  · exact source_108_3
  · exact source_108_4
  · exact source_108_5

private theorem source_108 : pack 2 (original .c4 108) = (⟨4549173400290499470260951080127118692778275929295493818082750764581535223336970655090956866876711597334411430178474238447617965085282929724310634503376385078342468654800275715091954429940860270827742579686138666019434856302474148027375190754802815007683371974659953498301369673642718987904248228790138040933848297370571332759692823128102144691324343875704393322178422147831408055693018789543479029677388939105641557496930906215571237518353257988096, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 108 =
    (fun b => source_108_data.getD b.val zero) from funext source_108_chunks]
  decide +kernel

theorem orbit_c4_step_108 : checkStep 2 (original .c4) witness_c4 108 = true := by
  unfold checkStep
  rw [source_108]
  decide +kernel

private def source_109_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4549179548710660512044494332031668849165862306521244045335964968400317774554031631424856514598882229920315026915657431976643350320355255355884342128663598727234574158829975988064310135891905762682511595676910273359535784843983033817997663139268662578595963487570409528664428660824194385182941594831347374240064980409068055066712988120789862861641429686078622996190322981617226830249811347545682299314261475730179916996979118325401207699493418434560, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_109_0 : sourceChunk .c4 109 0 =
    source_109_data.getD 0 zero := by decide +kernel

private theorem source_109_1 : sourceChunk .c4 109 1 =
    source_109_data.getD 1 zero := by decide +kernel

private theorem source_109_2 : sourceChunk .c4 109 2 =
    source_109_data.getD 2 zero := by decide +kernel

private theorem source_109_3 : sourceChunk .c4 109 3 =
    source_109_data.getD 3 zero := by decide +kernel

private theorem source_109_4 : sourceChunk .c4 109 4 =
    source_109_data.getD 4 zero := by decide +kernel

private theorem source_109_5 : sourceChunk .c4 109 5 =
    source_109_data.getD 5 zero := by decide +kernel

private theorem source_109_chunks (b : Fin 6) : sourceChunk .c4 109 b =
    source_109_data.getD b.val zero := by
  fin_cases b
  · exact source_109_0
  · exact source_109_1
  · exact source_109_2
  · exact source_109_3
  · exact source_109_4
  · exact source_109_5

private theorem source_109 : pack 2 (original .c4 109) = (⟨4549179548710660512044494332031668849165862306521244045335964968400317774554031631424856514598882229920315026915657431976643350320355255355884342128663598727234574158829975988064310135891905762682511595676910273359535784843983033817997663139268662578595963487570409528664428660824194385182941594831347374240064980409068055066712988120789862861641429686078622996190322981617226830249811347545682299314261475730179916996979118325401207699493418434560, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 109 =
    (fun b => source_109_data.getD b.val zero) from funext source_109_chunks]
  decide +kernel

theorem orbit_c4_step_109 : checkStep 2 (original .c4) witness_c4 109 = true := by
  unfold checkStep
  rw [source_109]
  decide +kernel

private def source_110_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨335401456431025495524188809870185704563073401855663550630224818612063591821011768572470835977968768564558250764981371260130754124252806490149260559653419951857947708890959492591655050929516864426257023387752575644128586569658549400398980860410324311164609565026123167333307195220265809027300299100780865198127187135206353166074493399509357953195220649778264352824752240277964060233691093128205126416001673947712246625544151870523322967195225507556753408, 0⟩ : Row), (⟨452043915394384941806613360667328014553871736305243879717434172136704690552594804983882507801870579474082165319189368695794936631566907238345360004183433704239441332311089410975001259150485585213136422282434596196410049101860129206152189775355912054409609253658114893016721450954686886789083283528565309642367629994528848061707757044282804322966619929722220216579433304690726680661804224383937052221148130527981399087722703395308763737491082071555472496175087616, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_110_0 : sourceChunk .c4 110 0 =
    source_110_data.getD 0 zero := by decide +kernel

private theorem source_110_1 : sourceChunk .c4 110 1 =
    source_110_data.getD 1 zero := by decide +kernel

private theorem source_110_2 : sourceChunk .c4 110 2 =
    source_110_data.getD 2 zero := by decide +kernel

private theorem source_110_3 : sourceChunk .c4 110 3 =
    source_110_data.getD 3 zero := by decide +kernel

private theorem source_110_4 : sourceChunk .c4 110 4 =
    source_110_data.getD 4 zero := by decide +kernel

private theorem source_110_5 : sourceChunk .c4 110 5 =
    source_110_data.getD 5 zero := by decide +kernel

private theorem source_110_chunks (b : Fin 6) : sourceChunk .c4 110 b =
    source_110_data.getD b.val zero := by
  fin_cases b
  · exact source_110_0
  · exact source_110_1
  · exact source_110_2
  · exact source_110_3
  · exact source_110_4
  · exact source_110_5

private theorem source_110 : pack 2 (original .c4 110) = (⟨452043915729786398237638856191516824424057440868317281573097722766929509164658396804894276374341415452050933883747619460776307891697661362598166494332694263892861284169037119865960751742140636142653286708691619584162624745988715775810739175754892914819933564822724458042844618287994082009349092555865608743148495192656035196914110210357297722475977882917440866357697657515478920939768284617628145349353256943983073035434950020852915608014405038750698003731841024, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 110 =
    (fun b => source_110_data.getD b.val zero) from funext source_110_chunks]
  decide +kernel

theorem orbit_c4_step_110 : checkStep 2 (original .c4) witness_c4 110 = true := by
  unfold checkStep
  rw [source_110]
  decide +kernel

private def source_111_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨452046547958224302543825602603569961393949298243779793828122391969801239263177572864593825487733602995535067958046301134153242553018572589314659313244930734000268171539663373835725542471949905821531337539652624029855021202795404739964874360548848938833295399638299217272977384936892842582083268161375694814510721302676050158235153947516957899371381761929393001667983957198349823445647874048636224044831087853120203740311746725176768338644402417160251077057052672, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_111_0 : sourceChunk .c4 111 0 =
    source_111_data.getD 0 zero := by decide +kernel

private theorem source_111_1 : sourceChunk .c4 111 1 =
    source_111_data.getD 1 zero := by decide +kernel

private theorem source_111_2 : sourceChunk .c4 111 2 =
    source_111_data.getD 2 zero := by decide +kernel

private theorem source_111_3 : sourceChunk .c4 111 3 =
    source_111_data.getD 3 zero := by decide +kernel

private theorem source_111_4 : sourceChunk .c4 111 4 =
    source_111_data.getD 4 zero := by decide +kernel

private theorem source_111_5 : sourceChunk .c4 111 5 =
    source_111_data.getD 5 zero := by decide +kernel

private theorem source_111_chunks (b : Fin 6) : sourceChunk .c4 111 b =
    source_111_data.getD b.val zero := by
  fin_cases b
  · exact source_111_0
  · exact source_111_1
  · exact source_111_2
  · exact source_111_3
  · exact source_111_4
  · exact source_111_5

private theorem source_111 : pack 2 (original .c4 111) = (⟨452046547958224302543825602603569961393949298243779793828122391969801239263177572864593825487733602995535067958046301134153242553018572589314659313244930734000268171539663373835725542471949905821531337539652624029855021202795404739964874360548848938833295399638299217272977384936892842582083268161375694814510721302676050158235153947516957899371381761929393001667983957198349823445647874048636224044831087853120203740311746725176768338644402417160251077057052672, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 111 =
    (fun b => source_111_data.getD b.val zero) from funext source_111_chunks]
  decide +kernel

theorem orbit_c4_step_111 : checkStep 2 (original .c4) witness_c4 111 = true := by
  unfold checkStep
  rw [source_111]
  decide +kernel

private def source_112_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨135158493627828479956639676153656263781633567956524380333719562235582005671072121902796113885184945415045505109549268722355461143886616829148353471980079531282423959236104445467646949373107760340600888390245716980159061965881979736753445642854096384426172187253252088998493658154635104018219922882224126314629932537872912087285329541096064211620487271497809445208048337237097545320004079988670145181063728634170091666798949065688039933793525830337309599102097353648521449832448, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_112_0 : sourceChunk .c4 112 0 =
    source_112_data.getD 0 zero := by decide +kernel

private theorem source_112_1 : sourceChunk .c4 112 1 =
    source_112_data.getD 1 zero := by decide +kernel

private theorem source_112_2 : sourceChunk .c4 112 2 =
    source_112_data.getD 2 zero := by decide +kernel

private theorem source_112_3 : sourceChunk .c4 112 3 =
    source_112_data.getD 3 zero := by decide +kernel

private theorem source_112_4 : sourceChunk .c4 112 4 =
    source_112_data.getD 4 zero := by decide +kernel

private theorem source_112_5 : sourceChunk .c4 112 5 =
    source_112_data.getD 5 zero := by decide +kernel

private theorem source_112_chunks (b : Fin 6) : sourceChunk .c4 112 b =
    source_112_data.getD b.val zero := by
  fin_cases b
  · exact source_112_0
  · exact source_112_1
  · exact source_112_2
  · exact source_112_3
  · exact source_112_4
  · exact source_112_5

private theorem source_112 : pack 2 (original .c4 112) = (⟨135158493627828479956639676153656263781633567956524380333719562235582005671072121902796113885184945415045505109549268722355461143886616829148353471980079531282423959236104445467646949373107760340600888390245716980159061965881979736753445642854096384426172187253252088998493658154635104018219922882224126314629932537872912087285329541096064211620487271497809445208048337237097545320004079988670145181063728634170091666798949065688039933793525830337309599102097353648521449832448, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 112 =
    (fun b => source_112_data.getD b.val zero) from funext source_112_chunks]
  decide +kernel

theorem orbit_c4_step_112 : checkStep 2 (original .c4) witness_c4 112 = true := by
  unfold checkStep
  rw [source_112]
  decide +kernel

private def source_113_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨135158737116372639743756653059802845875880955709163680717004855669517816148645865524001584859816192801969232356063596790689856371330109506440752006456273913449594408042771107063039434979004026635437556587845677719792263335236771642617805858093145458421806559810264280498830250441830570522795324240322614287554825488009135171450390724503339632524506705620668717214202017313690001527691055396575225642150628491659391182360702209826385103792892910471043308738355455722326765600768, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_113_0 : sourceChunk .c4 113 0 =
    source_113_data.getD 0 zero := by decide +kernel

private theorem source_113_1 : sourceChunk .c4 113 1 =
    source_113_data.getD 1 zero := by decide +kernel

private theorem source_113_2 : sourceChunk .c4 113 2 =
    source_113_data.getD 2 zero := by decide +kernel

private theorem source_113_3 : sourceChunk .c4 113 3 =
    source_113_data.getD 3 zero := by decide +kernel

private theorem source_113_4 : sourceChunk .c4 113 4 =
    source_113_data.getD 4 zero := by decide +kernel

private theorem source_113_5 : sourceChunk .c4 113 5 =
    source_113_data.getD 5 zero := by decide +kernel

private theorem source_113_chunks (b : Fin 6) : sourceChunk .c4 113 b =
    source_113_data.getD b.val zero := by
  fin_cases b
  · exact source_113_0
  · exact source_113_1
  · exact source_113_2
  · exact source_113_3
  · exact source_113_4
  · exact source_113_5

private theorem source_113 : pack 2 (original .c4 113) = (⟨135158737116372639743756653059802845875880955709163680717004855669517816148645865524001584859816192801969232356063596790689856371330109506440752006456273913449594408042771107063039434979004026635437556587845677719792263335236771642617805858093145458421806559810264280498830250441830570522795324240322614287554825488009135171450390724503339632524506705620668717214202017313690001527691055396575225642150628491659391182360702209826385103792892910471043308738355455722326765600768, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 113 =
    (fun b => source_113_data.getD b.val zero) from funext source_113_chunks]
  decide +kernel

theorem orbit_c4_step_113 : checkStep 2 (original .c4) witness_c4 113 = true := by
  unfold checkStep
  rw [source_113]
  decide +kernel

private def source_114_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨495361117493847248840145842233543195415652590825119540300801460207058052389761870734914219155101016707449775500402687974347266657925279280006073383063040443233762677782908491589804187352903475949999081969225956530166429881984256212151128507334183728451342734668929881614135890487741628390954987894357740649433854912584997218659794105923280088303825101635457649101275582928463080547105276303865852717485975516874576050357832411553252905652434248449649292688210805384851233321717076787724288, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_114_0 : sourceChunk .c4 114 0 =
    source_114_data.getD 0 zero := by decide +kernel

private theorem source_114_1 : sourceChunk .c4 114 1 =
    source_114_data.getD 1 zero := by decide +kernel

private theorem source_114_2 : sourceChunk .c4 114 2 =
    source_114_data.getD 2 zero := by decide +kernel

private theorem source_114_3 : sourceChunk .c4 114 3 =
    source_114_data.getD 3 zero := by decide +kernel

private theorem source_114_4 : sourceChunk .c4 114 4 =
    source_114_data.getD 4 zero := by decide +kernel

private theorem source_114_5 : sourceChunk .c4 114 5 =
    source_114_data.getD 5 zero := by decide +kernel

private theorem source_114_chunks (b : Fin 6) : sourceChunk .c4 114 b =
    source_114_data.getD b.val zero := by
  fin_cases b
  · exact source_114_0
  · exact source_114_1
  · exact source_114_2
  · exact source_114_3
  · exact source_114_4
  · exact source_114_5

private theorem source_114 : pack 2 (original .c4 114) = (⟨495361117493847248840145842233543195415652590825119540300801460207058052389761870734914219155101016707449775500402687974347266657925279280006073383063040443233762677782908491589804187352903475949999081969225956530166429881984256212151128507334183728451342734668929881614135890487741628390954987894357740649433854912584997218659794105923280088303825101635457649101275582928463080547105276303865852717485975516874576050357832411553252905652434248449649292688210805384851233321717076787724288, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 114 =
    (fun b => source_114_data.getD b.val zero) from funext source_114_chunks]
  decide +kernel

theorem orbit_c4_step_114 : checkStep 2 (original .c4) witness_c4 114 = true := by
  unfold checkStep
  rw [source_114]
  decide +kernel

private def source_115_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨497688636039024921444730367704318520913464495296110516011049658816792851323602772974204516253360889107607661188379659763370575993006414653390617560128968538463399970074815110382223898851843384728663441826548290017812845046579184233399773062181885794225629566247070083090883381052552140925256745627382163554735231063694414976495011306504937476143286720699409846759849451880402165224095869475509518503066510303681843504685104408257529874919289655642188340640309566163423940494072614347603968, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_115_0 : sourceChunk .c4 115 0 =
    source_115_data.getD 0 zero := by decide +kernel

private theorem source_115_1 : sourceChunk .c4 115 1 =
    source_115_data.getD 1 zero := by decide +kernel

private theorem source_115_2 : sourceChunk .c4 115 2 =
    source_115_data.getD 2 zero := by decide +kernel

private theorem source_115_3 : sourceChunk .c4 115 3 =
    source_115_data.getD 3 zero := by decide +kernel

private theorem source_115_4 : sourceChunk .c4 115 4 =
    source_115_data.getD 4 zero := by decide +kernel

private theorem source_115_5 : sourceChunk .c4 115 5 =
    source_115_data.getD 5 zero := by decide +kernel

private theorem source_115_chunks (b : Fin 6) : sourceChunk .c4 115 b =
    source_115_data.getD b.val zero := by
  fin_cases b
  · exact source_115_0
  · exact source_115_1
  · exact source_115_2
  · exact source_115_3
  · exact source_115_4
  · exact source_115_5

private theorem source_115 : pack 2 (original .c4 115) = (⟨497688636039024921444730367704318520913464495296110516011049658816792851323602772974204516253360889107607661188379659763370575993006414653390617560128968538463399970074815110382223898851843384728663441826548290017812845046579184233399773062181885794225629566247070083090883381052552140925256745627382163554735231063694414976495011306504937476143286720699409846759849451880402165224095869475509518503066510303681843504685104408257529874919289655642188340640309566163423940494072614347603968, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 115 =
    (fun b => source_115_data.getD b.val zero) from funext source_115_chunks]
  decide +kernel

theorem orbit_c4_step_115 : checkStep 2 (original .c4) witness_c4 115 = true := by
  unfold checkStep
  rw [source_115]
  decide +kernel

private def source_116_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨53700091522316545142827396058774575083909564659345946795202897584035748034546239775747603994878865123036504116591832225883918760015027781935142044612622942372125105749823878720179487686906424727641985758143531758617888815697848264445266010661657057443592524347032243868254252967124972024206182826707196674544047685914782300290966998320168091293088002602830383007984158916263208727954291914393978318859905612912597668366337678574941748461974400241990764022825881970420169649531645438234495499177106910216192, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_116_0 : sourceChunk .c4 116 0 =
    source_116_data.getD 0 zero := by decide +kernel

private theorem source_116_1 : sourceChunk .c4 116 1 =
    source_116_data.getD 1 zero := by decide +kernel

private theorem source_116_2 : sourceChunk .c4 116 2 =
    source_116_data.getD 2 zero := by decide +kernel

private theorem source_116_3 : sourceChunk .c4 116 3 =
    source_116_data.getD 3 zero := by decide +kernel

private theorem source_116_4 : sourceChunk .c4 116 4 =
    source_116_data.getD 4 zero := by decide +kernel

private theorem source_116_5 : sourceChunk .c4 116 5 =
    source_116_data.getD 5 zero := by decide +kernel

private theorem source_116_chunks (b : Fin 6) : sourceChunk .c4 116 b =
    source_116_data.getD b.val zero := by
  fin_cases b
  · exact source_116_0
  · exact source_116_1
  · exact source_116_2
  · exact source_116_3
  · exact source_116_4
  · exact source_116_5

private theorem source_116 : pack 2 (original .c4 116) = (⟨53700091522316545142827396058774575083909564659345946795202897584035748034546239775747603994878865123036504116591832225883918760015027781935142044612622942372125105749823878720179487686906424727641985758143531758617888815697848264445266010661657057443592524347032243868254252967124972024206182826707196674544047685914782300290966998320168091293088002602830383007984158916263208727954291914393978318859905612912597668366337678574941748461974400241990764022825881970420169649531645438234495499177106910216192, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 116 =
    (fun b => source_116_data.getD b.val zero) from funext source_116_chunks]
  decide +kernel

theorem orbit_c4_step_116 : checkStep 2 (original .c4) witness_c4 116 = true := by
  unfold checkStep
  rw [source_116]
  decide +kernel

private def source_117_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨53700418380381361556177644065568676821418825482392395865717550509284685581245119817395647405504620144716580000211171816844427316761596042321772362800754378990808011844960653747649295305500820119226102932775253660479737252455297506952349792839529312077197143314761824783455833746675271127424992111624524861730856727452163197600844151854003201586273284856740152620640430464038702842487843586241979523806546169331451856870318161047442719857006945026960395795728756354278415418093792682987810720749479081803776, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_117_0 : sourceChunk .c4 117 0 =
    source_117_data.getD 0 zero := by decide +kernel

private theorem source_117_1 : sourceChunk .c4 117 1 =
    source_117_data.getD 1 zero := by decide +kernel

private theorem source_117_2 : sourceChunk .c4 117 2 =
    source_117_data.getD 2 zero := by decide +kernel

private theorem source_117_3 : sourceChunk .c4 117 3 =
    source_117_data.getD 3 zero := by decide +kernel

private theorem source_117_4 : sourceChunk .c4 117 4 =
    source_117_data.getD 4 zero := by decide +kernel

private theorem source_117_5 : sourceChunk .c4 117 5 =
    source_117_data.getD 5 zero := by decide +kernel

private theorem source_117_chunks (b : Fin 6) : sourceChunk .c4 117 b =
    source_117_data.getD b.val zero := by
  fin_cases b
  · exact source_117_0
  · exact source_117_1
  · exact source_117_2
  · exact source_117_3
  · exact source_117_4
  · exact source_117_5

private theorem source_117 : pack 2 (original .c4 117) = (⟨53700418380381361556177644065568676821418825482392395865717550509284685581245119817395647405504620144716580000211171816844427316761596042321772362800754378990808011844960653747649295305500820119226102932775253660479737252455297506952349792839529312077197143314761824783455833746675271127424992111624524861730856727452163197600844151854003201586273284856740152620640430464038702842487843586241979523806546169331451856870318161047442719857006945026960395795728756354278415418093792682987810720749479081803776, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 117 =
    (fun b => source_117_data.getD b.val zero) from funext source_117_chunks]
  decide +kernel

theorem orbit_c4_step_117 : checkStep 2 (original .c4) witness_c4 117 = true := by
  unfold checkStep
  rw [source_117]
  decide +kernel

private def source_118_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨15115693734676403344281191086914274926665075577480123505426324146749882667361759280277987013227533201459088908980966074707245301961208237489354095481371084092464249055759440803603428083494151531333560964521261496597311136684386457798897470411423715004287796978455767035528375925931804194524732349885839602250914541272114621970038542789250410072725651490568790559705211140794072183675011023956937273302403727805905294810965865908018774920873133846135616517758433900368112683014333911971096686714556900126588921864236564480, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_118_0 : sourceChunk .c4 118 0 =
    source_118_data.getD 0 zero := by decide +kernel

private theorem source_118_1 : sourceChunk .c4 118 1 =
    source_118_data.getD 1 zero := by decide +kernel

private theorem source_118_2 : sourceChunk .c4 118 2 =
    source_118_data.getD 2 zero := by decide +kernel

private theorem source_118_3 : sourceChunk .c4 118 3 =
    source_118_data.getD 3 zero := by decide +kernel

private theorem source_118_4 : sourceChunk .c4 118 4 =
    source_118_data.getD 4 zero := by decide +kernel

private theorem source_118_5 : sourceChunk .c4 118 5 =
    source_118_data.getD 5 zero := by decide +kernel

private theorem source_118_chunks (b : Fin 6) : sourceChunk .c4 118 b =
    source_118_data.getD b.val zero := by
  fin_cases b
  · exact source_118_0
  · exact source_118_1
  · exact source_118_2
  · exact source_118_3
  · exact source_118_4
  · exact source_118_5

private theorem source_118 : pack 2 (original .c4 118) = (⟨15115693734676403344281191086914274926665075577480123505426324146749882667361759280277987013227533201459088908980966074707245301961208237489354095481371084092464249055759440803603428083494151531333560964521261496597311136684386457798897470411423715004287796978455767035528375925931804194524732349885839602250914541272114621970038542789250410072725651490568790559705211140794072183675011023956937273302403727805905294810965865908018774920873133846135616517758433900368112683014333911971096686714556900126588921864236564480, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 118 =
    (fun b => source_118_data.getD b.val zero) from funext source_118_chunks]
  decide +kernel

theorem orbit_c4_step_118 : checkStep 2 (original .c4) witness_c4 118 = true := by
  unfold checkStep
  rw [source_118]
  decide +kernel

private def source_119_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨15115719003535342118165327446308959189166999312805397937971499568910383839776874658178230752348176445127682424219853931050921328768592847521342489097724922245772497382692347524845837309962237436581940832043979817471702756419029508478413366915865693355330141133820206790640293317172078021068638448026184229091451840772355075956902681888821343571657303580964250159837869460077271008720384567014545163982537644590496522815139707706370952389826738208756975829557498970985910383313098642700928125599721861772425145510803800064, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_119_0 : sourceChunk .c4 119 0 =
    source_119_data.getD 0 zero := by decide +kernel

private theorem source_119_1 : sourceChunk .c4 119 1 =
    source_119_data.getD 1 zero := by decide +kernel

private theorem source_119_2 : sourceChunk .c4 119 2 =
    source_119_data.getD 2 zero := by decide +kernel

private theorem source_119_3 : sourceChunk .c4 119 3 =
    source_119_data.getD 3 zero := by decide +kernel

private theorem source_119_4 : sourceChunk .c4 119 4 =
    source_119_data.getD 4 zero := by decide +kernel

private theorem source_119_5 : sourceChunk .c4 119 5 =
    source_119_data.getD 5 zero := by decide +kernel

private theorem source_119_chunks (b : Fin 6) : sourceChunk .c4 119 b =
    source_119_data.getD b.val zero := by
  fin_cases b
  · exact source_119_0
  · exact source_119_1
  · exact source_119_2
  · exact source_119_3
  · exact source_119_4
  · exact source_119_5

private theorem source_119 : pack 2 (original .c4 119) = (⟨15115719003535342118165327446308959189166999312805397937971499568910383839776874658178230752348176445127682424219853931050921328768592847521342489097724922245772497382692347524845837309962237436581940832043979817471702756419029508478413366915865693355330141133820206790640293317172078021068638448026184229091451840772355075956902681888821343571657303580964250159837869460077271008720384567014545163982537644590496522815139707706370952389826738208756975829557498970985910383313098642700928125599721861772425145510803800064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 119 =
    (fun b => source_119_data.getD b.val zero) from funext source_119_chunks]
  decide +kernel

theorem orbit_c4_step_119 : checkStep 2 (original .c4) witness_c4 119 = true := by
  unfold checkStep
  rw [source_119]
  decide +kernel

end Brent.Paper2.Orbit
