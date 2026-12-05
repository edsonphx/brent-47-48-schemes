import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.AT47

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_96_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨8617647189994913897275538127079350819490847318472315330461303155294837903716546850991374350734767325479389500263947648619297317737206296387596141900690372375041669436680497911968836971430794160334482196500460470106005587271316879291979132821640078615430218636313704640722235159954069816249353912668904469107945092690626975779120690252741719797404918159520038912, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_96_0 : sourceChunk .at47 96 0 =
    source_96_data.getD 0 zero := by decide +kernel

private theorem source_96_1 : sourceChunk .at47 96 1 =
    source_96_data.getD 1 zero := by decide +kernel

private theorem source_96_2 : sourceChunk .at47 96 2 =
    source_96_data.getD 2 zero := by decide +kernel

private theorem source_96_3 : sourceChunk .at47 96 3 =
    source_96_data.getD 3 zero := by decide +kernel

private theorem source_96_4 : sourceChunk .at47 96 4 =
    source_96_data.getD 4 zero := by decide +kernel

private theorem source_96_5 : sourceChunk .at47 96 5 =
    source_96_data.getD 5 zero := by decide +kernel

private theorem source_96_chunks (b : Fin 6) : sourceChunk .at47 96 b =
    source_96_data.getD b.val zero := by
  fin_cases b
  · exact source_96_0
  · exact source_96_1
  · exact source_96_2
  · exact source_96_3
  · exact source_96_4
  · exact source_96_5

private theorem source_96 : pack 2 (original .at47 96) = (⟨8617647189994913897275538127079350819490847318472315330461303155294837903716546850991374350734767325479389500263947648619297317737206296387596141900690372375041669436680497911968836971430794160334482196500460470106005587271316879291979132821640078615430218636313704640722235159954069816249353912668904469107945092690626975779120690252741719797404918159520038912, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 96 =
    (fun b => source_96_data.getD b.val zero) from funext source_96_chunks]
  decide +kernel

theorem orbit_at47_step_96 : checkStep 2 (original .at47) witness_at47 96 = true := by
  unfold checkStep
  rw [source_96]
  decide +kernel

private def source_97_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨8617737631671545790675960435025348321618193541970953476465284564581405207603699284540981505250243928099871885440636560437566863687172343880707167223031366423836524299952057833242944366783826332943178230757950888205512618267469207956897472452028437251717428619635052458649274570234527308037129287432634131061473755593118199413854532576959577468920542909337436160, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_97_0 : sourceChunk .at47 97 0 =
    source_97_data.getD 0 zero := by decide +kernel

private theorem source_97_1 : sourceChunk .at47 97 1 =
    source_97_data.getD 1 zero := by decide +kernel

private theorem source_97_2 : sourceChunk .at47 97 2 =
    source_97_data.getD 2 zero := by decide +kernel

private theorem source_97_3 : sourceChunk .at47 97 3 =
    source_97_data.getD 3 zero := by decide +kernel

private theorem source_97_4 : sourceChunk .at47 97 4 =
    source_97_data.getD 4 zero := by decide +kernel

private theorem source_97_5 : sourceChunk .at47 97 5 =
    source_97_data.getD 5 zero := by decide +kernel

private theorem source_97_chunks (b : Fin 6) : sourceChunk .at47 97 b =
    source_97_data.getD b.val zero := by
  fin_cases b
  · exact source_97_0
  · exact source_97_1
  · exact source_97_2
  · exact source_97_3
  · exact source_97_4
  · exact source_97_5

private theorem source_97 : pack 2 (original .at47 97) = (⟨8617737631671545790675960435025348321618193541970953476465284564581405207603699284540981505250243928099871885440636560437566863687172343880707167223031366423836524299952057833242944366783826332943178230757950888205512618267469207956897472452028437251717428619635052458649274570234527308037129287432634131061473755593118199413854532576959577468920542909337436160, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 97 =
    (fun b => source_97_data.getD b.val zero) from funext source_97_chunks]
  decide +kernel

theorem orbit_at47_step_97 : checkStep 2 (original .at47) witness_at47 97 = true := by
  unfold checkStep
  rw [source_97]
  decide +kernel

private def source_98_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨59162244939251448775347947776121712918025836162260441387250699889986304659242143320042314963938634203418440833259435019712892845761587317733201703386159597508186628694020086591674880024411752986272939490545000689436310561499139767488208874069650493117045619492649361911261400516562582541936039433799794160794610185349955873502953999356164783596223222970601344336443499085824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_98_0 : sourceChunk .at47 98 0 =
    source_98_data.getD 0 zero := by decide +kernel

private theorem source_98_1 : sourceChunk .at47 98 1 =
    source_98_data.getD 1 zero := by decide +kernel

private theorem source_98_2 : sourceChunk .at47 98 2 =
    source_98_data.getD 2 zero := by decide +kernel

private theorem source_98_3 : sourceChunk .at47 98 3 =
    source_98_data.getD 3 zero := by decide +kernel

private theorem source_98_4 : sourceChunk .at47 98 4 =
    source_98_data.getD 4 zero := by decide +kernel

private theorem source_98_5 : sourceChunk .at47 98 5 =
    source_98_data.getD 5 zero := by decide +kernel

private theorem source_98_chunks (b : Fin 6) : sourceChunk .at47 98 b =
    source_98_data.getD b.val zero := by
  fin_cases b
  · exact source_98_0
  · exact source_98_1
  · exact source_98_2
  · exact source_98_3
  · exact source_98_4
  · exact source_98_5

private theorem source_98 : pack 2 (original .at47 98) = (⟨59162244939251448775347947776121712918025836162260441387250699889986304659242143320042314963938634203418440833259435019712892845761587317733201703386159597508186628694020086591674880024411752986272939490545000689436310561499139767488208874069650493117045619492649361911261400516562582541936039433799794160794610185349955873502953999356164783596223222970601344336443499085824, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 98 =
    (fun b => source_98_data.getD b.val zero) from funext source_98_chunks]
  decide +kernel

theorem orbit_at47_step_98 : checkStep 2 (original .at47) witness_at47 98 = true := by
  unfold checkStep
  rw [source_98]
  decide +kernel

private def source_99_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨59206734413431092452288027438864727175862077397873087887272953839251263924172759354117796825085135157095594203519166828472586350447043300243842756472395781788776183968473489328845387513742679459337503820840672724587719799523175091907676405502977714116908402114365354089334420199082794348588675172058517250416519446355538511498930222771688911975099440758876303266351610331136, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_99_0 : sourceChunk .at47 99 0 =
    source_99_data.getD 0 zero := by decide +kernel

private theorem source_99_1 : sourceChunk .at47 99 1 =
    source_99_data.getD 1 zero := by decide +kernel

private theorem source_99_2 : sourceChunk .at47 99 2 =
    source_99_data.getD 2 zero := by decide +kernel

private theorem source_99_3 : sourceChunk .at47 99 3 =
    source_99_data.getD 3 zero := by decide +kernel

private theorem source_99_4 : sourceChunk .at47 99 4 =
    source_99_data.getD 4 zero := by decide +kernel

private theorem source_99_5 : sourceChunk .at47 99 5 =
    source_99_data.getD 5 zero := by decide +kernel

private theorem source_99_chunks (b : Fin 6) : sourceChunk .at47 99 b =
    source_99_data.getD b.val zero := by
  fin_cases b
  · exact source_99_0
  · exact source_99_1
  · exact source_99_2
  · exact source_99_3
  · exact source_99_4
  · exact source_99_5

private theorem source_99 : pack 2 (original .at47 99) = (⟨59206734413431092452288027438864727175862077397873087887272953839251263924172759354117796825085135157095594203519166828472586350447043300243842756472395781788776183968473489328845387513742679459337503820840672724587719799523175091907676405502977714116908402114365354089334420199082794348588675172058517250416519446355538511498930222771688911975099440758876303266351610331136, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 99 =
    (fun b => source_99_data.getD b.val zero) from funext source_99_chunks]
  decide +kernel

theorem orbit_at47_step_99 : checkStep 2 (original .at47) witness_at47 99 = true := by
  unfold checkStep
  rw [source_99]
  decide +kernel

private def source_100_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨707739389237838271241057498220396505657905152021612227724727169177705340947687744189652880718570706994733599681389746740398390626732811261781103189754939958402348172420168005160251865567502151014541024735587285597073004582133471021693760182466118896309548413111164363980731111993814586022192903244817073340609523851296439716820610362257687956287111459418726571394566983756263984031875465216, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_100_0 : sourceChunk .at47 100 0 =
    source_100_data.getD 0 zero := by decide +kernel

private theorem source_100_1 : sourceChunk .at47 100 1 =
    source_100_data.getD 1 zero := by decide +kernel

private theorem source_100_2 : sourceChunk .at47 100 2 =
    source_100_data.getD 2 zero := by decide +kernel

private theorem source_100_3 : sourceChunk .at47 100 3 =
    source_100_data.getD 3 zero := by decide +kernel

private theorem source_100_4 : sourceChunk .at47 100 4 =
    source_100_data.getD 4 zero := by decide +kernel

private theorem source_100_5 : sourceChunk .at47 100 5 =
    source_100_data.getD 5 zero := by decide +kernel

private theorem source_100_chunks (b : Fin 6) : sourceChunk .at47 100 b =
    source_100_data.getD b.val zero := by
  fin_cases b
  · exact source_100_0
  · exact source_100_1
  · exact source_100_2
  · exact source_100_3
  · exact source_100_4
  · exact source_100_5

private theorem source_100 : pack 2 (original .at47 100) = (⟨707739389237838271241057498220396505657905152021612227724727169177705340947687744189652880718570706994733599681389746740398390626732811261781103189754939958402348172420168005160251865567502151014541024735587285597073004582133471021693760182466118896309548413111164363980731111993814586022192903244817073340609523851296439716820610362257687956287111459418726571394566983756263984031875465216, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 100 =
    (fun b => source_100_data.getD b.val zero) from funext source_100_chunks]
  decide +kernel

theorem orbit_at47_step_100 : checkStep 2 (original .at47) witness_at47 100 = true := by
  unfold checkStep
  rw [source_100]
  decide +kernel

private def source_101_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨707756324995987105886316984772179174445690096174213571436388959135017476975688334968539862988940414183711421394412838335213723513545430446735352700083891512890287312820883995024686960517960702539183677675987523947695884386452776155387934543622203868051873063094059473178239820102853806245136565030619722903973273560424147209984595894745689877693507867396222523624990965254686217270848389120, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_101_0 : sourceChunk .at47 101 0 =
    source_101_data.getD 0 zero := by decide +kernel

private theorem source_101_1 : sourceChunk .at47 101 1 =
    source_101_data.getD 1 zero := by decide +kernel

private theorem source_101_2 : sourceChunk .at47 101 2 =
    source_101_data.getD 2 zero := by decide +kernel

private theorem source_101_3 : sourceChunk .at47 101 3 =
    source_101_data.getD 3 zero := by decide +kernel

private theorem source_101_4 : sourceChunk .at47 101 4 =
    source_101_data.getD 4 zero := by decide +kernel

private theorem source_101_5 : sourceChunk .at47 101 5 =
    source_101_data.getD 5 zero := by decide +kernel

private theorem source_101_chunks (b : Fin 6) : sourceChunk .at47 101 b =
    source_101_data.getD b.val zero := by
  fin_cases b
  · exact source_101_0
  · exact source_101_1
  · exact source_101_2
  · exact source_101_3
  · exact source_101_4
  · exact source_101_5

private theorem source_101 : pack 2 (original .at47 101) = (⟨707756324995987105886316984772179174445690096174213571436388959135017476975688334968539862988940414183711421394412838335213723513545430446735352700083891512890287312820883995024686960517960702539183677675987523947695884386452776155387934543622203868051873063094059473178239820102853806245136565030619722903973273560424147209984595894745689877693507867396222523624990965254686217270848389120, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 101 =
    (fun b => source_101_data.getD b.val zero) from funext source_101_chunks]
  decide +kernel

theorem orbit_at47_step_101 : checkStep 2 (original .at47) witness_at47 101 = true := by
  unfold checkStep
  rw [source_101]
  decide +kernel

private def source_102_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨19264868576732014926804162710493590422338505306681102651280136994889823756506626219295383679356331583539549794323162300229913235300871728860100006282535848414475191619028722886337855637253966701076280971229578718206371582546080410428195224191373195979343847163152794115620967316723752826244971535402843708233994686283079729190808312156740664586047069773659214801849301243172274757903355246334431356518400, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_102_0 : sourceChunk .at47 102 0 =
    source_102_data.getD 0 zero := by decide +kernel

private theorem source_102_1 : sourceChunk .at47 102 1 =
    source_102_data.getD 1 zero := by decide +kernel

private theorem source_102_2 : sourceChunk .at47 102 2 =
    source_102_data.getD 2 zero := by decide +kernel

private theorem source_102_3 : sourceChunk .at47 102 3 =
    source_102_data.getD 3 zero := by decide +kernel

private theorem source_102_4 : sourceChunk .at47 102 4 =
    source_102_data.getD 4 zero := by decide +kernel

private theorem source_102_5 : sourceChunk .at47 102 5 =
    source_102_data.getD 5 zero := by decide +kernel

private theorem source_102_chunks (b : Fin 6) : sourceChunk .at47 102 b =
    source_102_data.getD b.val zero := by
  fin_cases b
  · exact source_102_0
  · exact source_102_1
  · exact source_102_2
  · exact source_102_3
  · exact source_102_4
  · exact source_102_5

private theorem source_102 : pack 2 (original .at47 102) = (⟨19264868576732014926804162710493590422338505306681102651280136994889823756506626219295383679356331583539549794323162300229913235300871728860100006282535848414475191619028722886337855637253966701076280971229578718206371582546080410428195224191373195979343847163152794115620967316723752826244971535402843708233994686283079729190808312156740664586047069773659214801849301243172274757903355246334431356518400, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 102 =
    (fun b => source_102_data.getD b.val zero) from funext source_102_chunks]
  decide +kernel

theorem orbit_at47_step_102 : checkStep 2 (original .at47) witness_at47 102 = true := by
  unfold checkStep
  rw [source_102]
  decide +kernel

private def source_103_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨19268165060783424252226204922852069879039307131454769527875232318835282919310674216875495198960901836267093321196564179922532241403461379020697165648148714564203956133219456768243291286430805866108579625380343086195277238655722162808154812402740006919591657809149556899677007078999245703478641310625394131003640630789937492409042726791365976925126281825753673084412588186576078735295879343832940192727040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_103_0 : sourceChunk .at47 103 0 =
    source_103_data.getD 0 zero := by decide +kernel

private theorem source_103_1 : sourceChunk .at47 103 1 =
    source_103_data.getD 1 zero := by decide +kernel

private theorem source_103_2 : sourceChunk .at47 103 2 =
    source_103_data.getD 2 zero := by decide +kernel

private theorem source_103_3 : sourceChunk .at47 103 3 =
    source_103_data.getD 3 zero := by decide +kernel

private theorem source_103_4 : sourceChunk .at47 103 4 =
    source_103_data.getD 4 zero := by decide +kernel

private theorem source_103_5 : sourceChunk .at47 103 5 =
    source_103_data.getD 5 zero := by decide +kernel

private theorem source_103_chunks (b : Fin 6) : sourceChunk .at47 103 b =
    source_103_data.getD b.val zero := by
  fin_cases b
  · exact source_103_0
  · exact source_103_1
  · exact source_103_2
  · exact source_103_3
  · exact source_103_4
  · exact source_103_5

private theorem source_103 : pack 2 (original .at47 103) = (⟨19268165060783424252226204922852069879039307131454769527875232318835282919310674216875495198960901836267093321196564179922532241403461379020697165648148714564203956133219456768243291286430805866108579625380343086195277238655722162808154812402740006919591657809149556899677007078999245703478641310625394131003640630789937492409042726791365976925126281825753673084412588186576078735295879343832940192727040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 103 =
    (fun b => source_103_data.getD b.val zero) from funext source_103_chunks]
  decide +kernel

theorem orbit_at47_step_103 : checkStep 2 (original .at47) witness_at47 103 = true := by
  unfold checkStep
  rw [source_103]
  decide +kernel

private def source_104_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨67554640463545628775125829264138974446826720951170760667745113941717418973721431586286793760029012804449448112573757152325840040909582733401207594140776621511050172604630618058887628191583926028480184812676898984922234007099082922974679551056078788886523833156841387463287432231173203396881176149916508999091426720286739013413732537539155991054584439028298801487687106681084789727222333636405847210410186804867666804736, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_104_0 : sourceChunk .at47 104 0 =
    source_104_data.getD 0 zero := by decide +kernel

private theorem source_104_1 : sourceChunk .at47 104 1 =
    source_104_data.getD 1 zero := by decide +kernel

private theorem source_104_2 : sourceChunk .at47 104 2 =
    source_104_data.getD 2 zero := by decide +kernel

private theorem source_104_3 : sourceChunk .at47 104 3 =
    source_104_data.getD 3 zero := by decide +kernel

private theorem source_104_4 : sourceChunk .at47 104 4 =
    source_104_data.getD 4 zero := by decide +kernel

private theorem source_104_5 : sourceChunk .at47 104 5 =
    source_104_data.getD 5 zero := by decide +kernel

private theorem source_104_chunks (b : Fin 6) : sourceChunk .at47 104 b =
    source_104_data.getD b.val zero := by
  fin_cases b
  · exact source_104_0
  · exact source_104_1
  · exact source_104_2
  · exact source_104_3
  · exact source_104_4
  · exact source_104_5

private theorem source_104 : pack 2 (original .at47 104) = (⟨67554640463545628775125829264138974446826720951170760667745113941717418973721431586286793760029012804449448112573757152325840040909582733401207594140776621511050172604630618058887628191583926028480184812676898984922234007099082922974679551056078788886523833156841387463287432231173203396881176149916508999091426720286739013413732537539155991054584439028298801487687106681084789727222333636405847210410186804867666804736, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 104 =
    (fun b => source_104_data.getD b.val zero) from funext source_104_chunks]
  decide +kernel

theorem orbit_at47_step_104 : checkStep 2 (original .at47) witness_at47 104 = true := by
  unfold checkStep
  rw [source_104]
  decide +kernel

private def source_105_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨67554641258397491394905226745488503555130267891355990080036505629661723667404358657797312765968688143057666735745991875430683518558528343438396196061093569299859698762037219723235706865228162806631769254469635177740349712827124203349790281926343276388117032096926823204183955571037085859689575611448788214532909168381483741546057246016486621961506014959710251181782493152782391474860639880200769890922918034722273624064, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_105_0 : sourceChunk .at47 105 0 =
    source_105_data.getD 0 zero := by decide +kernel

private theorem source_105_1 : sourceChunk .at47 105 1 =
    source_105_data.getD 1 zero := by decide +kernel

private theorem source_105_2 : sourceChunk .at47 105 2 =
    source_105_data.getD 2 zero := by decide +kernel

private theorem source_105_3 : sourceChunk .at47 105 3 =
    source_105_data.getD 3 zero := by decide +kernel

private theorem source_105_4 : sourceChunk .at47 105 4 =
    source_105_data.getD 4 zero := by decide +kernel

private theorem source_105_5 : sourceChunk .at47 105 5 =
    source_105_data.getD 5 zero := by decide +kernel

private theorem source_105_chunks (b : Fin 6) : sourceChunk .at47 105 b =
    source_105_data.getD b.val zero := by
  fin_cases b
  · exact source_105_0
  · exact source_105_1
  · exact source_105_2
  · exact source_105_3
  · exact source_105_4
  · exact source_105_5

private theorem source_105 : pack 2 (original .at47 105) = (⟨67554641258397491394905226745488503555130267891355990080036505629661723667404358657797312765968688143057666735745991875430683518558528343438396196061093569299859698762037219723235706865228162806631769254469635177740349712827124203349790281926343276388117032096926823204183955571037085859689575611448788214532909168381483741546057246016486621961506014959710251181782493152782391474860639880200769890922918034722273624064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 105 =
    (fun b => source_105_data.getD b.val zero) from funext source_105_chunks]
  decide +kernel

theorem orbit_at47_step_105 : checkStep 2 (original .at47) witness_at47 105 = true := by
  unfold checkStep
  rw [source_105]
  decide +kernel

private def source_106_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨22863235849710525970720509977574326240574621101250468588669326129562641565755102041192802201123236646693394182165029112089021758898263760956750759256945497528811509965940248094420782915664213140461020275878655271193091051812348192953065675330535420667245036160240165165436251382126032425429633514411957454204994688363089893399250852633011858438514492996150278565217312823855667951591758866563991975041864181860623428817032936425521152, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_106_0 : sourceChunk .at47 106 0 =
    source_106_data.getD 0 zero := by decide +kernel

private theorem source_106_1 : sourceChunk .at47 106 1 =
    source_106_data.getD 1 zero := by decide +kernel

private theorem source_106_2 : sourceChunk .at47 106 2 =
    source_106_data.getD 2 zero := by decide +kernel

private theorem source_106_3 : sourceChunk .at47 106 3 =
    source_106_data.getD 3 zero := by decide +kernel

private theorem source_106_4 : sourceChunk .at47 106 4 =
    source_106_data.getD 4 zero := by decide +kernel

private theorem source_106_5 : sourceChunk .at47 106 5 =
    source_106_data.getD 5 zero := by decide +kernel

private theorem source_106_chunks (b : Fin 6) : sourceChunk .at47 106 b =
    source_106_data.getD b.val zero := by
  fin_cases b
  · exact source_106_0
  · exact source_106_1
  · exact source_106_2
  · exact source_106_3
  · exact source_106_4
  · exact source_106_5

private theorem source_106 : pack 2 (original .at47 106) = (⟨22863235849710525970720509977574326240574621101250468588669326129562641565755102041192802201123236646693394182165029112089021758898263760956750759256945497528811509965940248094420782915664213140461020275878655271193091051812348192953065675330535420667245036160240165165436251382126032425429633514411957454204994688363089893399250852633011858438514492996150278565217312823855667951591758866563991975041864181860623428817032936425521152, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 106 =
    (fun b => source_106_data.getD b.val zero) from funext source_106_chunks]
  decide +kernel

theorem orbit_at47_step_106 : checkStep 2 (original .at47) witness_at47 106 = true := by
  unfold checkStep
  rw [source_106]
  decide +kernel

private def source_107_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨22863380909782362463541469532775590726227013320234134617197408572559973679062698432982309930929655977490837660558161436257043791498797061438067993339024033105026860991509136922498679896884455135873809813996863062196001208529938677911216335733364526696244117217143041836191447928095733245785426523012108100399460638780074250983191197818341622080417486391505579898398533559402408810584460153522229415985191361490755463934056137136013312, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_107_0 : sourceChunk .at47 107 0 =
    source_107_data.getD 0 zero := by decide +kernel

private theorem source_107_1 : sourceChunk .at47 107 1 =
    source_107_data.getD 1 zero := by decide +kernel

private theorem source_107_2 : sourceChunk .at47 107 2 =
    source_107_data.getD 2 zero := by decide +kernel

private theorem source_107_3 : sourceChunk .at47 107 3 =
    source_107_data.getD 3 zero := by decide +kernel

private theorem source_107_4 : sourceChunk .at47 107 4 =
    source_107_data.getD 4 zero := by decide +kernel

private theorem source_107_5 : sourceChunk .at47 107 5 =
    source_107_data.getD 5 zero := by decide +kernel

private theorem source_107_chunks (b : Fin 6) : sourceChunk .at47 107 b =
    source_107_data.getD b.val zero := by
  fin_cases b
  · exact source_107_0
  · exact source_107_1
  · exact source_107_2
  · exact source_107_3
  · exact source_107_4
  · exact source_107_5

private theorem source_107 : pack 2 (original .at47 107) = (⟨22863380909782362463541469532775590726227013320234134617197408572559973679062698432982309930929655977490837660558161436257043791498797061438067993339024033105026860991509136922498679896884455135873809813996863062196001208529938677911216335733364526696244117217143041836191447928095733245785426523012108100399460638780074250983191197818341622080417486391505579898398533559402408810584460153522229415985191361490755463934056137136013312, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 107 =
    (fun b => source_107_data.getD b.val zero) from funext source_107_chunks]
  decide +kernel

theorem orbit_at47_step_107 : checkStep 2 (original .at47) witness_at47 107 = true := by
  unfold checkStep
  rw [source_107]
  decide +kernel

private def source_108_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4143463858157542103436810361641858358308117669305525768293963802924021586359686223959780329698431038415403084864304431710490428864565616462108452612624243759503629811458355755904151473722934656974499777328167839506797027996221067410917294612486460322492581827755903584120723802069808438406055953958295378961433138922337820783773136065240264699334508551843050625097703290176511764208384196620297111542768186426551204704857829568082230595554654552064, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_108_0 : sourceChunk .at47 108 0 =
    source_108_data.getD 0 zero := by decide +kernel

private theorem source_108_1 : sourceChunk .at47 108 1 =
    source_108_data.getD 1 zero := by decide +kernel

private theorem source_108_2 : sourceChunk .at47 108 2 =
    source_108_data.getD 2 zero := by decide +kernel

private theorem source_108_3 : sourceChunk .at47 108 3 =
    source_108_data.getD 3 zero := by decide +kernel

private theorem source_108_4 : sourceChunk .at47 108 4 =
    source_108_data.getD 4 zero := by decide +kernel

private theorem source_108_5 : sourceChunk .at47 108 5 =
    source_108_data.getD 5 zero := by decide +kernel

private theorem source_108_chunks (b : Fin 6) : sourceChunk .at47 108 b =
    source_108_data.getD b.val zero := by
  fin_cases b
  · exact source_108_0
  · exact source_108_1
  · exact source_108_2
  · exact source_108_3
  · exact source_108_4
  · exact source_108_5

private theorem source_108 : pack 2 (original .at47 108) = (⟨4143463858157542103436810361641858358308117669305525768293963802924021586359686223959780329698431038415403084864304431710490428864565616462108452612624243759503629811458355755904151473722934656974499777328167839506797027996221067410917294612486460322492581827755903584120723802069808438406055953958295378961433138922337820783773136065240264699334508551843050625097703290176511764208384196620297111542768186426551204704857829568082230595554654552064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 108 =
    (fun b => source_108_data.getD b.val zero) from funext source_108_chunks]
  decide +kernel

theorem orbit_at47_step_108 : checkStep 2 (original .at47) witness_at47 108 = true := by
  unfold checkStep
  rw [source_108]
  decide +kernel

private def source_109_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨4143472024613453838428259523707307150163742388904703533340503036609004453198813537537334190912736102256409473239595233757398526733339811621744194816122872545872782927857903154278993722841861350327949551084066395972655242855682429026696263964961389262929610062518620760613977051766694112804895908635253148570515016400628859562991156238231284707451847147477667329337772138161416025264723963161634182072242912381507518540038274189871511553009057267712, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_109_0 : sourceChunk .at47 109 0 =
    source_109_data.getD 0 zero := by decide +kernel

private theorem source_109_1 : sourceChunk .at47 109 1 =
    source_109_data.getD 1 zero := by decide +kernel

private theorem source_109_2 : sourceChunk .at47 109 2 =
    source_109_data.getD 2 zero := by decide +kernel

private theorem source_109_3 : sourceChunk .at47 109 3 =
    source_109_data.getD 3 zero := by decide +kernel

private theorem source_109_4 : sourceChunk .at47 109 4 =
    source_109_data.getD 4 zero := by decide +kernel

private theorem source_109_5 : sourceChunk .at47 109 5 =
    source_109_data.getD 5 zero := by decide +kernel

private theorem source_109_chunks (b : Fin 6) : sourceChunk .at47 109 b =
    source_109_data.getD b.val zero := by
  fin_cases b
  · exact source_109_0
  · exact source_109_1
  · exact source_109_2
  · exact source_109_3
  · exact source_109_4
  · exact source_109_5

private theorem source_109 : pack 2 (original .at47 109) = (⟨4143472024613453838428259523707307150163742388904703533340503036609004453198813537537334190912736102256409473239595233757398526733339811621744194816122872545872782927857903154278993722841861350327949551084066395972655242855682429026696263964961389262929610062518620760613977051766694112804895908635253148570515016400628859562991156238231284707451847147477667329337772138161416025264723963161634182072242912381507518540038274189871511553009057267712, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 109 =
    (fun b => source_109_data.getD b.val zero) from funext source_109_chunks]
  decide +kernel

theorem orbit_at47_step_109 : checkStep 2 (original .at47) witness_at47 109 = true := by
  unfold checkStep
  rw [source_109]
  decide +kernel

private def source_110_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨26374501782259970542649651102945567045911613503764392768103871561610392739193123141421828401045338214329029114484850476950641408872003778330773144498890253567261002435257231341459802820233658660969966095646393305349163772328133480219282604423605976266007900844578721287443478382312568724573246559191305780489985099480074748557736919691810214865228747991142111077926799940158530063311084733324953772500131631917731811853451484916560323196519979658772480, 0⟩ : Row), (⟨109746891508977680119675719488349751479029636411589597028461766305095337776335765850777430907231454653865526101412503147689536319957338800685261919492585320433690744090496363383728236702062402268000901805449909287290504151000783138162731615788954647332053861599203876068822456240239660741894436420896500201189895688200641332368069890174915637436530296175340096515582863981541649588709120947170137810422750101334024479518716697713884223633015125011921725537910784, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_110_0 : sourceChunk .at47 110 0 =
    source_110_data.getD 0 zero := by decide +kernel

private theorem source_110_1 : sourceChunk .at47 110 1 =
    source_110_data.getD 1 zero := by decide +kernel

private theorem source_110_2 : sourceChunk .at47 110 2 =
    source_110_data.getD 2 zero := by decide +kernel

private theorem source_110_3 : sourceChunk .at47 110 3 =
    source_110_data.getD 3 zero := by decide +kernel

private theorem source_110_4 : sourceChunk .at47 110 4 =
    source_110_data.getD 4 zero := by decide +kernel

private theorem source_110_5 : sourceChunk .at47 110 5 =
    source_110_data.getD 5 zero := by decide +kernel

private theorem source_110_chunks (b : Fin 6) : sourceChunk .at47 110 b =
    source_110_data.getD b.val zero := by
  fin_cases b
  · exact source_110_0
  · exact source_110_1
  · exact source_110_2
  · exact source_110_3
  · exact source_110_4
  · exact source_110_5

private theorem source_110 : pack 2 (original .at47 110) = (⟨109746891535352181901935690030999402581975203457501210532226159073199209337946158589970554048653283054910864315741532262174386796907980209557265697823358464932580997657757365818985468043522205088234560466419875382936897456349946910490865096008237251755659837865211776913401177527683139124207005145469746760381201468690626431848144638732652557128340511040568844506724975059468449528867651010481222543747703873834156111436448509567335708549575448208441705196683264, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 110 =
    (fun b => source_110_data.getD b.val zero) from funext source_110_chunks]
  decide +kernel

theorem orbit_at47_step_110 : checkStep 2 (original .at47) witness_at47 110 = true := by
  unfold checkStep
  rw [source_110]
  decide +kernel

private def source_111_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨109768728713010339468727682443593118658969540515684563959841005304339188432101415770674850176534795363048077259630570732724368981549153368350445188348047358816401033594284477397052328069536212439363711971484421982880091529298255227636017179427317479712031544903602176102809005614701001994764912232432997284633078161580289164402618664135133920331881482456624985316623791369440121557356338118940373155370785794320843205066543184992459162895006446302295662711013376, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_111_0 : sourceChunk .at47 111 0 =
    source_111_data.getD 0 zero := by decide +kernel

private theorem source_111_1 : sourceChunk .at47 111 1 =
    source_111_data.getD 1 zero := by decide +kernel

private theorem source_111_2 : sourceChunk .at47 111 2 =
    source_111_data.getD 2 zero := by decide +kernel

private theorem source_111_3 : sourceChunk .at47 111 3 =
    source_111_data.getD 3 zero := by decide +kernel

private theorem source_111_4 : sourceChunk .at47 111 4 =
    source_111_data.getD 4 zero := by decide +kernel

private theorem source_111_5 : sourceChunk .at47 111 5 =
    source_111_data.getD 5 zero := by decide +kernel

private theorem source_111_chunks (b : Fin 6) : sourceChunk .at47 111 b =
    source_111_data.getD b.val zero := by
  fin_cases b
  · exact source_111_0
  · exact source_111_1
  · exact source_111_2
  · exact source_111_3
  · exact source_111_4
  · exact source_111_5

private theorem source_111 : pack 2 (original .at47 111) = (⟨109768728713010339468727682443593118658969540515684563959841005304339188432101415770674850176534795363048077259630570732724368981549153368350445188348047358816401033594284477397052328069536212439363711971484421982880091529298255227636017179427317479712031544903602176102809005614701001994764912232432997284633078161580289164402618664135133920331881482456624985316623791369440121557356338118940373155370785794320843205066543184992459162895006446302295662711013376, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 111 =
    (fun b => source_111_data.getD b.val zero) from funext source_111_chunks]
  decide +kernel

theorem orbit_at47_step_111 : checkStep 2 (original .at47) witness_at47 111 = true := by
  unfold checkStep
  rw [source_111]
  decide +kernel

private def source_112_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨10600666170418907021912938019246269913663712471777076214831788502135210747107121858099846169229812411000015104863856818247140755552937056174694064211677415986767386341335729771027356897702126717310869835036141764568610157290792954560769727939081395210304352823496964400044009671322785798282676733946226064841437934669768830227454334951576627014621316513965825020483444179978286957955329868704701097852528542407749538898944338309519524898231055248666872559345248435126132539392, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_112_0 : sourceChunk .at47 112 0 =
    source_112_data.getD 0 zero := by decide +kernel

private theorem source_112_1 : sourceChunk .at47 112 1 =
    source_112_data.getD 1 zero := by decide +kernel

private theorem source_112_2 : sourceChunk .at47 112 2 =
    source_112_data.getD 2 zero := by decide +kernel

private theorem source_112_3 : sourceChunk .at47 112 3 =
    source_112_data.getD 3 zero := by decide +kernel

private theorem source_112_4 : sourceChunk .at47 112 4 =
    source_112_data.getD 4 zero := by decide +kernel

private theorem source_112_5 : sourceChunk .at47 112 5 =
    source_112_data.getD 5 zero := by decide +kernel

private theorem source_112_chunks (b : Fin 6) : sourceChunk .at47 112 b =
    source_112_data.getD b.val zero := by
  fin_cases b
  · exact source_112_0
  · exact source_112_1
  · exact source_112_2
  · exact source_112_3
  · exact source_112_4
  · exact source_112_5

private theorem source_112 : pack 2 (original .at47 112) = (⟨10600666170418907021912938019246269913663712471777076214831788502135210747107121858099846169229812411000015104863856818247140755552937056174694064211677415986767386341335729771027356897702126717310869835036141764568610157290792954560769727939081395210304352823496964400044009671322785798282676733946226064841437934669768830227454334951576627014621316513965825020483444179978286957955329868704701097852528542407749538898944338309519524898231055248666872559345248435126132539392, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 112 =
    (fun b => source_112_data.getD b.val zero) from funext source_112_chunks]
  decide +kernel

theorem orbit_at47_step_112 : checkStep 2 (original .at47) witness_at47 112 = true := by
  unfold checkStep
  rw [source_112]
  decide +kernel

private def source_113_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨10600668371361955290876951824939627075934348279874256270966414790903437218999995386672653615395434984285557510346809464912089895522473046523607129241129941297397788472543417640607088143994990218750883723952173642870374613405002961864343740356214586335760657949742347872787081239189567546717688844178301773729556461187007806745621915464345829124992316586745947552303773976820167122686528079268640400379382862836379171252996365782295071392029525119111157246003147272328459583488, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_113_0 : sourceChunk .at47 113 0 =
    source_113_data.getD 0 zero := by decide +kernel

private theorem source_113_1 : sourceChunk .at47 113 1 =
    source_113_data.getD 1 zero := by decide +kernel

private theorem source_113_2 : sourceChunk .at47 113 2 =
    source_113_data.getD 2 zero := by decide +kernel

private theorem source_113_3 : sourceChunk .at47 113 3 =
    source_113_data.getD 3 zero := by decide +kernel

private theorem source_113_4 : sourceChunk .at47 113 4 =
    source_113_data.getD 4 zero := by decide +kernel

private theorem source_113_5 : sourceChunk .at47 113 5 =
    source_113_data.getD 5 zero := by decide +kernel

private theorem source_113_chunks (b : Fin 6) : sourceChunk .at47 113 b =
    source_113_data.getD b.val zero := by
  fin_cases b
  · exact source_113_0
  · exact source_113_1
  · exact source_113_2
  · exact source_113_3
  · exact source_113_4
  · exact source_113_5

private theorem source_113 : pack 2 (original .at47 113) = (⟨10600668371361955290876951824939627075934348279874256270966414790903437218999995386672653615395434984285557510346809464912089895522473046523607129241129941297397788472543417640607088143994990218750883723952173642870374613405002961864343740356214586335760657949742347872787081239189567546717688844178301773729556461187007806745621915464345829124992316586745947552303773976820167122686528079268640400379382862836379171252996365782295071392029525119111157246003147272328459583488, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 113 =
    (fun b => source_113_data.getD b.val zero) from funext source_113_chunks]
  decide +kernel

theorem orbit_at47_step_113 : checkStep 2 (original .at47) witness_at47 113 = true := by
  unfold checkStep
  rw [source_113]
  decide +kernel

private def source_114_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨143235124066843493862741869991583696734869356787528333979188075366508333359765237298987271800456797761954532729610418083717650270769003420629576708124280313421223504559831302645648796225986686618567856171961963067738366950560524187258298277207250721824640554940724582574638964473105636987312947879658969224525505342187606765866585350959402831374688103817144709608914994197895223467160490099694797626264101840948730082569191304364130118694603056533871382180807997786682652769527935192595955712, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_114_0 : sourceChunk .at47 114 0 =
    source_114_data.getD 0 zero := by decide +kernel

private theorem source_114_1 : sourceChunk .at47 114 1 =
    source_114_data.getD 1 zero := by decide +kernel

private theorem source_114_2 : sourceChunk .at47 114 2 =
    source_114_data.getD 2 zero := by decide +kernel

private theorem source_114_3 : sourceChunk .at47 114 3 =
    source_114_data.getD 3 zero := by decide +kernel

private theorem source_114_4 : sourceChunk .at47 114 4 =
    source_114_data.getD 4 zero := by decide +kernel

private theorem source_114_5 : sourceChunk .at47 114 5 =
    source_114_data.getD 5 zero := by decide +kernel

private theorem source_114_chunks (b : Fin 6) : sourceChunk .at47 114 b =
    source_114_data.getD b.val zero := by
  fin_cases b
  · exact source_114_0
  · exact source_114_1
  · exact source_114_2
  · exact source_114_3
  · exact source_114_4
  · exact source_114_5

private theorem source_114 : pack 2 (original .at47 114) = (⟨143235124066843493862741869991583696734869356787528333979188075366508333359765237298987271800456797761954532729610418083717650270769003420629576708124280313421223504559831302645648796225986686618567856171961963067738366950560524187258298277207250721824640554940724582574638964473105636987312947879658969224525505342187606765866585350959402831374688103817144709608914994197895223467160490099694797626264101840948730082569191304364130118694603056533871382180807997786682652769527935192595955712, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 114 =
    (fun b => source_114_data.getD b.val zero) from funext source_114_chunks]
  decide +kernel

theorem orbit_at47_step_114 : checkStep 2 (original .at47) witness_at47 114 = true := by
  unfold checkStep
  rw [source_114]
  decide +kernel

private def source_115_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨143235126903987466944754447904914901969483293087882859829325390464018974963885904381933892776623104015127775841408510132006454642651761810269109153440839903930350194819727501465513135084924494284781930024780703640502752217927801120470225441714294354999262140018507231965451380428080212008319352579156478630512416038858095911971711403951515288967270204858829256903002977083372946500115003022677330705761682184994330397874107124862046575671135399681560015860357181418807387569134788266352967680, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_115_0 : sourceChunk .at47 115 0 =
    source_115_data.getD 0 zero := by decide +kernel

private theorem source_115_1 : sourceChunk .at47 115 1 =
    source_115_data.getD 1 zero := by decide +kernel

private theorem source_115_2 : sourceChunk .at47 115 2 =
    source_115_data.getD 2 zero := by decide +kernel

private theorem source_115_3 : sourceChunk .at47 115 3 =
    source_115_data.getD 3 zero := by decide +kernel

private theorem source_115_4 : sourceChunk .at47 115 4 =
    source_115_data.getD 4 zero := by decide +kernel

private theorem source_115_5 : sourceChunk .at47 115 5 =
    source_115_data.getD 5 zero := by decide +kernel

private theorem source_115_chunks (b : Fin 6) : sourceChunk .at47 115 b =
    source_115_data.getD b.val zero := by
  fin_cases b
  · exact source_115_0
  · exact source_115_1
  · exact source_115_2
  · exact source_115_3
  · exact source_115_4
  · exact source_115_5

private theorem source_115 : pack 2 (original .at47 115) = (⟨143235126903987466944754447904914901969483293087882859829325390464018974963885904381933892776623104015127775841408510132006454642651761810269109153440839903930350194819727501465513135084924494284781930024780703640502752217927801120470225441714294354999262140018507231965451380428080212008319352579156478630512416038858095911971711403951515288967270204858829256903002977083372946500115003022677330705761682184994330397874107124862046575671135399681560015860357181418807387569134788266352967680, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 115 =
    (fun b => source_115_data.getD b.val zero) from funext source_115_chunks]
  decide +kernel

theorem orbit_at47_step_115 : checkStep 2 (original .at47) witness_at47 115 = true := by
  unfold checkStep
  rw [source_115]
  decide +kernel

private def source_116_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨27741998926922155687605140929333758122719960448068308186101119934783180960850058288281144322072679226864764812951420952175204223796450227922343847463067144881376632941790312963385676855227690154165869026975879651061598418779137016827335382653230393308867130926697843378154755355570954247660115978052433189459401265048238235797230396733511397363646750107034135897463399492291450228066890973151472741192834941122373831733854917514370844582876312082050925391231621210086224699815806551524976829657142167339008, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_116_0 : sourceChunk .at47 116 0 =
    source_116_data.getD 0 zero := by decide +kernel

private theorem source_116_1 : sourceChunk .at47 116 1 =
    source_116_data.getD 1 zero := by decide +kernel

private theorem source_116_2 : sourceChunk .at47 116 2 =
    source_116_data.getD 2 zero := by decide +kernel

private theorem source_116_3 : sourceChunk .at47 116 3 =
    source_116_data.getD 3 zero := by decide +kernel

private theorem source_116_4 : sourceChunk .at47 116 4 =
    source_116_data.getD 4 zero := by decide +kernel

private theorem source_116_5 : sourceChunk .at47 116 5 =
    source_116_data.getD 5 zero := by decide +kernel

private theorem source_116_chunks (b : Fin 6) : sourceChunk .at47 116 b =
    source_116_data.getD b.val zero := by
  fin_cases b
  · exact source_116_0
  · exact source_116_1
  · exact source_116_2
  · exact source_116_3
  · exact source_116_4
  · exact source_116_5

private theorem source_116 : pack 2 (original .at47 116) = (⟨27741998926922155687605140929333758122719960448068308186101119934783180960850058288281144322072679226864764812951420952175204223796450227922343847463067144881376632941790312963385676855227690154165869026975879651061598418779137016827335382653230393308867130926697843378154755355570954247660115978052433189459401265048238235797230396733511397363646750107034135897463399492291450228066890973151472741192834941122373831733854917514370844582876312082050925391231621210086224699815806551524976829657142167339008, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 116 =
    (fun b => source_116_data.getD b.val zero) from funext source_116_chunks]
  decide +kernel

theorem orbit_at47_step_116 : checkStep 2 (original .at47) witness_at47 116 = true := by
  unfold checkStep
  rw [source_116]
  decide +kernel

private def source_117_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨27742716583714533028554314458055808867012938096525429345197981773985257278713484794880968085977543425865735342391584377458782291289441031722870677215871975508306844820419229106772799004244653803708136579549791906512053001964215629626849945116270728124809983220604595440633241395908585185259217800986600383820051720143738654628581367722933120444739416298173867392429519501321936157453432416235181815473054656611360577514083166796303738566915012686637642476377825092529769203314199343631666240094148910645248, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_117_0 : sourceChunk .at47 117 0 =
    source_117_data.getD 0 zero := by decide +kernel

private theorem source_117_1 : sourceChunk .at47 117 1 =
    source_117_data.getD 1 zero := by decide +kernel

private theorem source_117_2 : sourceChunk .at47 117 2 =
    source_117_data.getD 2 zero := by decide +kernel

private theorem source_117_3 : sourceChunk .at47 117 3 =
    source_117_data.getD 3 zero := by decide +kernel

private theorem source_117_4 : sourceChunk .at47 117 4 =
    source_117_data.getD 4 zero := by decide +kernel

private theorem source_117_5 : sourceChunk .at47 117 5 =
    source_117_data.getD 5 zero := by decide +kernel

private theorem source_117_chunks (b : Fin 6) : sourceChunk .at47 117 b =
    source_117_data.getD b.val zero := by
  fin_cases b
  · exact source_117_0
  · exact source_117_1
  · exact source_117_2
  · exact source_117_3
  · exact source_117_4
  · exact source_117_5

private theorem source_117 : pack 2 (original .at47 117) = (⟨27742716583714533028554314458055808867012938096525429345197981773985257278713484794880968085977543425865735342391584377458782291289441031722870677215871975508306844820419229106772799004244653803708136579549791906512053001964215629626849945116270728124809983220604595440633241395908585185259217800986600383820051720143738654628581367722933120444739416298173867392429519501321936157453432416235181815473054656611360577514083166796303738566915012686637642476377825092529769203314199343631666240094148910645248, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 117 =
    (fun b => source_117_data.getD b.val zero) from funext source_117_chunks]
  decide +kernel

theorem orbit_at47_step_117 : checkStep 2 (original .at47) witness_at47 117 = true := by
  unfold checkStep
  rw [source_117]
  decide +kernel

private def source_118_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨38784827157391871205604854791424206010621279000002633809254681261011214100120532995381247430144448715190644511696778253452640125350288808134787950040042310889938025892106212450749700098082764323163463076301998702771301023290954314749948915271797499881650445145970737915270467033791646283634025838469200369824279551463901263287623140064969128057152584243382189275160503841030474946676519786592376445295056857652200529679118184251790401421367651015840877295723537754555705077868357853599952568878840125030863909215535104, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_118_0 : sourceChunk .at47 118 0 =
    source_118_data.getD 0 zero := by decide +kernel

private theorem source_118_1 : sourceChunk .at47 118 1 =
    source_118_data.getD 1 zero := by decide +kernel

private theorem source_118_2 : sourceChunk .at47 118 2 =
    source_118_data.getD 2 zero := by decide +kernel

private theorem source_118_3 : sourceChunk .at47 118 3 =
    source_118_data.getD 3 zero := by decide +kernel

private theorem source_118_4 : sourceChunk .at47 118 4 =
    source_118_data.getD 4 zero := by decide +kernel

private theorem source_118_5 : sourceChunk .at47 118 5 =
    source_118_data.getD 5 zero := by decide +kernel

private theorem source_118_chunks (b : Fin 6) : sourceChunk .at47 118 b =
    source_118_data.getD b.val zero := by
  fin_cases b
  · exact source_118_0
  · exact source_118_1
  · exact source_118_2
  · exact source_118_3
  · exact source_118_4
  · exact source_118_5

private theorem source_118 : pack 2 (original .at47 118) = (⟨38784827157391871205604854791424206010621279000002633809254681261011214100120532995381247430144448715190644511696778253452640125350288808134787950040042310889938025892106212450749700098082764323163463076301998702771301023290954314749948915271797499881650445145970737915270467033791646283634025838469200369824279551463901263287623140064969128057152584243382189275160503841030474946676519786592376445295056857652200529679118184251790401421367651015840877295723537754555705077868357853599952568878840125030863909215535104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 118 =
    (fun b => source_118_data.getD b.val zero) from funext source_118_chunks]
  decide +kernel

theorem orbit_at47_step_118 : checkStep 2 (original .at47) witness_at47 118 = true := by
  unfold checkStep
  rw [source_118]
  decide +kernel

private def source_119_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨38792041426219923603361813421502594283487295441731764407621610332398355284239429983879437832401174502065662104425493819909016026020397709525888368004273011560929585059077010377909061517955891649958915463658527360759111868628112311986404129662794799908524889596425712072237567295874012038522832885171741375741378098161173650418063110126067991217720141902292686548144425572656123578926114226709772617872353663279098512525882228108861989223202787841913370958918831982565762493787070848147247465899286341636272826672480256, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_119_0 : sourceChunk .at47 119 0 =
    source_119_data.getD 0 zero := by decide +kernel

private theorem source_119_1 : sourceChunk .at47 119 1 =
    source_119_data.getD 1 zero := by decide +kernel

private theorem source_119_2 : sourceChunk .at47 119 2 =
    source_119_data.getD 2 zero := by decide +kernel

private theorem source_119_3 : sourceChunk .at47 119 3 =
    source_119_data.getD 3 zero := by decide +kernel

private theorem source_119_4 : sourceChunk .at47 119 4 =
    source_119_data.getD 4 zero := by decide +kernel

private theorem source_119_5 : sourceChunk .at47 119 5 =
    source_119_data.getD 5 zero := by decide +kernel

private theorem source_119_chunks (b : Fin 6) : sourceChunk .at47 119 b =
    source_119_data.getD b.val zero := by
  fin_cases b
  · exact source_119_0
  · exact source_119_1
  · exact source_119_2
  · exact source_119_3
  · exact source_119_4
  · exact source_119_5

private theorem source_119 : pack 2 (original .at47 119) = (⟨38792041426219923603361813421502594283487295441731764407621610332398355284239429983879437832401174502065662104425493819909016026020397709525888368004273011560929585059077010377909061517955891649958915463658527360759111868628112311986404129662794799908524889596425712072237567295874012038522832885171741375741378098161173650418063110126067991217720141902292686548144425572656123578926114226709772617872353663279098512525882228108861989223202787841913370958918831982565762493787070848147247465899286341636272826672480256, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .at47 119 =
    (fun b => source_119_data.getD b.val zero) from funext source_119_chunks]
  decide +kernel

theorem orbit_at47_step_119 : checkStep 2 (original .at47) witness_at47 119 = true := by
  unfold checkStep
  rw [source_119]
  decide +kernel

end Brent.Paper2.Orbit
