import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C3

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_72_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨41616786297548480539056345622726920278264900299814671519503922530281501878662060969795342872094820179672048775532761011212708936469094092239555167429337129847540726214737703432764331655168, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_72_0 : sourceChunk .c3 72 0 =
    source_72_data.getD 0 zero := by decide +kernel

private theorem source_72_1 : sourceChunk .c3 72 1 =
    source_72_data.getD 1 zero := by decide +kernel

private theorem source_72_2 : sourceChunk .c3 72 2 =
    source_72_data.getD 2 zero := by decide +kernel

private theorem source_72_3 : sourceChunk .c3 72 3 =
    source_72_data.getD 3 zero := by decide +kernel

private theorem source_72_4 : sourceChunk .c3 72 4 =
    source_72_data.getD 4 zero := by decide +kernel

private theorem source_72_5 : sourceChunk .c3 72 5 =
    source_72_data.getD 5 zero := by decide +kernel

private theorem source_72_chunks (b : Fin 6) : sourceChunk .c3 72 b =
    source_72_data.getD b.val zero := by
  fin_cases b
  · exact source_72_0
  · exact source_72_1
  · exact source_72_2
  · exact source_72_3
  · exact source_72_4
  · exact source_72_5

private theorem source_72 : pack 2 (original .c3 72) = (⟨41616786297548480539056345622726920278264900299814671519503922530281501878662060969795342872094820179672048775532761011212708936469094092239555167429337129847540726214737703432764331655168, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 72 =
    (fun b => source_72_data.getD b.val zero) from funext source_72_chunks]
  decide +kernel

theorem orbit_c3_step_72 : checkStep 2 (original .c3) witness_c3 72 = true := by
  unfold checkStep
  rw [source_72]
  decide +kernel

private def source_73_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨41616808463138790458530116386891648425425339869143412855891430356348276063763177615312246025924318260386055250122814919695058070846528782268367829936764580170700408128226662210828542935040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_73_0 : sourceChunk .c3 73 0 =
    source_73_data.getD 0 zero := by decide +kernel

private theorem source_73_1 : sourceChunk .c3 73 1 =
    source_73_data.getD 1 zero := by decide +kernel

private theorem source_73_2 : sourceChunk .c3 73 2 =
    source_73_data.getD 2 zero := by decide +kernel

private theorem source_73_3 : sourceChunk .c3 73 3 =
    source_73_data.getD 3 zero := by decide +kernel

private theorem source_73_4 : sourceChunk .c3 73 4 =
    source_73_data.getD 4 zero := by decide +kernel

private theorem source_73_5 : sourceChunk .c3 73 5 =
    source_73_data.getD 5 zero := by decide +kernel

private theorem source_73_chunks (b : Fin 6) : sourceChunk .c3 73 b =
    source_73_data.getD b.val zero := by
  fin_cases b
  · exact source_73_0
  · exact source_73_1
  · exact source_73_2
  · exact source_73_3
  · exact source_73_4
  · exact source_73_5

private theorem source_73 : pack 2 (original .c3 73) = (⟨41616808463138790458530116386891648425425339869143412855891430356348276063763177615312246025924318260386055250122814919695058070846528782268367829936764580170700408128226662210828542935040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 73 =
    (fun b => source_73_data.getD b.val zero) from funext source_73_chunks]
  decide +kernel

theorem orbit_c3_step_73 : checkStep 2 (original .c3) witness_c3 73 = true := by
  unfold checkStep
  rw [source_73]
  decide +kernel

private def source_74_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨16330408382475206567394675391720148194548052723042614907196851079642788965169914522572293852997798542936437051447229609027358996739406203245136784828011201293307701435610490172673258103081194306563735552, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_74_0 : sourceChunk .c3 74 0 =
    source_74_data.getD 0 zero := by decide +kernel

private theorem source_74_1 : sourceChunk .c3 74 1 =
    source_74_data.getD 1 zero := by decide +kernel

private theorem source_74_2 : sourceChunk .c3 74 2 =
    source_74_data.getD 2 zero := by decide +kernel

private theorem source_74_3 : sourceChunk .c3 74 3 =
    source_74_data.getD 3 zero := by decide +kernel

private theorem source_74_4 : sourceChunk .c3 74 4 =
    source_74_data.getD 4 zero := by decide +kernel

private theorem source_74_5 : sourceChunk .c3 74 5 =
    source_74_data.getD 5 zero := by decide +kernel

private theorem source_74_chunks (b : Fin 6) : sourceChunk .c3 74 b =
    source_74_data.getD b.val zero := by
  fin_cases b
  · exact source_74_0
  · exact source_74_1
  · exact source_74_2
  · exact source_74_3
  · exact source_74_4
  · exact source_74_5

private theorem source_74 : pack 2 (original .c3 74) = (⟨16330408382475206567394675391720148194548052723042614907196851079642788965169914522572293852997798542936437051447229609027358996739406203245136784828011201293307701435610490172673258103081194306563735552, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 74 =
    (fun b => source_74_data.getD b.val zero) from funext source_74_chunks]
  decide +kernel

theorem orbit_c3_step_74 : checkStep 2 (original .c3) witness_c3 74 = true := by
  unfold checkStep
  rw [source_74]
  decide +kernel

private def source_75_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨16330577226615695720522416458010518902901506131002685569813590544706711762490177378463964644189601919565420688684739676943291871099881564107564253225898709905821376028033108791632836638140924845604470784, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_75_0 : sourceChunk .c3 75 0 =
    source_75_data.getD 0 zero := by decide +kernel

private theorem source_75_1 : sourceChunk .c3 75 1 =
    source_75_data.getD 1 zero := by decide +kernel

private theorem source_75_2 : sourceChunk .c3 75 2 =
    source_75_data.getD 2 zero := by decide +kernel

private theorem source_75_3 : sourceChunk .c3 75 3 =
    source_75_data.getD 3 zero := by decide +kernel

private theorem source_75_4 : sourceChunk .c3 75 4 =
    source_75_data.getD 4 zero := by decide +kernel

private theorem source_75_5 : sourceChunk .c3 75 5 =
    source_75_data.getD 5 zero := by decide +kernel

private theorem source_75_chunks (b : Fin 6) : sourceChunk .c3 75 b =
    source_75_data.getD b.val zero := by
  fin_cases b
  · exact source_75_0
  · exact source_75_1
  · exact source_75_2
  · exact source_75_3
  · exact source_75_4
  · exact source_75_5

private theorem source_75 : pack 2 (original .c3 75) = (⟨16330577226615695720522416458010518902901506131002685569813590544706711762490177378463964644189601919565420688684739676943291871099881564107564253225898709905821376028033108791632836638140924845604470784, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 75 =
    (fun b => source_75_data.getD b.val zero) from funext source_75_chunks]
  decide +kernel

theorem orbit_c3_step_75 : checkStep 2 (original .c3) witness_c3 75 = true := by
  unfold checkStep
  rw [source_75]
  decide +kernel

private def source_76_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3388789953448082681219208878027757168713261418835325984995107431216855939647860767977744955091491621224240788055562328975474572377136312038019915718976613218367811481514485717200725246338933242605075476918591406735360, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_76_0 : sourceChunk .c3 76 0 =
    source_76_data.getD 0 zero := by decide +kernel

private theorem source_76_1 : sourceChunk .c3 76 1 =
    source_76_data.getD 1 zero := by decide +kernel

private theorem source_76_2 : sourceChunk .c3 76 2 =
    source_76_data.getD 2 zero := by decide +kernel

private theorem source_76_3 : sourceChunk .c3 76 3 =
    source_76_data.getD 3 zero := by decide +kernel

private theorem source_76_4 : sourceChunk .c3 76 4 =
    source_76_data.getD 4 zero := by decide +kernel

private theorem source_76_5 : sourceChunk .c3 76 5 =
    source_76_data.getD 5 zero := by decide +kernel

private theorem source_76_chunks (b : Fin 6) : sourceChunk .c3 76 b =
    source_76_data.getD b.val zero := by
  fin_cases b
  · exact source_76_0
  · exact source_76_1
  · exact source_76_2
  · exact source_76_3
  · exact source_76_4
  · exact source_76_5

private theorem source_76 : pack 2 (original .c3 76) = (⟨3388789953448082681219208878027757168713261418835325984995107431216855939647860767977744955091491621224240788055562328975474572377136312038019915718976613218367811481514485717200725246338933242605075476918591406735360, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 76 =
    (fun b => source_76_data.getD b.val zero) from funext source_76_chunks]
  decide +kernel

theorem orbit_c3_step_76 : checkStep 2 (original .c3) witness_c3 76 = true := by
  unfold checkStep
  rw [source_76]
  decide +kernel

private def source_77_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3388836575277432793849810047951554462634549874418507018577106870240535405245515802261888903977453325412986484513546187277779353255873162500199297126171777910640967940085093016848346275336687628032066904202901154955264, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_77_0 : sourceChunk .c3 77 0 =
    source_77_data.getD 0 zero := by decide +kernel

private theorem source_77_1 : sourceChunk .c3 77 1 =
    source_77_data.getD 1 zero := by decide +kernel

private theorem source_77_2 : sourceChunk .c3 77 2 =
    source_77_data.getD 2 zero := by decide +kernel

private theorem source_77_3 : sourceChunk .c3 77 3 =
    source_77_data.getD 3 zero := by decide +kernel

private theorem source_77_4 : sourceChunk .c3 77 4 =
    source_77_data.getD 4 zero := by decide +kernel

private theorem source_77_5 : sourceChunk .c3 77 5 =
    source_77_data.getD 5 zero := by decide +kernel

private theorem source_77_chunks (b : Fin 6) : sourceChunk .c3 77 b =
    source_77_data.getD b.val zero := by
  fin_cases b
  · exact source_77_0
  · exact source_77_1
  · exact source_77_2
  · exact source_77_3
  · exact source_77_4
  · exact source_77_5

private theorem source_77 : pack 2 (original .c3 77) = (⟨3388836575277432793849810047951554462634549874418507018577106870240535405245515802261888903977453325412986484513546187277779353255873162500199297126171777910640967940085093016848346275336687628032066904202901154955264, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 77 =
    (fun b => source_77_data.getD b.val zero) from funext source_77_chunks]
  decide +kernel

theorem orbit_c3_step_77 : checkStep 2 (original .c3) witness_c3 77 = true := by
  unfold checkStep
  rw [source_77]
  decide +kernel

private def source_78_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨22685877758138473759671259117163348441336169217667067107466469026637226023975799668189178587994884721760357267176644683448869375018276996030445337603411736983886453758336741023271944754223612518609011756907121920691929088, 0⟩ : Row), (⟨12887113070855494090592114894464132538753448384269454291681584300020930759603714388488736792034663147049946983325795041262166435913062424147730900232275429378161979781423070505055913015496666778334702630025966781623622263923277824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_78_0 : sourceChunk .c3 78 0 =
    source_78_data.getD 0 zero := by decide +kernel

private theorem source_78_1 : sourceChunk .c3 78 1 =
    source_78_data.getD 1 zero := by decide +kernel

private theorem source_78_2 : sourceChunk .c3 78 2 =
    source_78_data.getD 2 zero := by decide +kernel

private theorem source_78_3 : sourceChunk .c3 78 3 =
    source_78_data.getD 3 zero := by decide +kernel

private theorem source_78_4 : sourceChunk .c3 78 4 =
    source_78_data.getD 4 zero := by decide +kernel

private theorem source_78_5 : sourceChunk .c3 78 5 =
    source_78_data.getD 5 zero := by decide +kernel

private theorem source_78_chunks (b : Fin 6) : sourceChunk .c3 78 b =
    source_78_data.getD b.val zero := by
  fin_cases b
  · exact source_78_0
  · exact source_78_1
  · exact source_78_2
  · exact source_78_3
  · exact source_78_4
  · exact source_78_5

private theorem source_78 : pack 2 (original .c3 78) = (⟨12887113093541371848730588654135391655916796825605623509348651407487399786240940412464536460223841735044831705086152308438811119361931799166007896262720766981573716765309524263392654038768611532558315148634978538530744184615206912, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 78 =
    (fun b => source_78_data.getD b.val zero) from funext source_78_chunks]
  decide +kernel

theorem orbit_c3_step_78 : checkStep 2 (original .c3) witness_c3 78 = true := by
  unfold checkStep
  rw [source_78]
  decide +kernel

private def source_79_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨17172535185452964944327848162126752755741794597162610363537200067775231462268090513283629102684210107660344946717053161655923643418532443999858516169567916630810602229512882526725636079092590910921285232225406980362875963441152, 0⟩ : Row), (⟨12887113070855494090592114894464132538753448384269454291681584300020930759603714388488736792034663147049946983325795041262166435913062424147730900232275429378161979781423070505055913015496666778334702630025966781623622263923277824, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_79_0 : sourceChunk .c3 79 0 =
    source_79_data.getD 0 zero := by decide +kernel

private theorem source_79_1 : sourceChunk .c3 79 1 =
    source_79_data.getD 1 zero := by decide +kernel

private theorem source_79_2 : sourceChunk .c3 79 2 =
    source_79_data.getD 2 zero := by decide +kernel

private theorem source_79_3 : sourceChunk .c3 79 3 =
    source_79_data.getD 3 zero := by decide +kernel

private theorem source_79_4 : sourceChunk .c3 79 4 =
    source_79_data.getD 4 zero := by decide +kernel

private theorem source_79_5 : sourceChunk .c3 79 5 =
    source_79_data.getD 5 zero := by decide +kernel

private theorem source_79_chunks (b : Fin 6) : sourceChunk .c3 79 b =
    source_79_data.getD b.val zero := by
  fin_cases b
  · exact source_79_0
  · exact source_79_1
  · exact source_79_2
  · exact source_79_3
  · exact source_79_4
  · exact source_79_5

private theorem source_79 : pack 2 (original .c3 79) = (⟨12904285606040947055536442742626259291509190178866616902045121500088705991065982479002020421137347357157607328272512094423822359556480956591730758748444997294792790383652583387582638651575759369245623915258192188603985139886718976, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 79 =
    (fun b => source_79_data.getD b.val zero) from funext source_79_chunks]
  decide +kernel

theorem orbit_c3_step_79 : checkStep 2 (original .c3) witness_c3 79 = true := by
  unfold checkStep
  rw [source_79]
  decide +kernel

private def source_80_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨58051733653074296231244982520379792802804066649112169441065561987447530346783390673796283253869750582409339643628962454071527559112841862161642607306065052520115643157112622499457230731457925056982164207471500292633290531914512926345110684172288, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_80_0 : sourceChunk .c3 80 0 =
    source_80_data.getD 0 zero := by decide +kernel

private theorem source_80_1 : sourceChunk .c3 80 1 =
    source_80_data.getD 1 zero := by decide +kernel

private theorem source_80_2 : sourceChunk .c3 80 2 =
    source_80_data.getD 2 zero := by decide +kernel

private theorem source_80_3 : sourceChunk .c3 80 3 =
    source_80_data.getD 3 zero := by decide +kernel

private theorem source_80_4 : sourceChunk .c3 80 4 =
    source_80_data.getD 4 zero := by decide +kernel

private theorem source_80_5 : sourceChunk .c3 80 5 =
    source_80_data.getD 5 zero := by decide +kernel

private theorem source_80_chunks (b : Fin 6) : sourceChunk .c3 80 b =
    source_80_data.getD b.val zero := by
  fin_cases b
  · exact source_80_0
  · exact source_80_1
  · exact source_80_2
  · exact source_80_3
  · exact source_80_4
  · exact source_80_5

private theorem source_80 : pack 2 (original .c3 80) = (⟨58051733653074296231244982520379792802804066649112169441065561987447530346783390673796283253869750582409339643628962454071527559112841862161642607306065052520115643157112622499457230731457925056982164207471500292633290531914512926345110684172288, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 80 =
    (fun b => source_80_data.getD b.val zero) from funext source_80_chunks]
  decide +kernel

theorem orbit_c3_step_80 : checkStep 2 (original .c3) witness_c3 80 = true := by
  unfold checkStep
  rw [source_80]
  decide +kernel

private def source_81_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨58051790528568575943905962313266813918061476829324944372154291662600837710519161321872741763257848810952096442035060493976653531771077594439281438141873475499559992534116182198832009826630092265501914588734705330958594949123378851135117433241600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_81_0 : sourceChunk .c3 81 0 =
    source_81_data.getD 0 zero := by decide +kernel

private theorem source_81_1 : sourceChunk .c3 81 1 =
    source_81_data.getD 1 zero := by decide +kernel

private theorem source_81_2 : sourceChunk .c3 81 2 =
    source_81_data.getD 2 zero := by decide +kernel

private theorem source_81_3 : sourceChunk .c3 81 3 =
    source_81_data.getD 3 zero := by decide +kernel

private theorem source_81_4 : sourceChunk .c3 81 4 =
    source_81_data.getD 4 zero := by decide +kernel

private theorem source_81_5 : sourceChunk .c3 81 5 =
    source_81_data.getD 5 zero := by decide +kernel

private theorem source_81_chunks (b : Fin 6) : sourceChunk .c3 81 b =
    source_81_data.getD b.val zero := by
  fin_cases b
  · exact source_81_0
  · exact source_81_1
  · exact source_81_2
  · exact source_81_3
  · exact source_81_4
  · exact source_81_5

private theorem source_81 : pack 2 (original .c3 81) = (⟨58051790528568575943905962313266813918061476829324944372154291662600837710519161321872741763257848810952096442035060493976653531771077594439281438141873475499559992534116182198832009826630092265501914588734705330958594949123378851135117433241600, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 81 =
    (fun b => source_81_data.getD b.val zero) from funext source_81_chunks]
  decide +kernel

theorem orbit_c3_step_81 : checkStep 2 (original .c3) witness_c3 81 = true := by
  unfold checkStep
  rw [source_81]
  decide +kernel

private def source_82_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨114264406155905943218747662450672045654767205049308470078147715120205127742483882388528636460660932873434981453571154433781518996594135705826043459659629020554676882821445832216921657902169445318755328882226942024099805880298336559494249509599461586305690894336, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_82_0 : sourceChunk .c3 82 0 =
    source_82_data.getD 0 zero := by decide +kernel

private theorem source_82_1 : sourceChunk .c3 82 1 =
    source_82_data.getD 1 zero := by decide +kernel

private theorem source_82_2 : sourceChunk .c3 82 2 =
    source_82_data.getD 2 zero := by decide +kernel

private theorem source_82_3 : sourceChunk .c3 82 3 =
    source_82_data.getD 3 zero := by decide +kernel

private theorem source_82_4 : sourceChunk .c3 82 4 =
    source_82_data.getD 4 zero := by decide +kernel

private theorem source_82_5 : sourceChunk .c3 82 5 =
    source_82_data.getD 5 zero := by decide +kernel

private theorem source_82_chunks (b : Fin 6) : sourceChunk .c3 82 b =
    source_82_data.getD b.val zero := by
  fin_cases b
  · exact source_82_0
  · exact source_82_1
  · exact source_82_2
  · exact source_82_3
  · exact source_82_4
  · exact source_82_5

private theorem source_82 : pack 2 (original .c3 82) = (⟨114264406155905943218747662450672045654767205049308470078147715120205127742483882388528636460660932873434981453571154433781518996594135705826043459659629020554676882821445832216921657902169445318755328882226942024099805880298336559494249509599461586305690894336, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 82 =
    (fun b => source_82_data.getD b.val zero) from funext source_82_chunks]
  decide +kernel

theorem orbit_c3_step_82 : checkStep 2 (original .c3) witness_c3 82 = true := by
  unfold checkStep
  rw [source_82]
  decide +kernel

private def source_83_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨114265406892266064689205347335636667762721200794277076159519617529425649940885309646842527384006028592328943175529907289790178831665022437616084855350049352968474902963713355252651185096416074296944449174388525620174835559177365106393329278461243325115430600704, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_83_0 : sourceChunk .c3 83 0 =
    source_83_data.getD 0 zero := by decide +kernel

private theorem source_83_1 : sourceChunk .c3 83 1 =
    source_83_data.getD 1 zero := by decide +kernel

private theorem source_83_2 : sourceChunk .c3 83 2 =
    source_83_data.getD 2 zero := by decide +kernel

private theorem source_83_3 : sourceChunk .c3 83 3 =
    source_83_data.getD 3 zero := by decide +kernel

private theorem source_83_4 : sourceChunk .c3 83 4 =
    source_83_data.getD 4 zero := by decide +kernel

private theorem source_83_5 : sourceChunk .c3 83 5 =
    source_83_data.getD 5 zero := by decide +kernel

private theorem source_83_chunks (b : Fin 6) : sourceChunk .c3 83 b =
    source_83_data.getD b.val zero := by
  fin_cases b
  · exact source_83_0
  · exact source_83_1
  · exact source_83_2
  · exact source_83_3
  · exact source_83_4
  · exact source_83_5

private theorem source_83 : pack 2 (original .c3 83) = (⟨114265406892266064689205347335636667762721200794277076159519617529425649940885309646842527384006028592328943175529907289790178831665022437616084855350049352968474902963713355252651185096416074296944449174388525620174835559177365106393329278461243325115430600704, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 83 =
    (fun b => source_83_data.getD b.val zero) from funext source_83_chunks]
  decide +kernel

theorem orbit_c3_step_83 : checkStep 2 (original .c3) witness_c3 83 = true := by
  unfold checkStep
  rw [source_83]
  decide +kernel

private def source_84_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨29998676662054942496843530904729130902464234798970166128914796403487223995468951053676630953909927523860398747636812462651696567642008907566628485215864364697571931230969261013811544156308923318396603941180354889658801527621133205165781985570575592698644383122762918367592448, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_84_0 : sourceChunk .c3 84 0 =
    source_84_data.getD 0 zero := by decide +kernel

private theorem source_84_1 : sourceChunk .c3 84 1 =
    source_84_data.getD 1 zero := by decide +kernel

private theorem source_84_2 : sourceChunk .c3 84 2 =
    source_84_data.getD 2 zero := by decide +kernel

private theorem source_84_3 : sourceChunk .c3 84 3 =
    source_84_data.getD 3 zero := by decide +kernel

private theorem source_84_4 : sourceChunk .c3 84 4 =
    source_84_data.getD 4 zero := by decide +kernel

private theorem source_84_5 : sourceChunk .c3 84 5 =
    source_84_data.getD 5 zero := by decide +kernel

private theorem source_84_chunks (b : Fin 6) : sourceChunk .c3 84 b =
    source_84_data.getD b.val zero := by
  fin_cases b
  · exact source_84_0
  · exact source_84_1
  · exact source_84_2
  · exact source_84_3
  · exact source_84_4
  · exact source_84_5

private theorem source_84 : pack 2 (original .c3 84) = (⟨29998676662054942496843530904729130902464234798970166128914796403487223995468951053676630953909927523860398747636812462651696567642008907566628485215864364697571931230969261013811544156308923318396603941180354889658801527621133205165781985570575592698644383122762918367592448, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 84 =
    (fun b => source_84_data.getD b.val zero) from funext source_84_chunks]
  decide +kernel

theorem orbit_c3_step_84 : checkStep 2 (original .c3) witness_c3 84 = true := by
  unfold checkStep
  rw [source_84]
  decide +kernel

private def source_85_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨29998941835098439305840622798505579657940983092421826237575032787898424037454808713928287827923872491585583289280537144671324115934665324043685920564987734715383144806734246387536139882550782703745847235264273126785321064441368816839462969866780725703588321690617644182405120, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_85_0 : sourceChunk .c3 85 0 =
    source_85_data.getD 0 zero := by decide +kernel

private theorem source_85_1 : sourceChunk .c3 85 1 =
    source_85_data.getD 1 zero := by decide +kernel

private theorem source_85_2 : sourceChunk .c3 85 2 =
    source_85_data.getD 2 zero := by decide +kernel

private theorem source_85_3 : sourceChunk .c3 85 3 =
    source_85_data.getD 3 zero := by decide +kernel

private theorem source_85_4 : sourceChunk .c3 85 4 =
    source_85_data.getD 4 zero := by decide +kernel

private theorem source_85_5 : sourceChunk .c3 85 5 =
    source_85_data.getD 5 zero := by decide +kernel

private theorem source_85_chunks (b : Fin 6) : sourceChunk .c3 85 b =
    source_85_data.getD b.val zero := by
  fin_cases b
  · exact source_85_0
  · exact source_85_1
  · exact source_85_2
  · exact source_85_3
  · exact source_85_4
  · exact source_85_5

private theorem source_85 : pack 2 (original .c3 85) = (⟨29998941835098439305840622798505579657940983092421826237575032787898424037454808713928287827923872491585583289280537144671324115934665324043685920564987734715383144806734246387536139882550782703745847235264273126785321064441368816839462969866780725703588321690617644182405120, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 85 =
    (fun b => source_85_data.getD b.val zero) from funext source_85_chunks]
  decide +kernel

theorem orbit_c3_step_85 : checkStep 2 (original .c3) witness_c3 85 = true := by
  unfold checkStep
  rw [source_85]
  decide +kernel

private def source_86_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7553004984412135896048218663117745096456257724055819630532635102893595908425011523394226482820417046745505739246729453670009659942245996024740170661079186381637736511386133163523845095032509048900969786199484281926383988677803865251223529083837087028929539808697689596935743533001685860352, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_86_0 : sourceChunk .c3 86 0 =
    source_86_data.getD 0 zero := by decide +kernel

private theorem source_86_1 : sourceChunk .c3 86 1 =
    source_86_data.getD 1 zero := by decide +kernel

private theorem source_86_2 : sourceChunk .c3 86 2 =
    source_86_data.getD 2 zero := by decide +kernel

private theorem source_86_3 : sourceChunk .c3 86 3 =
    source_86_data.getD 3 zero := by decide +kernel

private theorem source_86_4 : sourceChunk .c3 86 4 =
    source_86_data.getD 4 zero := by decide +kernel

private theorem source_86_5 : sourceChunk .c3 86 5 =
    source_86_data.getD 5 zero := by decide +kernel

private theorem source_86_chunks (b : Fin 6) : sourceChunk .c3 86 b =
    source_86_data.getD b.val zero := by
  fin_cases b
  · exact source_86_0
  · exact source_86_1
  · exact source_86_2
  · exact source_86_3
  · exact source_86_4
  · exact source_86_5

private theorem source_86 : pack 2 (original .c3 86) = (⟨7553004984412135896048218663117745096456257724055819630532635102893595908425011523394226482820417046745505739246729453670009659942245996024740170661079186381637736511386133163523845095032509048900969786199484281926383988677803865251223529083837087028929539808697689596935743533001685860352, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 86 =
    (fun b => source_86_data.getD b.val zero) from funext source_86_chunks]
  decide +kernel

theorem orbit_c3_step_86 : checkStep 2 (original .c3) witness_c3 86 = true := by
  unfold checkStep
  rw [source_86]
  decide +kernel

private def source_87_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨7553095346464205414725295179920094632771559349389287198648601719553329903927096898391016077791708801872209724175406416726037827306350725379864761134710660483167257215809039560168075496214804993461926810900682713817287990421048080814769685863754960768175887031489685677750551455947280089088, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_87_0 : sourceChunk .c3 87 0 =
    source_87_data.getD 0 zero := by decide +kernel

private theorem source_87_1 : sourceChunk .c3 87 1 =
    source_87_data.getD 1 zero := by decide +kernel

private theorem source_87_2 : sourceChunk .c3 87 2 =
    source_87_data.getD 2 zero := by decide +kernel

private theorem source_87_3 : sourceChunk .c3 87 3 =
    source_87_data.getD 3 zero := by decide +kernel

private theorem source_87_4 : sourceChunk .c3 87 4 =
    source_87_data.getD 4 zero := by decide +kernel

private theorem source_87_5 : sourceChunk .c3 87 5 =
    source_87_data.getD 5 zero := by decide +kernel

private theorem source_87_chunks (b : Fin 6) : sourceChunk .c3 87 b =
    source_87_data.getD b.val zero := by
  fin_cases b
  · exact source_87_0
  · exact source_87_1
  · exact source_87_2
  · exact source_87_3
  · exact source_87_4
  · exact source_87_5

private theorem source_87 : pack 2 (original .c3 87) = (⟨7553095346464205414725295179920094632771559349389287198648601719553329903927096898391016077791708801872209724175406416726037827306350725379864761134710660483167257215809039560168075496214804993461926810900682713817287990421048080814769685863754960768175887031489685677750551455947280089088, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 87 =
    (fun b => source_87_data.getD b.val zero) from funext source_87_chunks]
  decide +kernel

theorem orbit_c3_step_87 : checkStep 2 (original .c3) witness_c3 87 = true := by
  unfold checkStep
  rw [source_87]
  decide +kernel

private def source_88_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨910991595506793884525348595710064397949566208977673464853226681185115643308955783060937085144133136016596409142913349583794344786637719830607350840281888144826908427338321325260856566285897876097824076099827110676968741520157506263569675297991717000027066591914763577500063550338192764512917891059810304, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_88_0 : sourceChunk .c3 88 0 =
    source_88_data.getD 0 zero := by decide +kernel

private theorem source_88_1 : sourceChunk .c3 88 1 =
    source_88_data.getD 1 zero := by decide +kernel

private theorem source_88_2 : sourceChunk .c3 88 2 =
    source_88_data.getD 2 zero := by decide +kernel

private theorem source_88_3 : sourceChunk .c3 88 3 =
    source_88_data.getD 3 zero := by decide +kernel

private theorem source_88_4 : sourceChunk .c3 88 4 =
    source_88_data.getD 4 zero := by decide +kernel

private theorem source_88_5 : sourceChunk .c3 88 5 =
    source_88_data.getD 5 zero := by decide +kernel

private theorem source_88_chunks (b : Fin 6) : sourceChunk .c3 88 b =
    source_88_data.getD b.val zero := by
  fin_cases b
  · exact source_88_0
  · exact source_88_1
  · exact source_88_2
  · exact source_88_3
  · exact source_88_4
  · exact source_88_5

private theorem source_88 : pack 2 (original .c3 88) = (⟨910991595506793884525348595710064397949566208977673464853226681185115643308955783060937085144133136016596409142913349583794344786637719830607350840281888144826908427338321325260856566285897876097824076099827110676968741520157506263569675297991717000027066591914763577500063550338192764512917891059810304, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 88 =
    (fun b => source_88_data.getD b.val zero) from funext source_88_chunks]
  decide +kernel

theorem orbit_c3_step_88 : checkStep 2 (original .c3) witness_c3 88 = true := by
  unfold checkStep
  rw [source_88]
  decide +kernel

private def source_89_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨910993161149308763964837049024681627805831843491946791437297052171195283579807379269607652311121964147422520556131876227597836087685821930294659380013894496083703247776162893862090569514479425600965172272758963101513510219606389630747703125198145000446969665671909270521069167720792235738341845774630912, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_89_0 : sourceChunk .c3 89 0 =
    source_89_data.getD 0 zero := by decide +kernel

private theorem source_89_1 : sourceChunk .c3 89 1 =
    source_89_data.getD 1 zero := by decide +kernel

private theorem source_89_2 : sourceChunk .c3 89 2 =
    source_89_data.getD 2 zero := by decide +kernel

private theorem source_89_3 : sourceChunk .c3 89 3 =
    source_89_data.getD 3 zero := by decide +kernel

private theorem source_89_4 : sourceChunk .c3 89 4 =
    source_89_data.getD 4 zero := by decide +kernel

private theorem source_89_5 : sourceChunk .c3 89 5 =
    source_89_data.getD 5 zero := by decide +kernel

private theorem source_89_chunks (b : Fin 6) : sourceChunk .c3 89 b =
    source_89_data.getD b.val zero := by
  fin_cases b
  · exact source_89_0
  · exact source_89_1
  · exact source_89_2
  · exact source_89_3
  · exact source_89_4
  · exact source_89_5

private theorem source_89 : pack 2 (original .c3 89) = (⟨910993161149308763964837049024681627805831843491946791437297052171195283579807379269607652311121964147422520556131876227597836087685821930294659380013894496083703247776162893862090569514479425600965172272758963101513510219606389630747703125198145000446969665671909270521069167720792235738341845774630912, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 89 =
    (fun b => source_89_data.getD b.val zero) from funext source_89_chunks]
  decide +kernel

theorem orbit_c3_step_89 : checkStep 2 (original .c3) witness_c3 89 = true := by
  unfold checkStep
  rw [source_89]
  decide +kernel

private def source_90_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨627487107037744357260192646620056348375095987027306008349121056366235974276779550866461843789843612045144848118618253716500180574837821356695223357673031039689393215645015132293994010972882765937563938443573260266951705238031397072721564780732330544250366621388416883784628649016108497837343741783075924741707312136192, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_90_0 : sourceChunk .c3 90 0 =
    source_90_data.getD 0 zero := by decide +kernel

private theorem source_90_1 : sourceChunk .c3 90 1 =
    source_90_data.getD 1 zero := by decide +kernel

private theorem source_90_2 : sourceChunk .c3 90 2 =
    source_90_data.getD 2 zero := by decide +kernel

private theorem source_90_3 : sourceChunk .c3 90 3 =
    source_90_data.getD 3 zero := by decide +kernel

private theorem source_90_4 : sourceChunk .c3 90 4 =
    source_90_data.getD 4 zero := by decide +kernel

private theorem source_90_5 : sourceChunk .c3 90 5 =
    source_90_data.getD 5 zero := by decide +kernel

private theorem source_90_chunks (b : Fin 6) : sourceChunk .c3 90 b =
    source_90_data.getD b.val zero := by
  fin_cases b
  · exact source_90_0
  · exact source_90_1
  · exact source_90_2
  · exact source_90_3
  · exact source_90_4
  · exact source_90_5

private theorem source_90 : pack 2 (original .c3 90) = (⟨627487107037744357260192646620056348375095987027306008349121056366235974276779550866461843789843612045144848118618253716500180574837821356695223357673031039689393215645015132293994010972882765937563938443573260266951705238031397072721564780732330544250366621388416883784628649016108497837343741783075924741707312136192, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 90 =
    (fun b => source_90_data.getD b.val zero) from funext source_90_chunks]
  decide +kernel

theorem orbit_c3_step_90 : checkStep 2 (original .c3) witness_c3 90 = true := by
  unfold checkStep
  rw [source_90]
  decide +kernel

private def source_91_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨627494358203786866672954001482300691405816859714866414899255677511146093324899590241988420431528330879677233763593151828919220580743694749836932495901512231627187709339995768796445125637903305056033152770764418025156651749153489141768800331685457780634163637018933235904363770820059246914286150264241492907651720282112, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_91_0 : sourceChunk .c3 91 0 =
    source_91_data.getD 0 zero := by decide +kernel

private theorem source_91_1 : sourceChunk .c3 91 1 =
    source_91_data.getD 1 zero := by decide +kernel

private theorem source_91_2 : sourceChunk .c3 91 2 =
    source_91_data.getD 2 zero := by decide +kernel

private theorem source_91_3 : sourceChunk .c3 91 3 =
    source_91_data.getD 3 zero := by decide +kernel

private theorem source_91_4 : sourceChunk .c3 91 4 =
    source_91_data.getD 4 zero := by decide +kernel

private theorem source_91_5 : sourceChunk .c3 91 5 =
    source_91_data.getD 5 zero := by decide +kernel

private theorem source_91_chunks (b : Fin 6) : sourceChunk .c3 91 b =
    source_91_data.getD b.val zero := by
  fin_cases b
  · exact source_91_0
  · exact source_91_1
  · exact source_91_2
  · exact source_91_3
  · exact source_91_4
  · exact source_91_5

private theorem source_91 : pack 2 (original .c3 91) = (⟨627494358203786866672954001482300691405816859714866414899255677511146093324899590241988420431528330879677233763593151828919220580743694749836932495901512231627187709339995768796445125637903305056033152770764418025156651749153489141768800331685457780634163637018933235904363770820059246914286150264241492907651720282112, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 91 =
    (fun b => source_91_data.getD b.val zero) from funext source_91_chunks]
  decide +kernel

theorem orbit_c3_step_91 : checkStep 2 (original .c3) witness_c3 91 = true := by
  unfold checkStep
  rw [source_91]
  decide +kernel

private def source_92_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨180866601742963788165310632656621712353203416148387860654989503981553167484297309574998669818033547520332861313408863304225718759569241020209640322196207823574484822123851699419291330861923062008285039470389962191280862024014005164965941184410661757039872565945931527661015727971397758474253636393891989925070358629571123159509237760, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_92_0 : sourceChunk .c3 92 0 =
    source_92_data.getD 0 zero := by decide +kernel

private theorem source_92_1 : sourceChunk .c3 92 1 =
    source_92_data.getD 1 zero := by decide +kernel

private theorem source_92_2 : sourceChunk .c3 92 2 =
    source_92_data.getD 2 zero := by decide +kernel

private theorem source_92_3 : sourceChunk .c3 92 3 =
    source_92_data.getD 3 zero := by decide +kernel

private theorem source_92_4 : sourceChunk .c3 92 4 =
    source_92_data.getD 4 zero := by decide +kernel

private theorem source_92_5 : sourceChunk .c3 92 5 =
    source_92_data.getD 5 zero := by decide +kernel

private theorem source_92_chunks (b : Fin 6) : sourceChunk .c3 92 b =
    source_92_data.getD b.val zero := by
  fin_cases b
  · exact source_92_0
  · exact source_92_1
  · exact source_92_2
  · exact source_92_3
  · exact source_92_4
  · exact source_92_5

private theorem source_92 : pack 2 (original .c3 92) = (⟨180866601742963788165310632656621712353203416148387860654989503981553167484297309574998669818033547520332861313408863304225718759569241020209640322196207823574484822123851699419291330861923062008285039470389962191280862024014005164965941184410661757039872565945931527661015727971397758474253636393891989925070358629571123159509237760, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 92 =
    (fun b => source_92_data.getD b.val zero) from funext source_92_chunks]
  decide +kernel

theorem orbit_c3_step_92 : checkStep 2 (original .c3) witness_c3 92 = true := by
  unfold checkStep
  rw [source_92]
  decide +kernel

private def source_93_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨180867606465221339378181045376116858242165411541944486544820277824905344579999328104748966225090680814881296120316088327568411910947480663244052264086130853462772680837573194589716932668536147897394390954309475242950792677119537358938362252638687375789339119033189856657052191685885985567967623794955981902289255290129192007155843072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_93_0 : sourceChunk .c3 93 0 =
    source_93_data.getD 0 zero := by decide +kernel

private theorem source_93_1 : sourceChunk .c3 93 1 =
    source_93_data.getD 1 zero := by decide +kernel

private theorem source_93_2 : sourceChunk .c3 93 2 =
    source_93_data.getD 2 zero := by decide +kernel

private theorem source_93_3 : sourceChunk .c3 93 3 =
    source_93_data.getD 3 zero := by decide +kernel

private theorem source_93_4 : sourceChunk .c3 93 4 =
    source_93_data.getD 4 zero := by decide +kernel

private theorem source_93_5 : sourceChunk .c3 93 5 =
    source_93_data.getD 5 zero := by decide +kernel

private theorem source_93_chunks (b : Fin 6) : sourceChunk .c3 93 b =
    source_93_data.getD b.val zero := by
  fin_cases b
  · exact source_93_0
  · exact source_93_1
  · exact source_93_2
  · exact source_93_3
  · exact source_93_4
  · exact source_93_5

private theorem source_93 : pack 2 (original .c3 93) = (⟨180867606465221339378181045376116858242165411541944486544820277824905344579999328104748966225090680814881296120316088327568411910947480663244052264086130853462772680837573194589716932668536147897394390954309475242950792677119537358938362252638687375789339119033189856657052191685885985567967623794955981902289255290129192007155843072, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 93 =
    (fun b => source_93_data.getD b.val zero) from funext source_93_chunks]
  decide +kernel

theorem orbit_c3_step_93 : checkStep 2 (original .c3) witness_c3 93 = true := by
  unfold checkStep
  rw [source_93]
  decide +kernel

private def source_94_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨10705565686555639509664373017756397042241297103977237843297932628926731671851832554875801824300870956426047443729704353759686521924156042406065956981861743533441483359692140603897982203864834764761190376440348058800327215138161946557092502239141179832912222790625488032092383776647114563570001989504570672257717331795478762050841382748160, 0⟩ : Row), (⟨22416910050479358222050933342902293930789271589088046722251780213366813083968268906494649114056424721744649073441683857144343987192604800323767275134815954383491888166550882251395943500664293836381272282965059499769107613498614595112832335538722249582567056346870610491042194508759031652628828517715688667829902806637309728867256312434700924747776, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_94_0 : sourceChunk .c3 94 0 =
    source_94_data.getD 0 zero := by decide +kernel

private theorem source_94_1 : sourceChunk .c3 94 1 =
    source_94_data.getD 1 zero := by decide +kernel

private theorem source_94_2 : sourceChunk .c3 94 2 =
    source_94_data.getD 2 zero := by decide +kernel

private theorem source_94_3 : sourceChunk .c3 94 3 =
    source_94_data.getD 3 zero := by decide +kernel

private theorem source_94_4 : sourceChunk .c3 94 4 =
    source_94_data.getD 4 zero := by decide +kernel

private theorem source_94_5 : sourceChunk .c3 94 5 =
    source_94_data.getD 5 zero := by decide +kernel

private theorem source_94_chunks (b : Fin 6) : sourceChunk .c3 94 b =
    source_94_data.getD b.val zero := by
  fin_cases b
  · exact source_94_0
  · exact source_94_1
  · exact source_94_2
  · exact source_94_3
  · exact source_94_4
  · exact source_94_5

private theorem source_94 : pack 2 (original .c3 94) = (⟨22416910061184923908606572852566666948545668631329343826229018056664745712895000578346481668932226546045520029867731300874048340952291322247923317540881911365353631699992365611088084104562276040246107047726249876209455672298941810250994282095814751821708236179782833281667682540851415429275943081285690657334473478895027060662735074485542307495936, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 94 =
    (fun b => source_94_data.getD b.val zero) from funext source_94_chunks]
  decide +kernel

theorem orbit_c3_step_94 : checkStep 2 (original .c3) witness_c3 94 = true := by
  unfold checkStep
  rw [source_94]
  decide +kernel

private def source_95_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨2050962103290943895460261193934274991162949516218033401115829416134496331828935537100142894101968952010730656094333460252359997761232127829838553637310473737025932433990111941389694991607753893720017654110776079069052115092700359550496314426536486318722734517339143435823258844880911961134588015739356522028010025987474288379334297275858944, 0⟩ : Row), (⟨22417380404455046278517625562802769524520578292177099391245102776912913261793701675711157413493472106624310201005481490951228528418758042891749584776450110918802246113722410650401168870715702547940898740347068904416574116117009187728622582693497401950096150093986586934603476642787457675105248716567298226925621230269936189637391306433542855065600, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_95_0 : sourceChunk .c3 95 0 =
    source_95_data.getD 0 zero := by decide +kernel

private theorem source_95_1 : sourceChunk .c3 95 1 =
    source_95_data.getD 1 zero := by decide +kernel

private theorem source_95_2 : sourceChunk .c3 95 2 =
    source_95_data.getD 2 zero := by decide +kernel

private theorem source_95_3 : sourceChunk .c3 95 3 =
    source_95_data.getD 3 zero := by decide +kernel

private theorem source_95_4 : sourceChunk .c3 95 4 =
    source_95_data.getD 4 zero := by decide +kernel

private theorem source_95_5 : sourceChunk .c3 95 5 =
    source_95_data.getD 5 zero := by decide +kernel

private theorem source_95_chunks (b : Fin 6) : sourceChunk .c3 95 b =
    source_95_data.getD b.val zero := by
  fin_cases b
  · exact source_95_0
  · exact source_95_1
  · exact source_95_2
  · exact source_95_3
  · exact source_95_4
  · exact source_95_5

private theorem source_95 : pack 2 (original .c3 95) = (⟨22417382455417149569461521023063963458795569455126615609278503892742329396290033504646694513636366208593262211736137585284688780778755804123877414615003748229275983139654844640513110260410694155694792460364723015192653185169124280428982133189811828486582468816721104273746912466046302556017209851155313966282143258279962177111679685767840130924544, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 95 =
    (fun b => source_95_data.getD b.val zero) from funext source_95_chunks]
  decide +kernel

theorem orbit_c3_step_95 : checkStep 2 (original .c3) witness_c3 95 = true := by
  unfold checkStep
  rw [source_95]
  decide +kernel

end Brent.Paper2.Orbit
