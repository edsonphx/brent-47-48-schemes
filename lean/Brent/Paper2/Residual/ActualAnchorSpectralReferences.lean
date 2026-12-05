import Brent.Paper2.Residual.ActualAnchorSpectralData

/-! Compact reference inverses identified algebraically from the
already checked original reference inverse products. The numerical
checks here contain no Gaussian inverse evaluation. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralData
open ActualAnchor
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def referenceInverseRows : Array (Array (Array Nat)) :=
  #[#[#[570,10219520,22028484608,206158430208000,160440736725073920,2876539153994083205120,6200467192007844165582848,58028439341502200385896448000],#[16415330622491,230037020036347,206887110313792,149498091096976,18100506677706305040067592192,40233166615583737658384318464,4981654981811956915411877888,37711418664937505361049419776],#[20749305946485,149030938658585,17329794914560,65266036076868,67616145428237409664188284928,44602067690951143224160288768,11587015389816500549412978688,68819137329319060484791468032],#[51435986404684156222264311808,62814007059264157502001905664,28583734386386623430913949696,7933893003795818773846425600,221846684801810,53539496892224,136190723863438,232934032228028]],
    #[#[156062126367716,134185469384502,141847229837341,46434167977162,64600481036881423263728664576,10660862124508354473027960832,26529838450986716319426019328,3682394555603768454313672704],#[73143017207056,217966079030503,200079885901040,39364661138073,57509590315115599221640658944,30167575563841378529671380992,52037037062407285688005296128,66726231905611671233349287936],#[156062126367716,134185469384502,141847229837341,46434167977162,64600481036881423263728664576,10660862124508354473027960832,26529838450986716319426019328,3682394555603768454313672704],#[984462482126018619207843840,72133154943748141369408880640,70721384582663367086082883584,73771012038005905497029345280,5105862030846,1685898025114,88180088679214,254304851888287]],
    #[#[156062126367716,134185469384502,141847229837341,46434167977162,64600481036881423263728664576,10660862124508354473027960832,26529838450986716319426019328,3682394555603768454313672704],#[202339104153391,150121530578354,168241859553768,260189272892617,26996747725643506911406981120,20579886809666450548911505408,1709456336534131083420106752,28057325427695523095260430336],#[156062126367716,134185469384502,141847229837341,46434167977162,64600481036881423263728664576,10660862124508354473027960832,26529838450986716319426019328,3682394555603768454313672704],#[54451660527828326485959114752,16806459481300314786031992832,31050214640167879671122231296,71080575444906127134633754624,256063119022906,192298095530628,35466034133708,55182435013664]],
    #[#[202183507538957,86547311450654,51978257426119,80741006930769,47833524827713183060810792960,57433978069034260964485103616,11003870829866631085766475776,22533382011884720972428738560],#[145415199329394,244441024416076,120110047586384,221003017324034,51580621702209311670469132288,32599777795409452519913422848,15098299439493924020914487296,48318846723385097483934760960],#[152449614296630,95615610094145,96399368105599,187579772740449,19055723790512530966800498688,33757513771600391505881071616,22980038958158186103441457152,40640514409981740849232347136],#[62623529562194233876545536000,42362795136167329250053980160,73846753202151407775727484928,52320276177157660127105384448,243358140925905,194099773667339,103418946490643,92386043471078]],
    #[#[160565175871771,257418755872241,35356018519905,257497791392111,15965793259362503475570147328,55417421180178849989153259520,28408576764125574405111676928,55650093072602809613934395392],#[67187660088350,219636012814101,138063724981763,6825299584045,75701357122070616035244900352,52084007465152023888928964608,51432957500113204935185661952,71142034808431509920175620096],#[75149181464910,1591485269262,151221199215647,216138509001406,72057514378513869299473448960,58727124891613030783022792704,4713875453777713160926527488,17742664760424011960030330880],#[5196799937417010395066925056,28028625565804759790724841472,14590476130849717830121684992,5163765595150615129899401216,52239028431467,80849290522914,14226869763589,148484987224591]],
    #[#[16005464064,215160681660416,4505137624657641533865984,15706364248433262237782638592,79818204711642,194677980058756,61152902710614397152485441536,15707617583549337050292420608],#[181774590094666,242895128771844,39628704845671547230685757440,54420606206923060168785657856,220357022503593,251722229406487,63209335514410927481660899328,10757137364222431871058837504],#[49485043518655,174766139625202,4039033480670138581605416960,2440374385209175316115750912,242555812282214,192330641335351,25840851847562080425183543296,43164048892220956159762235392],#[72214937766186030149545230336,49526194821847175892136099840,3728805208254974935642931200,43126564150644493709603766272,251782506989533,21622558870607,104380640588908,177788696927412]],
    #[#[11431089,3811583,2144762479866556710912,4288930203107323805696,266202268740682,248270119459965,31121432008652363106137145344,36500827881806593860380393472],#[48329406983579,99314307967718,28032420878695989594046857216,1706489482572075030940745728,267972264550058,45655189821034,19518011052052141763859578880,24470999778581633826497232896],#[98489068790090,142555926520047,67943689410029629042180751360,68108621085657887211197038592,156668029387250,68342632972051,12951769040625766084091314176,1958207612554881768966062080],#[17649631754012531875676946432,22652826827469824341999353856,34988772581857483149310689280,36509987067018779727874752512,172437035304339,270230541067432,126196328222836,128600620376948]],
    #[#[2141494181888,121174566633472,64244920078253455518398939136,39505155151838297560272863232,253398922103514,111539274699908,553862063628036873094430720,39816313787392692839931445248],#[149407479494686,69690215227042,23528309120421487195044446208,16076395554914130183277510656,139414540796127,247337269639667,41143461612747116724470415360,49248336120075494912050593792],#[120152039021161,247276267270578,5728384477703869414351306752,17030145638117576608611041280,59077577900848,94158375734257,64481977785009703463193411584,18947582609388214963306233856],#[27355451092478366610867879936,20589464658142404462638006272,68650073287368234838408560640,8827275070619625120910540800,95877254392264,9307690175340,168949169769655,214782325469876]],
    #[#[9324742,13696631,3233947635171972874240,3578591507631011004416,266202258888258,248270115680076,31121430817547933483559550976,36500826177956369137580113920],#[221314272206850,224117476343145,61052254297559977389077823488,58745988775247364977634312192,116717384949016,61400439489331,75968383538652066510738030592,65835936576978853173185740800],#[141482594763684,258946813293004,54496518903616945505792163840,49560357477077804574039867392,122059095336022,114105443301189,17353033809604929358529560576,32181680273485730372682514432],#[55118725703975351105980727296,29239427665857290900900675584,18562565654893636194127577088,63320482034141816728869404672,238309233729820,37240722642485,35667560211550,30010556336876]]]

def referenceInverse (g : Fin 9) (h : Fin 4) : M :=
  matrixOfRows ((referenceInverseRows.getD g.val #[]).getD h.val #[])

private theorem left_inverse_unique (A B C : M)
    (hB : B * A = 1) (hC : C * A = 1) : B = C := by
  have hAC : A * C = 1 := Matrix.mul_eq_one_comm.mp hC
  calc
    B = B * (A * C) := by rw [hAC, mul_one]
    _ = (B * A) * C := (mul_assoc _ _ _).symm
    _ = C := by rw [hB, one_mul]

private theorem reference_0_Y : ∀ i j : Fin 8,
    (referenceInverse 0 0 * (group 0).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_1_Y : ∀ i j : Fin 8,
    (referenceInverse 1 0 * (group 1).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_2_Y : ∀ i j : Fin 8,
    (referenceInverse 2 0 * (group 2).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_3_Y : ∀ i j : Fin 8,
    (referenceInverse 3 0 * (group 3).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_4_Y : ∀ i j : Fin 8,
    (referenceInverse 4 0 * (group 4).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_5_Y : ∀ i j : Fin 8,
    (referenceInverse 5 0 * (group 5).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_6_Y : ∀ i j : Fin 8,
    (referenceInverse 6 0 * (group 6).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_7_Y : ∀ i j : Fin 8,
    (referenceInverse 7 0 * (group 7).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_8_Y : ∀ i j : Fin 8,
    (referenceInverse 8 0 * (group 8).Y 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_Y_left (g : Fin 9) :
    referenceInverse g 0 * (group g).Y 0 = 1 := by
  ext i j
  fin_cases g
  · exact reference_0_Y i j
  · exact reference_1_Y i j
  · exact reference_2_Y i j
  · exact reference_3_Y i j
  · exact reference_4_Y i j
  · exact reference_5_Y i j
  · exact reference_6_Y i j
  · exact reference_7_Y i j
  · exact reference_8_Y i j

theorem Yinv_binding (g : Fin 9) :
    (group g).Yinv = referenceInverse g 0 := by
  apply left_inverse_unique ((group g).Y 0)
  · exact Matrix.ext (fun i j => (reference_inverses g i j).1)
  · exact reference_Y_left g

private theorem reference_0_R : ∀ i j : Fin 8,
    (referenceInverse 0 1 * (group 0).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_1_R : ∀ i j : Fin 8,
    (referenceInverse 1 1 * (group 1).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_2_R : ∀ i j : Fin 8,
    (referenceInverse 2 1 * (group 2).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_3_R : ∀ i j : Fin 8,
    (referenceInverse 3 1 * (group 3).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_4_R : ∀ i j : Fin 8,
    (referenceInverse 4 1 * (group 4).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_5_R : ∀ i j : Fin 8,
    (referenceInverse 5 1 * (group 5).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_6_R : ∀ i j : Fin 8,
    (referenceInverse 6 1 * (group 6).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_7_R : ∀ i j : Fin 8,
    (referenceInverse 7 1 * (group 7).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_8_R : ∀ i j : Fin 8,
    (referenceInverse 8 1 * (group 8).R 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_R_left (g : Fin 9) :
    referenceInverse g 1 * (group g).R 0 = 1 := by
  ext i j
  fin_cases g
  · exact reference_0_R i j
  · exact reference_1_R i j
  · exact reference_2_R i j
  · exact reference_3_R i j
  · exact reference_4_R i j
  · exact reference_5_R i j
  · exact reference_6_R i j
  · exact reference_7_R i j
  · exact reference_8_R i j

theorem Rinv_binding (g : Fin 9) :
    (group g).Rinv = referenceInverse g 1 := by
  apply left_inverse_unique ((group g).R 0)
  · exact Matrix.ext (fun i j => (reference_inverses g i j).2.1)
  · exact reference_R_left g

private theorem reference_0_S : ∀ i j : Fin 8,
    (referenceInverse 0 2 * (group 0).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_1_S : ∀ i j : Fin 8,
    (referenceInverse 1 2 * (group 1).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_2_S : ∀ i j : Fin 8,
    (referenceInverse 2 2 * (group 2).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_3_S : ∀ i j : Fin 8,
    (referenceInverse 3 2 * (group 3).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_4_S : ∀ i j : Fin 8,
    (referenceInverse 4 2 * (group 4).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_5_S : ∀ i j : Fin 8,
    (referenceInverse 5 2 * (group 5).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_6_S : ∀ i j : Fin 8,
    (referenceInverse 6 2 * (group 6).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_7_S : ∀ i j : Fin 8,
    (referenceInverse 7 2 * (group 7).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_8_S : ∀ i j : Fin 8,
    (referenceInverse 8 2 * (group 8).S 0) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_S_left (g : Fin 9) :
    referenceInverse g 2 * (group g).S 0 = 1 := by
  ext i j
  fin_cases g
  · exact reference_0_S i j
  · exact reference_1_S i j
  · exact reference_2_S i j
  · exact reference_3_S i j
  · exact reference_4_S i j
  · exact reference_5_S i j
  · exact reference_6_S i j
  · exact reference_7_S i j
  · exact reference_8_S i j

theorem Sinv_binding (g : Fin 9) :
    (group g).Sinv = referenceInverse g 2 := by
  apply left_inverse_unique ((group g).S 0)
  · exact Matrix.ext (fun i j => (reference_inverses g i j).2.2.1)
  · exact reference_S_left g

def normalizedDifference (g : Fin 9) (k : Fin 4) : M :=
  regularReceiver g k * referenceInverse g 1 - tt g 1 k * referenceInverse g 2

theorem group_B_eq (g : Fin 9) :
    (group g).B = (group g).R 2 * (group g).Rinv -
      (group g).S 2 * (group g).Sinv := by
  simp only [group, ActualAnchor.cache_eq]

theorem B_binding (g : Fin 9) : (group g).B = normalizedDifference g 2 := by
  rw [group_B_eq, Rinv_binding, Sinv_binding]
  rfl

private theorem reference_0_B : ∀ i j : Fin 8,
    (referenceInverse 0 3 * normalizedDifference 0 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_1_B : ∀ i j : Fin 8,
    (referenceInverse 1 3 * normalizedDifference 1 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_2_B : ∀ i j : Fin 8,
    (referenceInverse 2 3 * normalizedDifference 2 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_3_B : ∀ i j : Fin 8,
    (referenceInverse 3 3 * normalizedDifference 3 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_4_B : ∀ i j : Fin 8,
    (referenceInverse 4 3 * normalizedDifference 4 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_5_B : ∀ i j : Fin 8,
    (referenceInverse 5 3 * normalizedDifference 5 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_6_B : ∀ i j : Fin 8,
    (referenceInverse 6 3 * normalizedDifference 6 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_7_B : ∀ i j : Fin 8,
    (referenceInverse 7 3 * normalizedDifference 7 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_8_B : ∀ i j : Fin 8,
    (referenceInverse 8 3 * normalizedDifference 8 2) i j = (1 : M) i j := by
  decide +kernel

private theorem reference_B_left (g : Fin 9) :
    referenceInverse g 3 * normalizedDifference g 2 = 1 := by
  ext i j
  fin_cases g
  · exact reference_0_B i j
  · exact reference_1_B i j
  · exact reference_2_B i j
  · exact reference_3_B i j
  · exact reference_4_B i j
  · exact reference_5_B i j
  · exact reference_6_B i j
  · exact reference_7_B i j
  · exact reference_8_B i j

theorem Binv_binding (g : Fin 9) :
    (group g).Binv = referenceInverse g 3 := by
  apply left_inverse_unique ((group g).B)
  · exact Matrix.ext (fun i j => (reference_inverses g i j).2.2.2.1)
  · rw [B_binding]
    exact reference_B_left g

end Brent.Paper2.Residual.ActualAnchorSpectralData
