import Brent.Paper2.Nonlinear.ReceivingAnchorData
import Mathlib.Tactic.FinCases

set_option Elab.async false

/-! Sparse exact rational certificates for the original odd donor
reference and its quadratic. The source matrices, physical anchor and
boundary slope are checked against their original definitions. Every
matrix equality is checked row by row before invertibility is deduced.
No generic commutator vanishing is inferred from these rational values. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource

/-- Exact inverse of the original odd donor reference. -/
def anchorOddDonorInverse : M8 (K := Rat) :=
  !![
    0,
      0,
      0,
      0,
      -3112439648/339707097,
      6162798592/339707097,
      4094854400/1019121291,
      221329472/1019121291;
    0,
      0,
      0,
      0,
      448571392/113235699,
      -3562953056/792649893,
      5751200/339707097,
      310856/339707097;
    0,
      0,
      0,
      0,
      36480601600/339707097,
      -50461491200/339707097,
      -5279184100/1019121291,
      449972120/1019121291;
    0,
      0,
      0,
      0,
      -161156882432/113235699,
      335609817088/113235699,
      64089935000/339707097,
      3464101550/339707097;
    229335200/339707097,
      -23692079104/339707097,
      -1658675200/1019121291,
      -442658944/1019121291,
      0,
      0,
      0,
      0;
    161880320/113235699,
      -3706730848/792649893,
      -832000/339707097,
      -222040/339707097,
      0,
      0,
      0,
      0;
    23163353600/339707097,
      -102971699200/339707097,
      -13179804100/1019121291,
      113259380/1019121291,
      0,
      0,
      0,
      0;
    9537382400/113235699,
      135081949184/113235699,
      23155932800/339707097,
      6179739566/339707097,
      0,
      0,
      0,
      0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_odd_donor_inverse_left :
    anchorOddDonorInverse * D anchorBase.physical 3 = 1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_odd_donor_inverse_right :
    D anchorBase.physical 3 * anchorOddDonorInverse = 1 :=
  Matrix.mul_eq_one_comm.mp anchor_odd_donor_inverse_left

theorem anchor_odd_donor_inverse :
    inv (D anchorBase.physical 3) = anchorOddDonorInverse :=
  inv_of_left _ _ anchor_odd_donor_inverse_left

theorem anchor_odd_donor_nonzero : (D anchorBase.physical 3).det ≠ 0 := by
  have h := congrArg Matrix.det anchor_odd_donor_inverse_left
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, mul_zero] at h
  exact zero_ne_one h

/-- The normalized odd source is the original second odd donor row
multiplied by the checked inverse of the original odd reference. -/
def anchorOddRatioMatrix : M8 (K := Rat) :=
  !![
    -420194494/113235699,
      12895779392/2830892475,
      167223434/339707097,
      -742079338/8492677425,
      0,
      0,
      0,
      0;
    430572388/188726165,
      -20703146221/1887261650,
      -40286260/113235699,
      -33730879/4529427960,
      0,
      0,
      0,
      0;
    -110659017216/943630825,
      531848957952/943630825,
      23097935882/943630825,
      238469062/4718154125,
      0,
      0,
      0,
      0;
    24879216640/113235699,
      -355535177728/566178495,
      -11967813020/339707097,
      13284406291/3397070970,
      0,
      0,
      0,
      0;
    0,
      0,
      0,
      0,
      8092714354/2830892475,
      -13466297216/2830892475,
      -21490798/339707097,
      497721224/8492677425;
    0,
      0,
      0,
      0,
      1229045144/943630825,
      -1875673837/1887261650,
      35482097/226471398,
      -8887879/22647139800;
    0,
      0,
      0,
      0,
      -167191133696/943630825,
      249008361472/943630825,
      26342212946/2830892475,
      -8452848911/14154462375;
    0,
      0,
      0,
      0,
      76632070144/566178495,
      -71869700096/566178495,
      -2668669250/339707097,
      1723955519/679414194]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_odd_ratio_matrix :
    D anchorBase.physical 2 * anchorOddDonorInverse = anchorOddRatioMatrix := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The slope is read from the three original boundary coordinates. -/
theorem anchor_odd_slope :
    -(boundaryRow anchorBase (gauge anchorBase) 0 2 +
      anchorBase.A * boundaryRow anchorBase (gauge anchorBase) 0 3) /
      boundaryRow anchorBase (gauge anchorBase) 0 1 = (-6021 / 650 : Rat) := by
  decide +kernel

/-- The quadratic table retains the exact original boundary slope. -/
def anchorOddQuadraticMatrix : M8 (K := Rat) :=
  !![
    -5634254534681965883468/62508827199090679875,
      19230008185549323589888/62508827199090679875,
      121818365609877758773/7501059263890881585,
      -60289326076369234936/72125569845104630625,
      0,
      0,
      0,
      0;
    115536873579623152784/4167255146606045325,
      -707297486857851587902/4167255146606045325,
      -6716790282472752335/1000141235185450878,
      -17982876801617259077/76933941168111606000,
      0,
      0,
      0,
      0;
    -15450907257256093181696/6945425244343408875,
      32772156288066552418304/2671317401670541875,
      2345621792322400666526/4167255146606045325,
      63731380991697053084/8013952205011625625,
      0,
      0,
      0,
      0;
    59731083170722609272832/12501765439818135975,
      -253025202237920780512256/12501765439818135975,
      -1492537644733351329944/1500211852778176317,
      464686986215504791661/14425113969020926125,
      0,
      0,
      0,
      0;
    0,
      0,
      0,
      0,
      2787777080647241690804/62508827199090679875,
      -4817421740381183962624/62508827199090679875,
      -19211807367811437911/7501059263890881585,
      64823782065087818318/72125569845104630625;
    0,
      0,
      0,
      0,
      -277509896709286621088/20836275733030226625,
      499637587327274365258/20836275733030226625,
      26745216834085568903/10001412351854508780,
      -8259737570969152541/384669705840558030000;
    0,
      0,
      0,
      0,
      -368129665490282165203712/104181378665151133125,
      44527441477322026264576/8013952205011625625,
      567648011197022186362/2500353087963627195,
      -555158706090570556486/24041856615034876875;
    0,
      0,
      0,
      0,
      40138974242382646006784/12501765439818135975,
      -51115135457535598486528/12501765439818135975,
      -22416971005101886628/115400911752167409,
      114293701461484843729/2885022793804185225]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_odd_quadratic_matrix :
    anchorOddRatioMatrix ^ 2 - (-6021 / 650 : Rat) • anchorOddRatioMatrix -
      anchorBase.A • (1 : M8 (K := Rat)) = anchorOddQuadraticMatrix := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

/-- Sparse inverse certificate for the original odd quadratic table. -/
def anchorOddQuadraticInverse : M8 (K := Rat) :=
  !![
    -618174125/5583015924,
      106127200/1395753981,
      -284375/331258944824,
      -576682925/248444208618,
      0,
      0,
      0,
      0;
    -113250/5227543,
      -394325/10455086,
      -56875/62730516,
      -102375/167281376,
      0,
      0,
      0,
      0;
    -18720/5227543,
      5883904/5227543,
      57489575/2791507962,
      1391130/465251327,
      0,
      0,
      0,
      0;
    183520000/67958059,
      -14400000/67958059,
      92862500/1395753981,
      38687375/465251327,
      0,
      0,
      0,
      0;
    0,
      0,
      0,
      0,
      -280628525/5583015924,
      50334400/1395753981,
      398125/331258944824,
      576682925/496888417236;
    0,
      0,
      0,
      0,
      -136700/5227543,
      -13525/10455086,
      56875/125461032,
      143325/167281376;
    0,
      0,
      0,
      0,
      -26208/5227543,
      2941952/5227543,
      -10705825/2791507962,
      -845195/465251327;
    0,
      0,
      0,
      0,
      91760000/67958059,
      -20160000/67958059,
      38918750/1395753981,
      4978875/465251327]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_odd_quadratic_inverse_left :
    anchorOddQuadraticInverse * anchorOddQuadraticMatrix = 1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_odd_quadratic_inverse_right :
    anchorOddQuadraticMatrix * anchorOddQuadraticInverse = 1 :=
  Matrix.mul_eq_one_comm.mp anchor_odd_quadratic_inverse_left

theorem anchor_odd_quadratic_inverse :
    inv anchorOddQuadraticMatrix = anchorOddQuadraticInverse :=
  inv_of_left _ _ anchor_odd_quadratic_inverse_left

theorem anchor_odd_quadratic_nonzero : anchorOddQuadraticMatrix.det ≠ 0 := by
  have h := congrArg Matrix.det anchor_odd_quadratic_inverse_left
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, mul_zero] at h
  exact zero_ne_one h

end Brent.Paper2.Nonlinear.Receiving
