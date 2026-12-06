import Brent.Paper2.SourceProvenance.Kauers.Core

namespace Brent.Paper2.SourceProvenance.Kauers
open Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue

set_option Elab.async false

namespace K15

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/b0/jb050da4aa249f5a.exp
Recorded original-file SHA-256: aad169370e5970bae49cfb99fcb6ec98f7402e0383bc99f89e3830b6e6b40067.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "b0/jb050da4aa249f5a.exp"
def sourceSHA256 : String := "aad169370e5970bae49cfb99fcb6ec98f7402e0383bc99f89e3830b6e6b40067"
def rows : Array Nat := #[80, 48384, 12512, 85, 3328, 53248, 89, 15624, 12288, 90, 36104, 53262, 105, 40200, 57358, 153, 7560, 40960, 176, 13568, 28839, 180, 1280, 53261, 185, 48520, 28679, 187, 36232, 53255, 240, 5376, 58173, 2304, 48418, 1911, 2336, 5922, 160, 2384, 40194, 224, 2400, 14082, 819, 2640, 9730, 979, 2816, 9250, 2007, 3157, 11698, 49152, 3428, 10002, 49164, 3664, 1536, 208, 3668, 13827, 49180, 3669, 48571, 49168, 3671, 36280, 16, 3840, 1024, 3549, 3908, 5137, 49437, 3925, 40201, 49425, 3942, 36120, 273, 17584, 21760, 17303, 19744, 30530, 50079, 19984, 26118, 49951, 20224, 17476, 51991, 21760, 56576, 18327, 23552, 64866, 51095, 24064, 24678, 50967, 24320, 16388, 53023, 28416, 16448, 2184, 32288, 24672, 128, 52377, 53456, 32768, 56761, 20560, 32776, 61104, 24576, 16535, 61113, 60888, 16407, 61114, 20485, 49183, 61115, 56797, 49175, 65280, 16384, 18839, 65433, 52568, 16671, 65450, 56589, 49439, 65467, 20565, 49431]
def table : BinaryTable := point rows
def representative : BinaryPoint := .c3
def code : Fin 6 := 2
def G (m : Fin 3) : M2 := maskMatrix (![45438, 12264, 21662] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![32180, 7046, 58556] m)
def perm (s : Term47) : Term47 := (#[17, 18, 44, 24, 8, 28, 37, 21, 0, 13, 30, 38, 31, 42, 40, 14, 36, 3, 33, 2, 7, 23, 9, 6, 22, 43, 32, 27, 1, 29, 20, 4, 41, 26, 12, 16, 15, 5, 25, 46, 19, 45, 35, 39, 10, 11, 34] : Array Term47).getD s.val 0

theorem right_inv (m : Fin 3) : G m * Gi m = 1 := by
  fin_cases m <;> decide +kernel

theorem left_inv (m : Fin 3) : Gi m * G m = 1 := by
  fin_cases m <;> decide +kernel

theorem perm_injective : Function.Injective perm := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cross (s : Term47) (m : Fin 3) :
    G m * cyclicOf (position code table) s m =
      cyclicFactor representative (perm s) m * G (m+1) := by
  fin_cases s <;> fin_cases m <;> decide +kernel

theorem equivalent : ActualEquivalence table (binary representative) :=
  actual_equiv_of_cross table representative code G Gi perm right_inv left_inv
    perm_injective cross

theorem solves : table.Solves := source_solves equivalent

theorem integral_geometry :
    (2 : IntegerLocal table solves) = 0 ∧
    ringKrullDim (IntegerLocal table solves) = 139 ∧
    IsRegularLocalRing (IntegerLocal table solves) :=
  source_integral_geometry equivalent

end K15

namespace K16

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/6f/j6f7c55570a35f007.exp
Recorded original-file SHA-256: 09c8c1863bf47fa1d74d18b0543fdf233170a59f6e9e08e1236bfa7270a49404.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "6f/j6f7c55570a35f007.exp"
def sourceSHA256 : String := "09c8c1863bf47fa1d74d18b0543fdf233170a59f6e9e08e1236bfa7270a49404"
def rows : Array Nat := #[704, 8194, 38741, 1984, 16452, 15871, 2048, 37008, 57344, 2096, 9, 49679, 2144, 153, 57381, 2176, 39321, 40960, 2240, 2457, 38911, 2816, 16461, 49664, 3264, 27103, 14335, 3584, 8347, 57378, 15155, 12346, 57359, 20574, 12358, 49164, 21189, 2, 61759, 22464, 68, 23445, 22990, 885, 20885, 23381, 12337, 57390, 23861, 12339, 57391, 23891, 12336, 57358, 23904, 12291, 49669, 23950, 13107, 40970, 24010, 819, 61855, 24144, 12359, 49676, 28256, 12442, 57351, 32896, 60823, 36864, 32899, 18237, 61455, 32904, 35633, 4096, 32910, 8603, 28679, 41674, 8706, 57487, 45232, 12362, 512, 45952, 29710, 25103, 47040, 17476, 2560, 49344, 11675, 1792, 49351, 18225, 256, 49356, 19453, 61695, 49358, 8535, 37017, 49868, 8224, 57582, 50368, 19869, 38656, 50371, 18231, 61711, 50378, 8497, 57502, 50380, 11163, 57599, 51136, 16448, 3584, 52172, 16454, 61951, 52928, 8262, 38809, 57582, 12426, 8226, 58062, 8738, 41130, 59022, 4776, 16421, 63424, 17412, 26639]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 4
def G (m : Fin 3) : M2 := maskMatrix (![19352, 6498, 59327] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![6243, 49944, 21481] m)
def perm (s : Term47) : Term47 := (#[6, 10, 22, 0, 28, 29, 34, 24, 8, 3, 42, 9, 11, 23, 4, 17, 27, 41, 46, 31, 37, 38, 14, 15, 35, 18, 13, 26, 39, 1, 5, 21, 20, 16, 36, 19, 43, 32, 25, 12, 2, 33, 30, 7, 44, 40, 45] : Array Term47).getD s.val 0

theorem right_inv (m : Fin 3) : G m * Gi m = 1 := by
  fin_cases m <;> decide +kernel

theorem left_inv (m : Fin 3) : Gi m * G m = 1 := by
  fin_cases m <;> decide +kernel

theorem perm_injective : Function.Injective perm := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cross (s : Term47) (m : Fin 3) :
    G m * cyclicOf (position code table) s m =
      cyclicFactor representative (perm s) m * G (m+1) := by
  fin_cases s <;> fin_cases m <;> decide +kernel

theorem equivalent : ActualEquivalence table (binary representative) :=
  actual_equiv_of_cross table representative code G Gi perm right_inv left_inv
    perm_injective cross

theorem solves : table.Solves := source_solves equivalent

theorem integral_geometry :
    (2 : IntegerLocal table solves) = 0 ∧
    ringKrullDim (IntegerLocal table solves) = 139 ∧
    IsRegularLocalRing (IntegerLocal table solves) :=
  source_integral_geometry equivalent

end K16

namespace K17

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/2e/j2e624b129e23d00e.exp
Recorded original-file SHA-256: 4f962b2f4884ab909e201a33963ad2076c44b8b6c4e4fed9076c81407b422660.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "2e/j2e624b129e23d00e.exp"
def sourceSHA256 : String := "4f962b2f4884ab909e201a33963ad2076c44b8b6c4e4fed9076c81407b422660"
def rows : Array Nat := #[1024, 13104, 17914, 1536, 136, 52722, 1792, 36873, 19954, 5632, 8, 40226, 5633, 37017, 7458, 5635, 30576, 5546, 5639, 59361, 7594, 9728, 2176, 42266, 9760, 12339, 11538, 9776, 28679, 11666, 9792, 18612, 9618, 12359, 2532, 1330, 13315, 2448, 1466, 13857, 119, 3378, 14128, 3, 3506, 16448, 13056, 2176, 22087, 30464, 2048, 26112, 34816, 32904, 28679, 39168, 136, 57358, 15025, 238, 57418, 15076, 272, 57495, 37092, 34, 57568, 37041, 3536, 58382, 15008, 510, 58880, 32768, 61695, 58888, 28641, 4113, 58892, 32752, 7697, 58894, 36881, 4351, 58924, 12356, 3856, 58956, 16308, 3584, 59008, 49332, 8226, 59104, 12475, 11762, 59120, 28687, 11554, 59121, 37102, 3362, 59127, 37089, 3328, 59132, 28672, 3840, 59360, 36874, 3570, 59648, 36865, 16639, 59651, 32480, 1211, 59655, 32481, 187, 59662, 36864, 255, 59904, 15280, 19444, 59952, 28676, 4016, 59968, 31668, 2992, 60128, 12288, 4080, 60743, 32484, 1024, 60928, 11185, 16452]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 1
def G (m : Fin 3) : M2 := maskMatrix (![30286, 29592, 6959] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![21100, 7283, 58664] m)
def perm (s : Term47) : Term47 := (#[3, 5, 10, 13, 44, 26, 43, 41, 25, 15, 45, 24, 20, 19, 40, 36, 34, 32, 37, 7, 35, 28, 12, 1, 4, 42, 27, 16, 31, 39, 46, 6, 14, 18, 17, 30, 9, 8, 21, 33, 38, 2, 22, 23, 0, 29, 11] : Array Term47).getD s.val 0

theorem right_inv (m : Fin 3) : G m * Gi m = 1 := by
  fin_cases m <;> decide +kernel

theorem left_inv (m : Fin 3) : Gi m * G m = 1 := by
  fin_cases m <;> decide +kernel

theorem perm_injective : Function.Injective perm := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cross (s : Term47) (m : Fin 3) :
    G m * cyclicOf (position code table) s m =
      cyclicFactor representative (perm s) m * G (m+1) := by
  fin_cases s <;> fin_cases m <;> decide +kernel

theorem equivalent : ActualEquivalence table (binary representative) :=
  actual_equiv_of_cross table representative code G Gi perm right_inv left_inv
    perm_injective cross

theorem solves : table.Solves := source_solves equivalent

theorem integral_geometry :
    (2 : IntegerLocal table solves) = 0 ∧
    ringKrullDim (IntegerLocal table solves) = 139 ∧
    IsRegularLocalRing (IntegerLocal table solves) :=
  source_integral_geometry equivalent

end K17

namespace K18

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/4a/j4ad1a9bc9f607a7c.exp
Recorded original-file SHA-256: cb1cb4aefa5ade45dcd2688f89f5c55a29c4d8d0692998a6b8eed5a413c67f86.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "4a/j4ad1a9bc9f607a7c.exp"
def sourceSHA256 : String := "cb1cb4aefa5ade45dcd2688f89f5c55a29c4d8d0692998a6b8eed5a413c67f86"
def rows : Array Nat := #[12291, 2, 20711, 12339, 4112, 1458, 12531, 4114, 183, 13059, 544, 1357, 14083, 8738, 240, 14147, 21040, 1469, 14211, 28690, 176, 14595, 34, 55136, 14691, 16418, 1968, 14755, 16384, 2749, 16131, 8226, 192, 16388, 37123, 20503, 16452, 4369, 15, 16628, 32786, 7, 24325, 32802, 53264, 39331, 17412, 55440, 40970, 32768, 40983, 41130, 17, 45318, 41210, 32785, 45063, 43411, 32896, 10128, 43427, 4, 48649, 43507, 32900, 46848, 43680, 2176, 16649, 44708, 2197, 45321, 44772, 34952, 61440, 44788, 32797, 45056, 45045, 32904, 49152, 48907, 45857, 16, 49027, 59012, 144, 49125, 19502, 53248, 49140, 6539, 20480, 53235, 32898, 20624, 55683, 32994, 1792, 55715, 17476, 3840, 55779, 50342, 55184, 61695, 4113, 12, 62895, 16401, 269, 63907, 16452, 3072, 64335, 17185, 13, 64387, 5748, 1280, 64417, 19665, 256, 64500, 6532, 9, 64755, 4116, 1289, 65295, 4897, 29, 65445, 19588, 53504, 65475, 17956, 1424, 65520, 6529, 20489]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 2
def G (m : Fin 3) : M2 := maskMatrix (![33345, 37348, 23868] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![33345, 49652, 52597] m)
def perm (s : Term47) : Term47 := (#[16, 18, 12, 7, 44, 40, 26, 36, 25, 13, 19, 8, 29, 34, 30, 9, 21, 15, 43, 20, 35, 32, 39, 1, 5, 45, 2, 6, 11, 23, 10, 33, 37, 31, 4, 22, 14, 41, 28, 27, 46, 0, 42, 3, 38, 17, 24] : Array Term47).getD s.val 0

theorem right_inv (m : Fin 3) : G m * Gi m = 1 := by
  fin_cases m <;> decide +kernel

theorem left_inv (m : Fin 3) : Gi m * G m = 1 := by
  fin_cases m <;> decide +kernel

theorem perm_injective : Function.Injective perm := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cross (s : Term47) (m : Fin 3) :
    G m * cyclicOf (position code table) s m =
      cyclicFactor representative (perm s) m * G (m+1) := by
  fin_cases s <;> fin_cases m <;> decide +kernel

theorem equivalent : ActualEquivalence table (binary representative) :=
  actual_equiv_of_cross table representative code G Gi perm right_inv left_inv
    perm_injective cross

theorem solves : table.Solves := source_solves equivalent

theorem integral_geometry :
    (2 : IntegerLocal table solves) = 0 ∧
    ringKrullDim (IntegerLocal table solves) = 139 ∧
    IsRegularLocalRing (IntegerLocal table solves) :=
  source_integral_geometry equivalent

end K18

end Brent.Paper2.SourceProvenance.Kauers
