import Brent.Paper2.SourceProvenance.Kauers.Core

namespace Brent.Paper2.SourceProvenance.Kauers
open Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue

set_option Elab.async false

namespace K5

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1a/j1ac63ebac348ade3.exp
Recorded original-file SHA-256: 852972aaa5247df640539f28bcdca2bac728342ff35da4e8daa9431b413c340f.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1a/j1ac63ebac348ade3.exp"
def sourceSHA256 : String := "852972aaa5247df640539f28bcdca2bac728342ff35da4e8daa9431b413c340f"
def rows : Array Nat := #[1, 48251, 2941, 2, 64575, 1904, 7, 48255, 54653, 10, 63615, 30464, 14, 47231, 6526, 514, 204, 1632, 544, 60450, 2720, 599, 52224, 1696, 748, 8430, 2668, 770, 52236, 1648, 771, 47996, 2174, 816, 48242, 2173, 817, 11490, 2685, 1021, 57582, 2570, 1360, 48247, 54909, 1367, 15615, 55933, 1799, 47991, 58958, 2391, 61695, 28791, 2397, 28791, 31869, 2570, 119, 26112, 2720, 59767, 43520, 3074, 12543, 5745, 3084, 45175, 6781, 3808, 47479, 10830, 4368, 47989, 2126, 4627, 8940, 2158, 4640, 52226, 2208, 4695, 60928, 160, 4861, 238, 102, 6391, 39287, 32846, 8736, 4575, 2176, 21079, 13311, 59022, 21840, 47999, 59006, 21847, 52239, 2160, 22103, 65295, 112, 22109, 34943, 28286, 23639, 255, 26118, 25943, 4367, 2048, 43680, 4479, 34816, 45655, 4607, 32904, 49696, 12799, 10882, 50519, 57855, 43530, 52416, 45439, 10877, 52430, 8687, 2175, 53239, 24959, 41597, 53245, 61935, 119, 64765, 4591, 2056]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 0
def G (m : Fin 3) : M2 := maskMatrix (![42886, 29108, 9971] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![11173, 45524, 64649] m)
def perm (s : Term47) : Term47 := (#[6, 19, 11, 44, 26, 22, 2, 24, 43, 3, 28, 23, 30, 21, 10, 33, 0, 16, 8, 29, 5, 12, 34, 45, 46, 14, 38, 39, 15, 1, 41, 42, 27, 17, 7, 40, 18, 9, 31, 35, 32, 20, 37, 25, 4, 36, 13] : Array Term47).getD s.val 0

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

end K5

namespace K6

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/28/j2811c1388611a575.exp
Recorded original-file SHA-256: bf91af743e1e4d2f42220cba2acb648f9173b2d08c643c0779b34021f34285b3.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "28/j2811c1388611a575.exp"
def sourceSHA256 : String := "bf91af743e1e4d2f42220cba2acb648f9173b2d08c643c0779b34021f34285b3"
def rows : Array Nat := #[2, 1746, 27831, 8, 56079, 4096, 272, 1761, 27660, 1024, 1506, 27840, 1298, 1762, 27814, 2048, 20663, 4103, 2176, 6128, 4107, 4112, 60172, 24576, 4353, 3, 26118, 4368, 9, 26889, 4369, 24756, 26375, 4371, 178, 27111, 4377, 24591, 35081, 5136, 2818, 27024, 5139, 2, 27126, 5148, 2816, 2448, 6160, 57351, 61449, 6931, 176, 30951, 8192, 24711, 56327, 8224, 10176, 7367, 8464, 231, 15369, 8706, 48, 31911, 8736, 144, 15591, 9248, 2016, 15557, 10000, 224, 15523, 10256, 7, 38409, 10272, 8368, 7911, 10368, 24816, 12809, 10464, 1792, 15011, 14609, 24759, 30215, 16384, 59407, 40960, 16656, 1551, 14601, 16662, 1536, 14755, 16665, 15, 39177, 17412, 768, 2720, 17472, 2304, 14736, 17476, 9456, 7088, 17478, 1776, 14770, 17484, 11008, 6544, 18560, 59136, 12297, 20198, 240, 14499, 27876, 10224, 6817, 34824, 12288, 4097, 34944, 36864, 4105, 45337, 24576, 38921, 55312, 57344, 36873, 58604, 8192, 6273]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 0
def G (m : Fin 3) : M2 := maskMatrix (![6761, 8580, 29289] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![40920, 8580, 46666] m)
def perm (s : Term47) : Term47 := (#[15, 10, 25, 41, 45, 20, 44, 3, 36, 0, 40, 22, 9, 2, 23, 11, 1, 29, 19, 26, 31, 34, 30, 27, 39, 35, 21, 18, 42, 24, 5, 6, 46, 12, 32, 4, 13, 14, 8, 16, 17, 43, 37, 38, 28, 7, 33] : Array Term47).getD s.val 0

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

end K6

namespace K7

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1b/j1b8560e020060ab4.exp
Recorded original-file SHA-256: c4a9b858c98ffc9b761e0f31078492aba76f818cc454facedb46dd238bc5e5ee.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1b/j1b8560e020060ab4.exp"
def sourceSHA256 : String := "c4a9b858c98ffc9b761e0f31078492aba76f818cc454facedb46dd238bc5e5ee"
def rows : Array Nat := #[2, 62616, 49597, 5, 64776, 38064, 6, 25608, 48048, 14, 27905, 11, 15, 64769, 50367, 51, 61656, 49584, 54, 8200, 27568, 68, 62856, 38077, 70, 58504, 46781, 102, 41096, 26208, 238, 41181, 6, 255, 61661, 50410, 8736, 62207, 50408, 8804, 33416, 17504, 13104, 64783, 50352, 13109, 35336, 17584, 16388, 62447, 50360, 16390, 34024, 52400, 20485, 61663, 50400, 20534, 32936, 52320, 24582, 49388, 52416, 25124, 58094, 50376, 25397, 8194, 50240, 26208, 512, 17472, 28726, 49324, 52224, 29236, 41130, 96, 29402, 53469, 50412, 29493, 27142, 176, 29499, 7425, 50356, 30513, 2560, 17408, 36870, 8204, 52144, 36873, 61660, 49594, 36918, 24588, 2992, 36920, 45276, 49590, 37078, 41164, 1542, 37110, 57548, 50890, 37588, 49356, 49356, 37685, 49164, 49152, 39231, 40960, 24576, 39279, 8192, 25664, 39312, 64768, 38079, 39327, 60416, 46271, 39377, 32000, 38075, 39391, 27648, 45243, 40411, 3072, 1028, 57358, 49372, 12, 61152, 3328, 4]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 0
def G (m : Fin 3) : M2 := maskMatrix (![50868, 16154, 60328] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![37214, 47010, 6710] m)
def perm (s : Term47) : Term47 := (#[37, 27, 41, 31, 46, 11, 17, 26, 25, 19, 44, 6, 34, 12, 0, 42, 45, 32, 10, 33, 2, 43, 24, 22, 20, 16, 8, 35, 1, 18, 38, 23, 9, 4, 36, 30, 21, 39, 7, 3, 28, 14, 40, 13, 15, 5, 29] : Array Term47).getD s.val 0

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

end K7

namespace K8

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1b/j1b8560e020060ab4.exp-s1
Recorded original-file SHA-256: 8b58b9756e95961f805d6900dcdd3b4ec3310b6e144170cdcdeeb18bb3d8dce9.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1b/j1b8560e020060ab4.exp-s1"
def sourceSHA256 : String := "8b58b9756e95961f805d6900dcdd3b4ec3310b6e144170cdcdeeb18bb3d8dce9"
def rows : Array Nat := #[5, 68, 3860, 8, 8262, 2832, 272, 58434, 19232, 276, 1028, 1792, 280, 57414, 2816, 1360, 17472, 19488, 2048, 8330, 16608, 2320, 60490, 16384, 2560, 136, 61675, 2562, 4233, 4107, 2565, 4097, 7685, 2576, 2056, 28672, 2579, 4169, 4096, 2580, 6209, 7682, 2592, 32896, 40960, 2640, 2048, 28162, 2720, 32768, 15136, 2728, 32832, 6912, 2735, 64, 6402, 3333, 4165, 3588, 3348, 7237, 3584, 3408, 19520, 19968, 3544, 16448, 2560, 4352, 514, 112, 4356, 4676, 2068, 4361, 4166, 16, 6144, 5050, 224, 6656, 4536, 33003, 6658, 4281, 11, 6660, 257, 7, 7172, 4933, 4, 14880, 6576, 32768, 21760, 512, 2148, 22528, 4880, 228, 23040, 4368, 33004, 31234, 4112, 10, 31264, 6416, 32770, 31332, 6464, 2, 31455, 4160, 2050, 33168, 58944, 32, 34256, 17984, 2080, 34816, 8224, 160, 35360, 32800, 32800, 43520, 32, 32923, 43522, 4128, 27, 43535, 4096, 2067, 49620, 5696, 2048]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 2
def G (m : Fin 3) : M2 := maskMatrix (![33810, 60367, 11869] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![33810, 30121, 16269] m)
def perm (s : Term47) : Term47 := (#[7, 3, 8, 44, 6, 16, 24, 10, 39, 38, 9, 5, 23, 4, 2, 20, 21, 30, 36, 17, 11, 33, 19, 29, 40, 28, 0, 1, 46, 31, 27, 45, 18, 42, 35, 41, 32, 37, 25, 34, 12, 22, 43, 15, 14, 13, 26] : Array Term47).getD s.val 0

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

end K8

namespace K9

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/a4/ja4257b2ce026a25.exp
Recorded original-file SHA-256: e4c69b46c324bb6a112ba3ff67a2676025224f4b314d8f444e35565196859238.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "a4/ja4257b2ce026a25.exp"
def sourceSHA256 : String := "e4c69b46c324bb6a112ba3ff67a2676025224f4b314d8f444e35565196859238"
def rows : Array Nat := #[5, 8226, 1396, 6, 37017, 32012, 7, 8233, 20689, 10, 11154, 4369, 14, 39826, 1, 112, 1, 41006, 128, 4113, 29187, 134, 39057, 28673, 160, 272, 26214, 181, 514, 113, 224, 257, 6, 12470, 3476, 3084, 13237, 26450, 1028, 13840, 1364, 50760, 14000, 340, 1536, 15287, 12246, 16832, 15293, 27538, 256, 20480, 4, 2692, 20656, 1028, 2572, 26208, 20561, 33292, 26336, 21585, 516, 32768, 53465, 36108, 32774, 38045, 3340, 36864, 9, 41169, 36871, 523, 209, 36886, 408, 24576, 36976, 2049, 40972, 37046, 2448, 27677, 37052, 2962, 17, 37143, 42846, 16384, 38416, 3412, 49164, 39189, 8978, 5221, 39199, 43922, 4097, 39312, 8225, 20513, 39319, 43169, 20481, 39349, 306, 96, 39392, 513, 36, 39863, 3572, 192, 40112, 1876, 68, 40960, 3540, 52428, 43680, 10070, 17476, 48048, 8230, 1412, 48053, 25698, 1284, 57344, 3332, 12, 58976, 22609, 32780, 60336, 516, 132, 61152, 22353, 4]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 3
def G (m : Fin 3) : M2 := maskMatrix (![33250, 17350, 19646] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![35604, 43165, 51291] m)
def perm (s : Term47) : Term47 := (#[7, 16, 36, 44, 19, 15, 18, 12, 29, 3, 22, 10, 27, 1, 0, 4, 11, 39, 24, 35, 42, 20, 33, 21, 30, 34, 43, 8, 6, 37, 45, 40, 26, 13, 25, 28, 14, 23, 46, 5, 31, 9, 17, 2, 32, 38, 41] : Array Term47).getD s.val 0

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

end K9

end Brent.Paper2.SourceProvenance.Kauers
