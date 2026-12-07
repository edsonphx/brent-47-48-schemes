import Brent.Paper2.SourceProvenance.Kauers.Core

namespace Brent.Paper2.SourceProvenance.Kauers
open Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue

set_option Elab.async false

namespace K0

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1c/j1c3432ba0fa70a8.exp
Recorded original-file SHA-256: c3e697f372b85cf270a5a6800b0aa7f92e1db84752a3c6d93386503d3f4ca7d2.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1c/j1c3432ba0fa70a8.exp"
def sourceSHA256 : String := "c3e697f372b85cf270a5a6800b0aa7f92e1db84752a3c6d93386503d3f4ca7d2"
def rows : Array Nat := #[1, 84, 53653, 2, 16, 3549, 4, 17488, 56079, 11, 80, 55280, 12, 16464, 56576, 16, 8791, 58022, 32, 8736, 546, 112, 8784, 54512, 123, 8272, 54000, 128, 21840, 55311, 132, 17744, 53775, 192, 9552, 8704, 514, 8911, 1092, 2056, 47967, 55308, 2060, 19280, 54272, 2827, 8799, 58560, 2939, 11600, 9216, 3084, 11094, 17408, 3340, 8278, 54416, 3341, 8790, 53910, 3357, 9046, 16902, 3417, 9008, 514, 3449, 8752, 54994, 3451, 8240, 53456, 3963, 11568, 1024, 8194, 255, 2184, 16388, 43615, 59404, 16516, 42320, 10240, 18444, 43870, 18444, 18717, 9182, 16388, 19231, 8927, 57476, 19263, 11728, 8192, 22540, 4334, 2056, 27421, 8413, 32896, 28679, 95, 54464, 28684, 61520, 55296, 30732, 61664, 53248, 30734, 239, 56392, 31244, 8429, 1088, 31500, 8285, 33984, 49164, 41045, 34816, 53260, 4181, 55301, 53261, 85, 53925, 53277, 8277, 33440, 53380, 4096, 53261, 53414, 8192, 544, 61572, 61440, 2048]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 2
def G (m : Fin 3) : M2 := maskMatrix (![61733, 17037, 5964] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![46372, 10315, 13032] m)
def perm (s : Term47) : Term47 := (#[42, 32, 46, 11, 4, 35, 36, 23, 2, 12, 6, 0, 34, 17, 14, 29, 22, 30, 27, 39, 31, 25, 45, 41, 15, 37, 28, 9, 18, 19, 24, 40, 44, 20, 33, 8, 13, 43, 26, 21, 38, 16, 7, 1, 5, 3, 10] : Array Term47).getD s.val 0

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

end K0

namespace K1

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1b/j1b8560e020060ab4.exp-w2
Recorded original-file SHA-256: 180e0faf88b3a7edd4f17b26ff3ca83bada7c53053b4d74fc2011dd4be538173.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1b/j1b8560e020060ab4.exp-w2"
def sourceSHA256 : String := "180e0faf88b3a7edd4f17b26ff3ca83bada7c53053b4d74fc2011dd4be538173"
def rows : Array Nat := #[1, 8201, 4112, 4, 10640, 1111, 6, 45200, 257, 13, 8192, 15256, 14, 45056, 21512, 16, 10380, 8224, 32, 9280, 2984, 36, 62608, 258, 96, 58496, 514, 176, 10368, 13415, 189, 41088, 12801, 224, 59520, 41992, 256, 2179, 16448, 512, 2992, 1112, 516, 2960, 1108, 1536, 2944, 1028, 2048, 14464, 21511, 2062, 45184, 21505, 2212, 62849, 2, 2228, 10369, 5191, 2229, 41089, 4097, 2272, 58752, 1026, 2484, 2689, 1092, 3328, 2176, 50280, 3504, 2688, 1124, 4096, 6, 32896, 16384, 1632, 1192, 16416, 1120, 2216, 16896, 2912, 1032, 19680, 1422, 1024, 19936, 2190, 33832, 19952, 2702, 32, 24032, 142, 32776, 24576, 96, 2056, 32768, 24576, 43784, 32782, 45264, 264, 32812, 61652, 256, 32813, 8196, 11144, 32829, 41092, 8704, 32992, 57472, 41480, 36909, 36, 2184, 41486, 219, 8, 45069, 32, 2200, 45582, 11, 17432, 45583, 43, 16, 45838, 139, 17408, 48384, 128, 50184]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 3
def G (m : Fin 3) : M2 := maskMatrix (![5160, 31854, 44900] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![5160, 14170, 45373] m)
def perm (s : Term47) : Term47 := (#[5, 20, 2, 39, 21, 31, 35, 32, 41, 9, 38, 13, 44, 16, 33, 19, 36, 30, 37, 4, 23, 25, 11, 7, 17, 29, 18, 42, 12, 26, 40, 27, 28, 22, 15, 43, 45, 1, 46, 14, 0, 34, 24, 8, 10, 6, 3] : Array Term47).getD s.val 0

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

end K1

namespace K2

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/72/j721607e0797f289d.exp
Recorded original-file SHA-256: 0dd4d2c0eb3f6539d0c419759080e9e8dd0836ae3a64b9b07dd8d1ffa1017093.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "72/j721607e0797f289d.exp"
def sourceSHA256 : String := "0dd4d2c0eb3f6539d0c419759080e9e8dd0836ae3a64b9b07dd8d1ffa1017093"
def rows : Array Nat := #[1, 17412, 40916, 5, 39312, 38270, 11, 20480, 38356, 128, 36241, 45067, 129, 16721, 37385, 131, 20560, 36873, 133, 40080, 36907, 161, 1365, 17108, 176, 5, 40970, 229, 1280, 49278, 4097, 4, 43530, 4241, 48801, 8706, 4273, 48805, 58078, 8867, 48734, 16596, 12467, 48800, 49164, 12979, 48814, 208, 13235, 48798, 16388, 13747, 48784, 80, 16385, 1024, 11902, 16577, 49072, 8882, 16609, 48048, 57982, 17091, 45232, 144, 17413, 2457, 9428, 17573, 47883, 24788, 17605, 45714, 8336, 17668, 48537, 33908, 17844, 11, 160, 17860, 48530, 176, 19983, 45056, 34004, 21765, 9, 41120, 21941, 48795, 24692, 21973, 48786, 8224, 24803, 48816, 49244, 32769, 16448, 39177, 32771, 20544, 38153, 32776, 36240, 21765, 32781, 40336, 38341, 33283, 45120, 17620, 34056, 48528, 49344, 34819, 20624, 37076, 34821, 37008, 37008, 34824, 36253, 53456, 34825, 19869, 38100, 35080, 48541, 17412, 36355, 45200, 49296, 40961, 64, 18644, 60933, 144, 49364]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 1
def G (m : Fin 3) : M2 := maskMatrix (![46360, 46169, 9417] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![5810, 29846, 25735] m)
def perm (s : Term47) : Term47 := (#[3, 5, 10, 7, 1, 38, 16, 20, 37, 44, 36, 35, 24, 21, 28, 29, 33, 17, 25, 31, 19, 30, 41, 26, 27, 45, 34, 39, 15, 32, 43, 42, 18, 0, 9, 12, 6, 22, 46, 8, 4, 11, 2, 23, 14, 40, 13] : Array Term47).getD s.val 0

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

end K2

namespace K3

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/05/j05133b035125fc9.exp
Recorded original-file SHA-256: 4a9844332407f8c5563272d599128c5c0159455597e8b86c2e1607dc7614d2eb.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "05/j05133b035125fc9.exp"
def sourceSHA256 : String := "4a9844332407f8c5563272d599128c5c0159455597e8b86c2e1607dc7614d2eb"
def rows : Array Nat := #[1, 19226, 56592, 7, 16816, 56663, 1028, 18712, 60944, 1799, 16513, 56932, 1911, 19535, 55840, 2730, 19256, 43536, 3759, 27448, 16, 4096, 8226, 53440, 4113, 16452, 56320, 4352, 16515, 55904, 4368, 19533, 56864, 5396, 19528, 65024, 5655, 16449, 56834, 5671, 52416, 61440, 5751, 16463, 55808, 5799, 49152, 45066, 7082, 16520, 47616, 7855, 32904, 4096, 9767, 20560, 53250, 16384, 8736, 240, 16448, 20047, 56608, 16449, 19279, 56576, 16452, 17472, 65280, 16455, 16704, 56578, 17271, 19520, 64000, 17408, 17328, 43600, 17959, 61695, 53248, 20135, 61440, 10, 20138, 19376, 43520, 22055, 27759, 53280, 28672, 8224, 53386, 28791, 16448, 55298, 40615, 32896, 20490, 40960, 8192, 186, 41120, 16545, 56679, 41121, 16401, 56577, 41127, 16560, 56583, 41130, 16384, 47873, 42663, 4113, 53260, 43680, 16784, 61012, 44455, 16512, 48644, 44708, 16656, 60929, 44711, 4368, 15, 44719, 20480, 1, 46759, 24737, 53354, 50855, 45232, 53258, 61095, 24976, 90]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 5
def G (m : Fin 3) : M2 := maskMatrix (![35758, 49558, 56196] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![33702, 28404, 8667] m)
def perm (s : Term47) : Term47 := (#[6, 46, 34, 37, 27, 10, 8, 44, 19, 11, 26, 12, 25, 18, 17, 20, 33, 16, 13, 29, 28, 3, 22, 14, 42, 0, 7, 39, 24, 40, 31, 41, 35, 5, 23, 30, 38, 2, 36, 45, 32, 43, 15, 21, 4, 9, 1] : Array Term47).getD s.val 0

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

end K3

namespace K4

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1b/j1b8560e020060ab4.exp-s2
Recorded original-file SHA-256: 79024b35e9753eb3d5cb840fdee0ff665781d891828b4c3dfd88cba7152c7c06.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1b/j1b8560e020060ab4.exp-s2"
def sourceSHA256 : String := "79024b35e9753eb3d5cb840fdee0ff665781d891828b4c3dfd88cba7152c7c06"
def rows : Array Nat := #[1, 27401, 4358, 2, 62096, 4506, 16, 4, 26118, 32, 64, 43562, 64, 1024, 4867, 68, 3439, 4355, 69, 2831, 4353, 70, 608, 4385, 128, 16384, 8063, 136, 53426, 4511, 137, 24578, 4465, 138, 61616, 4497, 272, 2154, 17414, 512, 32994, 17610, 784, 98, 17444, 886, 96, 32, 905, 2, 96, 1024, 28172, 5123, 1296, 2060, 25604, 2176, 41664, 5327, 2688, 32960, 42180, 3200, 25088, 5236, 3206, 512, 4144, 3209, 24576, 4208, 4096, 32951, 34822, 4353, 5, 6, 4744, 32946, 142, 8224, 2111, 34826, 8564, 2159, 2, 8706, 80, 138, 12320, 191, 34824, 12426, 176, 128, 16384, 63424, 6147, 17412, 1280, 4099, 18562, 62144, 4235, 24608, 2240, 43016, 25968, 2048, 8192, 27264, 192, 41088, 32896, 15116, 6159, 33921, 27404, 4103, 34824, 20480, 4239, 36992, 32780, 26632, 38272, 12, 24576, 39552, 32768, 57472, 49280, 64256, 6152, 49285, 2816, 4096, 49290, 61440, 4224]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 5
def G (m : Fin 3) : M2 := maskMatrix (![17025, 6777, 23343] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![10305, 38872, 46381] m)
def perm (s : Term47) : Term47 := (#[0, 11, 22, 19, 2, 10, 24, 33, 41, 27, 42, 17, 34, 26, 12, 16, 18, 45, 43, 37, 25, 32, 20, 35, 28, 29, 40, 6, 8, 44, 3, 7, 23, 5, 4, 30, 21, 36, 46, 1, 31, 14, 15, 13, 38, 39, 9] : Array Term47).getD s.val 0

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

end K4

end Brent.Paper2.SourceProvenance.Kauers
