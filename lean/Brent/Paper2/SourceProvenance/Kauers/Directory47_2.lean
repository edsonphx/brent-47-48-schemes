import Brent.Paper2.SourceProvenance.Kauers.Core

namespace Brent.Paper2.SourceProvenance.Kauers
open Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue

set_option Elab.async false

namespace K10

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/5a/j5aaedf6c4bff4416.exp
Recorded original-file SHA-256: cc381d9da347763fb3a21a1473b5ead80352852f3b7ea58252acb0c8f51131d3.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "5a/j5aaedf6c4bff4416.exp"
def sourceSHA256 : String := "cc381d9da347763fb3a21a1473b5ead80352852f3b7ea58252acb0c8f51131d3"
def rows : Array Nat := #[6, 1024, 4935, 8, 13363, 1360, 9, 1795, 48871, 10, 1072, 20560, 13, 1792, 3674, 4096, 1803, 48874, 4105, 36739, 48864, 4112, 4, 25399, 4121, 28787, 1367, 4169, 29990, 2, 4329, 35542, 61152, 10713, 2726, 11946, 17683, 1088, 17175, 17689, 29751, 1365, 20480, 1798, 3671, 20493, 24934, 3675, 21513, 31687, 4, 21768, 28791, 1361, 24067, 27350, 3598, 24576, 2566, 52810, 32768, 56022, 3808, 32896, 8230, 544, 32976, 28790, 3820, 32992, 35462, 52960, 33747, 27334, 68, 34261, 24678, 582, 34824, 49356, 1088, 35081, 28796, 3818, 35097, 32908, 25664, 35193, 35366, 8192, 35289, 31446, 3822, 36366, 27238, 3658, 39177, 12, 28394, 40960, 2774, 57568, 41120, 550, 8224, 43530, 3264, 16448, 45283, 25654, 85, 45289, 598, 61111, 53456, 6, 3722, 57568, 518, 52887, 57574, 25702, 599, 58803, 25638, 514, 60936, 33928, 5184, 60942, 3072, 7754, 61209, 33992, 17472, 65027, 3248, 24074, 65033, 33848, 20480]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 3
def G (m : Fin 3) : M2 := maskMatrix (![41357, 14290, 41807] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![10148, 31769, 29435] m)
def perm (s : Term47) : Term47 := (#[16, 19, 36, 44, 7, 13, 25, 21, 30, 23, 37, 1, 8, 6, 9, 17, 28, 3, 27, 35, 41, 2, 38, 32, 0, 24, 22, 14, 43, 45, 46, 42, 15, 31, 5, 29, 11, 4, 39, 20, 33, 10, 12, 18, 34, 40, 26] : Array Term47).getD s.val 0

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

end K10

namespace K11

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/1b/j1b8560e020060ab4.exp-w1
Recorded original-file SHA-256: 1dfc51e0b870fc2cdf7ab2cb95761ffb4571bfc8aedc0007f21b1eb0adadd8a4.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "1b/j1b8560e020060ab4.exp-w1"
def sourceSHA256 : String := "1dfc51e0b870fc2cdf7ab2cb95761ffb4571bfc8aedc0007f21b1eb0adadd8a4"
def rows : Array Nat := #[8, 59468, 6752, 12, 2184, 61440, 34, 16580, 4864, 42, 16452, 5472, 44, 128, 29446, 76, 34824, 60000, 145, 8192, 6800, 153, 8200, 4144, 156, 8, 45114, 204, 32776, 8192, 2056, 60014, 96, 2073, 8194, 32, 2090, 16484, 1120, 2124, 35336, 16480, 2312, 546, 240, 2313, 4155, 48, 2316, 4633, 16442, 2857, 4145, 49, 2858, 32, 1137, 2860, 4113, 16437, 3084, 6801, 16384, 3404, 512, 16586, 3628, 4241, 16390, 6408, 4871, 128, 8194, 4292, 768, 8200, 1092, 3840, 8204, 5248, 33542, 10504, 4389, 1153, 10507, 4148, 1, 10508, 273, 15, 10760, 5473, 1024, 11788, 5521, 6, 20636, 4104, 32778, 22796, 4872, 10, 23884, 4865, 138, 24188, 4097, 2, 24652, 1024, 35846, 27980, 4353, 1166, 28236, 5377, 1030, 32776, 60424, 2560, 32844, 35848, 35328, 32913, 8196, 2688, 32930, 16388, 512, 45201, 4, 2945, 45202, 4100, 769, 45212, 4096, 33545, 49164, 7176, 32768]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 4
def G (m : Fin 3) : M2 := maskMatrix (![9240, 7107, 28058] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![5250, 22424, 63213] m)
def perm (s : Term47) : Term47 := (#[8, 29, 3, 6, 28, 34, 10, 24, 0, 22, 21, 2, 30, 43, 5, 39, 1, 38, 23, 46, 15, 45, 14, 20, 7, 44, 40, 4, 9, 31, 36, 13, 42, 35, 32, 41, 26, 37, 25, 16, 12, 33, 19, 11, 17, 27, 18] : Array Term47).getD s.val 0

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

end K11

namespace K12

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/54/j54a64f6a5ae77815.exp
Recorded original-file SHA-256: aaf9f8bc7e352b82e0a82b535365340c84022f427cdd7d485e683c897b0fe76a.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "54/j54a64f6a5ae77815.exp"
def sourceSHA256 : String := "aaf9f8bc7e352b82e0a82b535365340c84022f427cdd7d485e683c897b0fe76a"
def rows : Array Nat := #[11, 52224, 52076, 12, 3276, 2993, 13, 52236, 4097, 14, 52416, 53468, 176, 30694, 49260, 192, 34790, 10, 2816, 38890, 50796, 3276, 22310, 2720, 3584, 18410, 12, 3822, 30502, 49356, 40640, 39168, 23404, 40645, 17472, 54252, 40647, 1638, 23524, 40651, 56102, 56172, 45067, 5926, 51820, 48048, 30464, 49772, 48327, 5990, 19172, 48869, 30528, 49900, 49344, 55274, 1644, 52160, 38894, 34412, 52416, 1911, 3812, 52928, 18291, 3820, 53456, 30698, 49164, 56000, 3822, 23473, 56001, 17412, 8177, 56007, 4352, 23541, 56012, 23530, 7089, 56272, 30468, 49708, 56513, 18231, 3808, 56576, 38886, 40970, 56752, 30470, 57422, 56768, 38887, 57354, 56784, 30471, 57358, 56960, 61152, 57564, 56963, 26118, 57598, 56965, 13056, 49916, 56974, 48102, 49372, 57024, 39177, 57345, 57025, 819, 3809, 57027, 4368, 57583, 57037, 35626, 1, 57040, 30697, 57356, 57059, 30486, 57582, 60928, 6118, 24684, 61104, 30688, 57452, 61120, 6006, 57572, 61152, 30576, 57580]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 1
def G (m : Fin 3) : M2 := maskMatrix (![52925, 16850, 18370] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![32713, 59412, 43037] m)
def perm (s : Term47) : Term47 := (#[31, 5, 29, 44, 13, 21, 35, 39, 16, 7, 37, 11, 23, 4, 9, 41, 38, 17, 20, 32, 2, 33, 18, 45, 0, 46, 1, 42, 24, 15, 14, 43, 22, 26, 28, 27, 40, 34, 10, 6, 8, 12, 3, 36, 25, 30, 19] : Array Term47).getD s.val 0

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

end K12

namespace K13

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/55/j55c22f3e833ca8ba.exp
Recorded original-file SHA-256: 57cf540d622c95aedd61d29b3333bd62b10458e31d08b3de6c142fccb3348eb7.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "55/j55c22f3e833ca8ba.exp"
def sourceSHA256 : String := "57cf540d622c95aedd61d29b3333bd62b10458e31d08b3de6c142fccb3348eb7"
def rows : Array Nat := #[14, 17, 3549, 15, 5215, 4095, 31, 6201, 2730, 211, 6184, 14890, 221, 187, 53248, 223, 6291, 45056, 255, 5365, 57344, 4126, 5143, 3276, 4383, 4113, 1092, 7443, 4115, 35916, 7696, 5141, 1228, 8445, 55515, 49152, 8927, 45243, 16384, 11552, 20571, 51200, 11795, 14395, 16512, 40981, 5173, 57568, 41075, 51, 53456, 41077, 55379, 61680, 41085, 55392, 15088, 41120, 85, 3328, 41125, 5203, 2816, 41134, 5126, 59180, 41205, 55349, 2560, 42400, 20565, 1024, 42515, 12339, 16448, 43551, 4659, 59978, 43615, 48725, 59904, 43680, 1365, 60159, 43684, 4352, 60145, 43695, 5205, 1279, 43731, 819, 60154, 43735, 47872, 60144, 43743, 47155, 16624, 44448, 20560, 14320, 44451, 3, 14332, 44456, 20563, 64496, 44571, 13877, 60128, 44691, 13104, 59936, 44704, 1285, 59948, 49171, 6171, 32896, 56784, 11, 14335, 56787, 4112, 14327, 56799, 4123, 49151, 60959, 6683, 60074, 61139, 2827, 59946, 61152, 4368, 59938, 61680, 5147, 2048]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 1
def G (m : Fin 3) : M2 := maskMatrix (![57007, 13745, 43972] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![46741, 42385, 12732] m)
def perm (s : Term47) : Term47 := (#[32, 11, 42, 43, 37, 33, 7, 46, 4, 14, 6, 28, 38, 9, 18, 39, 34, 29, 24, 36, 23, 45, 35, 0, 30, 27, 1, 3, 41, 2, 26, 20, 21, 40, 15, 22, 31, 19, 25, 17, 10, 13, 8, 16, 44, 5, 12] : Array Term47).getD s.val 0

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

end K13

namespace K14

/-! Source: http://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/6c/j6c3a25ade251b872.exp
Recorded original-file SHA-256: 4c2ee7e9e66f3032197b08876ad499546599354bbe66df8ef20a5b0fbaaa0b08.
Recovered from DPS48-Kauers-47-audit.zip (SHA-256
71d9cdf8e8aacd7cb33473d3e3b2c540c1c3d4e5878b393573228981bb9d5362).
Canonical term order in the recovered audit; source bytes are not in
that archive. All matrix equalities are independently checked below. -/
def filename : String := "6c/j6c3a25ade251b872.exp"
def sourceSHA256 : String := "4c2ee7e9e66f3032197b08876ad499546599354bbe66df8ef20a5b0fbaaa0b08"
def rows : Array Nat := #[17, 12291, 37008, 34, 48, 39369, 68, 768, 2336, 153, 12288, 51138, 256, 41116, 49344, 544, 28737, 52428, 546, 42746, 192, 801, 4129, 39321, 802, 41114, 37056, 807, 1536, 2352, 809, 24576, 51919, 1024, 44112, 1984, 1088, 29701, 2816, 1345, 22021, 2304, 1570, 1616, 2496, 2201, 12293, 50624, 2313, 29008, 51148, 2457, 43269, 51136, 2857, 24656, 51660, 3369, 80, 63951, 3401, 8448, 10530, 3481, 43264, 59328, 3529, 20485, 14896, 4353, 53261, 12336, 4369, 43272, 45232, 7368, 30981, 14384, 8706, 208, 65487, 8738, 41344, 30663, 12075, 41296, 63439, 17408, 43818, 176, 17412, 3328, 2096, 18211, 42538, 48, 21777, 43274, 37040, 22050, 40970, 36912, 22732, 2304, 6192, 25889, 32, 39337, 26146, 288, 39209, 27439, 256, 6433, 34241, 8192, 6674, 34833, 12289, 37522, 35617, 4097, 39578, 39168, 41105, 51143, 39177, 53248, 51151, 39456, 28817, 53199, 46626, 40960, 6095, 47138, 144, 40911, 47906, 41104, 38855]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 1
def G (m : Fin 3) : M2 := maskMatrix (![9361, 5812, 21682] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![13441, 61784, 62492] m)
def perm (s : Term47) : Term47 := (#[22, 2, 19, 41, 15, 39, 21, 24, 43, 6, 46, 36, 7, 3, 30, 14, 9, 13, 38, 23, 17, 25, 28, 29, 18, 40, 5, 20, 4, 16, 44, 8, 12, 34, 26, 10, 33, 11, 27, 42, 0, 35, 31, 1, 37, 45, 32] : Array Term47).getD s.val 0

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

end K14

end Brent.Paper2.SourceProvenance.Kauers
