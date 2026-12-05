import Brent.Paper2.SourceProvenance.Kauers.CatalogueCoverage

/-! Four actual unordered tables from the complete 2026-12-05 download
of the 99,101-file x47 snapshot. The raw archive is bound externally by
SHA-256 and a literal per-file permutation replay. The Lean declarations
below certify the exact four canonical tensors and their symmetry words.
No assertion about TLS authentication or a successful kernel run. -/
namespace Brent.Paper2.CatalogueExtension
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.Vectrix.Catalogue Brent.Paper2.Originix.Kauers
set_option Elab.async false

namespace Canonical0
-- 52319 files; first source x47/00/j0033b234d3b9f7f.exp
-- SHA-256 3f7d141d494a93fd4a674bae2a31e96e413a8eaa05a224d986afd98641e8051e
def rows : Array Nat := #[6, 3328, 256, 8, 60910, 47784, 9, 782, 18007, 10, 3552, 19544, 13, 768, 4097, 64, 25966, 47528, 73, 776, 4866, 80, 4638, 17751, 88, 4625, 9009, 96, 25193, 512, 160, 25113, 19624, 208, 4633, 8194, 345, 514, 17476, 1024, 3795, 18776, 1033, 771, 17748, 1536, 735, 1024, 1792, 543, 17239, 1802, 528, 17745, 1849, 521, 514, 1881, 527, 18263, 1887, 512, 273, 1952, 537, 17922, 2048, 49683, 19112, 2128, 4627, 18020, 3328, 531, 16388, 4168, 45243, 34952, 13322, 2992, 2056, 20480, 15843, 17752, 20488, 12339, 35224, 21002, 544, 17472, 21514, 3536, 19800, 22528, 12819, 19656, 24576, 28086, 2048, 28672, 28134, 45992, 28682, 2944, 6408, 28712, 37529, 8736, 28744, 28006, 48040, 28750, 2816, 4352, 28832, 37401, 10920, 36864, 26803, 18088, 36928, 47283, 35496, 37888, 2227, 19464, 39072, 25273, 20136, 39104, 45753, 544, 40608, 697, 17408, 53248, 14515, 32776, 63648, 37561, 2184]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 0
def G (m : Fin 3) : M2 := maskMatrix (![33825, 33825, 33825] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![33825, 33825, 33825] m)
def perm (s : Term47) : Term47 := (#[29, 0, 28, 34, 22, 46, 14, 27, 42, 31, 37, 41, 7, 6, 3, 44, 26, 12, 13, 40, 18, 25, 11, 17, 19, 39, 21, 10, 24, 16, 8, 33, 5, 45, 43, 35, 1, 15, 32, 23, 38, 30, 4, 9, 36, 2, 20] : Array Term47).getD s.val 0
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
end Canonical0

namespace Canonical1
-- 1768 files; first source x47/00/j00379b14491fd1e.exp
-- SHA-256 4064a139a02537ccb50e2b804b330722265a1199c08d22b0cca11ed4ac96f078
def rows : Array Nat := #[1, 57351, 16, 2, 59248, 15648, 6, 59136, 16525, 8, 36864, 273, 13, 57344, 14611, 16, 61167, 32, 48, 61152, 14880, 50, 61161, 12320, 96, 60944, 16522, 128, 4368, 546, 192, 57616, 15891, 205, 57345, 12307, 256, 58674, 192, 768, 59184, 19792, 770, 58164, 3344, 1792, 59152, 12541, 1798, 58881, 53277, 1858, 34953, 8224, 1888, 61065, 57376, 1986, 33040, 15409, 1994, 32769, 4113, 2048, 50448, 3276, 3328, 58640, 20068, 3520, 58708, 3616, 4034, 34132, 3072, 4352, 60938, 128, 8448, 60985, 16512, 8704, 61088, 18976, 8752, 61156, 2592, 10080, 21897, 49152, 12128, 21776, 17064, 12256, 21844, 544, 18182, 56585, 32896, 30464, 60928, 12426, 30470, 60937, 36992, 30517, 9, 4096, 30560, 60929, 41098, 30653, 1, 8194, 34816, 17408, 2184, 42848, 21761, 32904, 49408, 58625, 16516, 50950, 54529, 49164, 52224, 58368, 18708, 52237, 57348, 2320, 52998, 54272, 16796, 53006, 53252, 272, 65341, 4, 2048]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 2
def G (m : Fin 3) : M2 := maskMatrix (![16798, 49538, 25281] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![26868, 10772, 60481] m)
def perm (s : Term47) : Term47 := (#[0, 23, 35, 36, 12, 4, 11, 2, 42, 32, 46, 6, 30, 29, 22, 39, 31, 41, 27, 45, 25, 34, 17, 14, 15, 38, 21, 33, 8, 26, 43, 13, 20, 7, 1, 3, 16, 5, 37, 44, 18, 19, 28, 9, 24, 40, 10] : Array Term47).getD s.val 0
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
end Canonical1

namespace Canonical2
-- 26413 files; first source x47/00/j00baf1e1388fd0d.exp
-- SHA-256 d7e95fc4af8aee06b926df3ab168c0634a7b8ab975687d3758fa2c475b07cf8d
def rows : Array Nat := #[32, 62168, 53259, 224, 61957, 45611, 1536, 16995, 54795, 3069, 63843, 56075, 3549, 63848, 53771, 3584, 16935, 54349, 3822, 63878, 36873, 7421, 61455, 35216, 8192, 3003, 53248, 8194, 1911, 53260, 8706, 16950, 53261, 8736, 63895, 53257, 9218, 5990, 53516, 11261, 1638, 56332, 11266, 21031, 53533, 11402, 4352, 257, 11470, 63623, 32777, 11517, 1, 56469, 12285, 1639, 54540, 23437, 24582, 408, 24576, 47872, 2827, 24582, 30464, 41227, 24646, 63368, 40971, 24678, 62093, 45067, 24710, 29189, 45339, 26208, 63758, 37387, 26766, 28934, 37128, 27533, 8, 12955, 27581, 65288, 41483, 27645, 65280, 43787, 27786, 2184, 4096, 44170, 20485, 272, 48013, 16910, 667, 53248, 11, 53915, 53261, 7, 53883, 53309, 61447, 33323, 53469, 61991, 53803, 53501, 551, 55163, 54029, 24583, 53576, 56077, 8709, 53627, 56205, 8704, 427, 56317, 5, 56443, 56573, 546, 56512, 56589, 16901, 53835, 57344, 45067, 2448, 57358, 28679, 33048, 64765, 61996, 55696]
def table : BinaryTable := point rows
def representative : BinaryPoint := .at47
def code : Fin 6 := 0
def G (m : Fin 3) : M2 := maskMatrix (![55729, 54830, 62055] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![23649, 22059, 38467] m)
def perm (s : Term47) : Term47 := (#[20, 41, 40, 24, 19, 13, 5, 42, 37, 38, 10, 44, 9, 28, 8, 12, 16, 17, 18, 46, 36, 0, 1, 3, 2, 25, 6, 39, 31, 35, 7, 11, 45, 34, 30, 27, 26, 21, 14, 22, 23, 29, 33, 15, 32, 4, 43] : Array Term47).getD s.val 0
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
end Canonical2

namespace Canonical3
-- 18601 files; first source x47/01/j019fb8d4d29bc9e.exp
-- SHA-256 a86f48eb633f27d793236f0c593bf45b452e7b5c697c62a454b963ce8b647b79
def rows : Array Nat := #[1, 61835, 39050, 2, 64048, 38943, 6, 19072, 52719, 11, 61824, 16, 14, 16768, 272, 256, 106, 51338, 544, 3238, 51274, 1014, 3712, 52735, 1021, 384, 273, 2048, 43616, 39151, 2054, 17536, 65263, 2118, 2176, 8704, 2176, 11398, 39098, 2182, 19584, 12816, 2294, 128, 61166, 2816, 96, 224, 2992, 3718, 32, 3072, 2752, 52511, 3074, 1472, 287, 3584, 192, 3808, 3616, 3264, 49888, 3808, 3204, 544, 3824, 132, 52972, 4080, 3716, 52703, 4081, 388, 275, 19458, 39168, 34816, 25888, 102, 51306, 26112, 52326, 51434, 28160, 52224, 26848, 28288, 52360, 43146, 28304, 136, 8194, 32641, 4488, 34952, 47872, 65382, 128, 50305, 61830, 39066, 50314, 37248, 4112, 52224, 64598, 38938, 52226, 40016, 38928, 52768, 3161, 2186, 53041, 393, 2, 56864, 153, 2184, 60928, 52309, 2176, 63234, 65376, 38927, 63241, 4480, 4097, 64514, 144, 14, 65024, 149, 2182, 65280, 65381, 39055, 65281, 4485, 39049]
def table : BinaryTable := point rows
def representative : BinaryPoint := .km47
def code : Fin 6 := 0
def G (m : Fin 3) : M2 := maskMatrix (![10270, 50900, 18325] m)
def Gi (m : Fin 3) : M2 := maskMatrix (![19842, 37210, 47193] m)
def perm (s : Term47) : Term47 := (#[37, 27, 46, 31, 41, 34, 10, 1, 35, 28, 14, 39, 23, 38, 15, 29, 5, 0, 42, 22, 24, 2, 43, 45, 32, 7, 8, 6, 3, 30, 21, 36, 44, 4, 9, 11, 17, 33, 20, 16, 19, 40, 13, 18, 12, 26, 25] : Array Term47).getD s.val 0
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
end Canonical3

def x47Canonical (i : Fin 4) : BinaryTable :=
  (![Canonical0.table, Canonical1.table, Canonical2.table, Canonical3.table] : Fin 4 → BinaryTable) i
def x47Representative (i : Fin 4) : BinaryPoint :=
  (![Canonical0.representative, Canonical1.representative, Canonical2.representative, Canonical3.representative] : Fin 4 → BinaryPoint) i
theorem x47_canonical_equivalence (i : Fin 4) :
    ActualEquivalence (x47Canonical i) (binary (x47Representative i)) := by
  fin_cases i
  · exact Canonical0.equivalent
  · exact Canonical1.equivalent
  · exact Canonical2.equivalent
  · exact Canonical3.equivalent
theorem x47_canonical_classes (i : Fin 4) :
    x47Representative i = .at47 ∨ x47Representative i = .km47 := by
  fin_cases i <;> decide +kernel

/-- Group-ordered, normalized inventory: within each group files are
ordered lexicographically by original filename in the external receipt. -/
def x47Group (i : Fin 99101) : Fin 4 :=
  if i.val < 52319 then 0 else if i.val < 54087 then 1 else
    if i.val < 80500 then 2 else 3

def x47Normalized (i : Fin 99101) : BinaryTable := x47Canonical (x47Group i)

def x47NormalizedCoverage : X47Coverage x47Normalized x47Canonical where
  representative := x47Representative
  equivalence := x47_canonical_equivalence
  index := x47Group
  permutation := fun _ => Equiv.refl _
  literal := by intro i s m; rfl

/-- All source orders of the concrete normalized inventory. In the
ordered snapshot module p is the decoded, replayed archive permutation. -/
noncomputable def x47Ordered (p : Fin 99101 → Equiv.Perm Term47)
    (i : Fin 99101) : BinaryTable :=
  (termPermutation (ZMod 2) Vertex Term47 (p i)).pullPoint (x47Normalized i)

noncomputable def x47OrderedCoverage (p : Fin 99101 → Equiv.Perm Term47) :
    X47Coverage (x47Ordered p) x47Canonical where
  representative := x47Representative
  equivalence := x47_canonical_equivalence
  index := x47Group
  permutation := p
  literal := by
    intro i s m
    exact cyclic_relabel (x47Normalized i) (p i) s m

theorem x47_normalized_extension (i : Fin 99101) :
    ∃ p : BinaryPoint, (p = .at47 ∨ p = .km47) ∧
      ActualEquivalence (x47Normalized i) (binary p) :=
  x47_extension x47NormalizedCoverage x47_canonical_classes i

theorem x47_ordered_extension (p : Fin 99101 → Equiv.Perm Term47)
    (i : Fin 99101) :
    ∃ q : BinaryPoint, (q = .at47 ∨ q = .km47) ∧
      ActualEquivalence (x47Ordered p i) (binary q) :=
  x47_extension (x47OrderedCoverage p) x47_canonical_classes i

/-- Construct a genuine permutation by composing swaps; no expensive
finite injectivity proof over the 99,101 records is required. -/
def decodeSwaps (digits : Term47 → Term47) : Equiv.Perm Term47 :=
  (List.finRange 47).foldl
    (fun acc i => (Equiv.swap i (digits i)).trans acc) (Equiv.refl _)

/-- Original 47/ term order, from the downloaded bytes; source index
is the existing Directory47 index, not the lexicographic file order. -/
def original47Digits (i : Directory47Index) (s : Term47) : Term47 :=
  (#[#[45, 45, 43, 18, 10, 36, 18, 19, 34, 10, 16, 14, 20, 45, 27, 27, 33, 20, 30, 40, 30, 23, 42, 45, 24, 35, 43, 34, 28, 44, 46, 33, 43, 36, 42, 38, 36, 39, 39, 46, 44, 41, 46, 46, 46, 46, 46],
    #[25, 26, 33, 34, 12, 13, 28, 15, 16, 23, 46, 13, 28, 27, 16, 23, 24, 27, 39, 21, 29, 30, 32, 31, 25, 26, 26, 31, 39, 30, 32, 32, 33, 36, 34, 42, 37, 40, 38, 46, 46, 42, 42, 43, 45, 46, 46],
    #[6, 22, 21, 9, 42, 24, 8, 43, 31, 14, 38, 44, 26, 39, 37, 38, 40, 27, 28, 35, 44, 24, 38, 31, 32, 41, 33, 32, 29, 29, 42, 43, 36, 40, 37, 41, 38, 41, 46, 39, 44, 44, 46, 44, 44, 45, 46],
    #[37, 30, 32, 3, 34, 41, 16, 8, 28, 34, 36, 17, 35, 25, 28, 20, 19, 22, 44, 39, 41, 36, 33, 28, 44, 35, 29, 32, 41, 44, 30, 46, 44, 33, 38, 37, 38, 39, 43, 40, 45, 43, 43, 43, 46, 45, 46],
    #[24, 32, 13, 17, 13, 12, 14, 18, 17, 27, 30, 35, 13, 36, 17, 38, 41, 44, 42, 19, 20, 37, 43, 37, 24, 25, 39, 32, 29, 34, 33, 36, 34, 44, 45, 42, 38, 43, 40, 45, 45, 44, 44, 43, 44, 45, 46],
    #[30, 22, 38, 13, 10, 35, 22, 39, 28, 20, 25, 22, 24, 38, 20, 17, 31, 28, 34, 26, 31, 27, 25, 25, 32, 26, 28, 41, 29, 35, 36, 37, 41, 33, 37, 41, 43, 43, 44, 43, 46, 41, 46, 46, 44, 45, 46],
    #[36, 27, 7, 6, 7, 13, 20, 39, 13, 31, 32, 35, 36, 18, 38, 18, 33, 28, 30, 38, 35, 32, 39, 45, 35, 36, 35, 33, 32, 45, 44, 43, 33, 41, 45, 45, 42, 43, 38, 42, 45, 46, 45, 46, 46, 45, 46],
    #[25, 27, 30, 5, 5, 12, 10, 14, 18, 25, 23, 37, 34, 43, 40, 44, 39, 31, 23, 43, 30, 35, 45, 42, 27, 45, 37, 27, 30, 42, 45, 42, 39, 39, 36, 35, 44, 41, 43, 45, 46, 43, 43, 43, 44, 45, 46],
    #[23, 32, 6, 26, 33, 41, 8, 27, 34, 43, 34, 27, 27, 14, 31, 36, 42, 41, 36, 21, 39, 42, 40, 43, 28, 35, 44, 27, 28, 29, 30, 44, 44, 39, 37, 46, 43, 37, 42, 44, 44, 41, 44, 46, 45, 46, 46],
    #[14, 13, 17, 37, 44, 45, 31, 20, 45, 42, 43, 12, 41, 22, 38, 30, 19, 32, 29, 43, 29, 46, 25, 37, 34, 37, 33, 40, 43, 45, 38, 31, 42, 41, 43, 35, 40, 38, 40, 43, 46, 45, 45, 45, 44, 46, 46],
    #[10, 31, 41, 45, 26, 19, 43, 22, 36, 23, 19, 31, 21, 35, 46, 41, 35, 20, 24, 21, 20, 40, 37, 41, 30, 27, 46, 32, 35, 41, 31, 36, 35, 39, 45, 44, 46, 38, 38, 40, 45, 42, 42, 44, 45, 46, 46],
    #[6, 41, 43, 24, 43, 44, 42, 42, 25, 39, 10, 14, 23, 27, 30, 15, 30, 17, 42, 24, 23, 42, 28, 41, 26, 46, 30, 29, 33, 41, 31, 43, 43, 33, 44, 36, 40, 41, 42, 44, 41, 42, 42, 46, 46, 45, 46],
    #[34, 43, 32, 32, 40, 24, 8, 18, 25, 9, 34, 23, 17, 45, 28, 22, 22, 40, 41, 37, 43, 46, 31, 39, 39, 28, 36, 39, 42, 29, 40, 31, 33, 44, 42, 46, 43, 46, 39, 44, 42, 44, 46, 43, 46, 46, 46],
    #[44, 12, 7, 3, 13, 19, 32, 28, 26, 9, 36, 32, 24, 22, 14, 19, 40, 43, 28, 24, 38, 37, 29, 41, 40, 42, 45, 44, 43, 41, 39, 40, 44, 40, 34, 44, 45, 42, 44, 41, 41, 46, 46, 43, 45, 45, 46],
    #[42, 2, 44, 40, 16, 14, 27, 26, 41, 33, 31, 44, 41, 13, 22, 20, 28, 17, 43, 30, 40, 33, 46, 45, 35, 43, 29, 46, 32, 30, 39, 46, 36, 45, 43, 38, 37, 42, 41, 40, 44, 41, 44, 45, 45, 45, 46],
    #[17, 43, 15, 3, 7, 9, 16, 46, 10, 13, 15, 46, 46, 23, 45, 20, 22, 46, 42, 34, 22, 24, 31, 28, 27, 32, 45, 37, 32, 38, 39, 41, 39, 40, 42, 40, 46, 38, 41, 41, 41, 42, 42, 45, 45, 45, 46],
    #[3, 8, 24, 21, 18, 21, 17, 20, 18, 20, 39, 11, 22, 40, 27, 18, 27, 41, 34, 24, 20, 27, 42, 44, 40, 30, 26, 27, 30, 36, 43, 43, 34, 34, 37, 44, 38, 42, 43, 40, 42, 46, 43, 43, 44, 46, 46],
    #[36, 13, 17, 40, 26, 17, 22, 7, 44, 24, 30, 31, 45, 14, 14, 42, 32, 30, 46, 20, 43, 26, 35, 26, 24, 27, 45, 38, 40, 32, 35, 37, 42, 44, 44, 41, 44, 41, 38, 43, 43, 41, 43, 45, 44, 46, 46],
    #[28, 8, 25, 28, 41, 32, 37, 35, 26, 42, 20, 20, 34, 41, 39, 31, 41, 36, 26, 26, 45, 32, 25, 24, 29, 38, 29, 36, 46, 42, 33, 46, 38, 40, 34, 36, 40, 39, 46, 46, 44, 43, 43, 44, 45, 46, 46]] : Array (Array Term47)).getD i.val #[] |>.getD s.val 0

def original47Permutation (i : Directory47Index) : Equiv.Perm Term47 :=
  decodeSwaps (original47Digits i)

noncomputable def original47Table (i : Directory47Index) : BinaryTable :=
  (termPermutation (ZMod 2) Vertex Term47 (original47Permutation i)).pullPoint
    (directory47Table i)

noncomputable def original47Coverage :
    Coverage original47Table directory47Table where
  representative := directory47Representative
  equivalence := directory47_equivalence
  index := id
  permutation := original47Permutation
  literal := by
    intro i s m
    exact cyclic_relabel (directory47Table i) (original47Permutation i) s m

end Brent.Paper2.CatalogueExtension
