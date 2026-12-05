import Brent.Paper2.Nonlinear.ForwardPivotCertificate
import Brent.Paper2.Nonlinear.OddJetOperator
import Brent.Paper2.Nonlinear.OddJetMinorBinding0
import Brent.Paper2.Nonlinear.OddJetMinorBinding1

/-! The same exact forward elimination for both 448-column graph
first-jet operators. Independent determinant replay gives 456 and
742 modulo 1021. Those numbers are documentation only: the proof
checks the actual row-reordered operator and uses pivotCheck_sound.
Existing exact minor bindings remove repeated physical-source evaluation. -/
namespace Brent.Paper2.Nonlinear.ForwardPivotCertificate
open CrossRuling (F)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

/- Transparent chunks preserve the original row order within the default recursion limit. -/
private def oddJetOrderChunk0 : Fin 64 → Fin 448 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
    120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135,
    180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195]

private def oddJetOrderChunk1 : Fin 64 → Fin 448 :=
  ![240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255,
    300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315,
    360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375,
    116, 117, 118, 119, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147]

private def oddJetOrderChunk2 : Fin 64 → Fin 448 :=
  ![176, 177, 178, 179, 56, 57, 58, 16, 17, 18, 19, 196, 197, 198, 199, 200,
    59, 201, 202, 203, 204, 205, 206, 207, 236, 237, 238, 20, 21, 22, 23, 24,
    239, 25, 26, 27, 76, 77, 78, 79, 256, 257, 258, 259, 260, 261, 262, 263,
    264, 265, 266, 267, 296, 297, 298, 299, 80, 81, 82, 83, 84, 85, 86, 87]

private def oddJetOrderChunk3 : Fin 64 → Fin 448 :=
  ![316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 356, 357, 358, 359,
    376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 416, 417, 418, 419,
    224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 152, 153, 154, 160,
    28, 29, 30, 31, 159, 161, 162, 155, 156, 157, 158, 163, 164, 165, 166, 167]

private def oddJetOrderChunk4 : Fin 64 → Fin 448 :=
  ![40, 41, 42, 43, 272, 273, 274, 275, 276, 277, 278, 279, 268, 269, 270, 271,
    280, 281, 282, 283, 48, 49, 50, 51, 52, 53, 54, 55, 88, 89, 90, 91,
    92, 93, 94, 95, 112, 113, 114, 115, 328, 329, 330, 331, 336, 337, 338, 339,
    332, 333, 334, 335, 340, 341, 342, 343, 96, 97, 98, 99, 208, 209, 210, 211]

private def oddJetOrderChunk5 : Fin 64 → Fin 448 :=
  ![388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403,
    172, 173, 174, 175, 284, 285, 286, 287, 344, 345, 346, 347, 348, 349, 350, 351,
    353, 352, 354, 355, 148, 149, 150, 151, 288, 289, 290, 291, 100, 101, 102, 103,
    104, 105, 106, 107, 108, 109, 110, 111, 47, 292, 293, 294, 212, 213, 214, 441]

private def oddJetOrderChunk6 : Fin 64 → Fin 448 :=
  ![216, 217, 218, 219, 295, 32, 33, 34, 35, 37, 38, 39, 168, 420, 421, 444,
    44, 45, 46, 36, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 422, 447,
    220, 221, 222, 223, 169, 170, 414, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 215, 442, 443, 171, 445, 446, 415]

def oddJetOrder : Fin 448 → Fin 448 :=
  fun i => (![ oddJetOrderChunk0, oddJetOrderChunk1, oddJetOrderChunk2, oddJetOrderChunk3, oddJetOrderChunk4, oddJetOrderChunk5, oddJetOrderChunk6 ] : Fin 7 → Fin 64 → Fin 448)
    (Fin.ofNat 7 (i.val / 64)) (Fin.ofNat 64 i.val)

def oddJetRows : Fin 448 → Fin 1536 := OddJet.selected ∘ oddJetOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem oddJet_pivot_check0 :
    pivotCheck 448 ((OddJet.operator 0).submatrix oddJetRows id) = true := by
  change pivotCheck 448 ((OddJet.minor 0).submatrix oddJetOrder id) = true
  rw [OddJet.Witness0.minor_eq_table]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem oddJet_pivot_check1 :
    pivotCheck 448 ((OddJet.operator 1).submatrix oddJetRows id) = true := by
  change pivotCheck 448 ((OddJet.minor 1).submatrix oddJetOrder id) = true
  rw [OddJet.Witness1.minor_eq_table]
  decide +kernel

theorem oddJet_kernel_zero (o : Fin 2) (v : Fin 448 → F)
    (hv : (OddJet.operator o).mulVec v = 0) : v = 0 := by
  apply selected_kernel (OddJet.operator o) oddJetRows _ v hv
  fin_cases o
  · exact oddJet_pivot_check0
  · exact oddJet_pivot_check1

end Brent.Paper2.Nonlinear.ForwardPivotCertificate
