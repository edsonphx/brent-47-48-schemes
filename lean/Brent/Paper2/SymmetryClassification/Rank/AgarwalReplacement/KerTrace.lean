import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Data
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0

/-! Original selected rows; direct packed right inverse. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def selectedChunk0 : Array Nat := #[12, 14, 41, 40, 8, 10, 4, 6, 33, 32, 0, 2, 146, 19, 143, 23, 18, 22, 17, 43, 21, 35, 16, 42, 20, 34, 28, 24, 3, 11, 29, 25, 1, 9, 39, 38, 37, 36, 44, 144, 139, 149, 27, 31, 26, 30, 13, 15, 5, 7, 45, 138, 142, 135, 136, 133, 137, 46, 134, 145, 140, 150, 131, 132]
private def selectedChunk1 : Array Nat := #[129, 141, 147, 130, 127, 128, 125, 126, 123, 124, 121, 122, 119, 120, 117, 118, 115, 148, 116, 113, 114, 111, 112, 109, 110, 107, 108, 105, 106, 103, 104, 101, 102, 99, 100, 97, 98, 95, 96, 93, 94, 91, 92, 89, 90, 87, 88, 85, 86, 83, 84, 81, 82, 79, 80, 77, 78, 75, 76, 73, 74, 71, 72, 69]
private def selectedChunk2 : Array Nat := #[70, 67, 68, 65, 66, 63, 64, 61, 62, 59, 60, 57, 58, 55, 56, 53, 54, 51, 52, 49, 50, 47, 48]

private def selectedAt (i : Fin 151) : Fin 151 :=
  let a := match i.val / 64 with
    | 0 => selectedChunk0
    | 1 => selectedChunk1
    | 2 => selectedChunk2
    | _ => #[]
  Fin.ofNat 151 (a.getD (i.val % 64) 0)

private def raw (j : Fin 2304) : Row :=
  match j.val / 64 with
  | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows0.getD (j.val % 64) zero
  | 1 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows1.getD (j.val % 64) zero
  | 2 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows2.getD (j.val % 64) zero
  | 3 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows3.getD (j.val % 64) zero
  | 4 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows4.getD (j.val % 64) zero
  | 5 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows5.getD (j.val % 64) zero
  | 6 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows6.getD (j.val % 64) zero
  | 7 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows7.getD (j.val % 64) zero
  | 8 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows8.getD (j.val % 64) zero
  | 9 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows9.getD (j.val % 64) zero
  | 10 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows10.getD (j.val % 64) zero
  | 11 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows11.getD (j.val % 64) zero
  | 12 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows12.getD (j.val % 64) zero
  | 13 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows13.getD (j.val % 64) zero
  | 14 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows14.getD (j.val % 64) zero
  | 15 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows15.getD (j.val % 64) zero
  | 16 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows16.getD (j.val % 64) zero
  | 17 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows17.getD (j.val % 64) zero
  | 18 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows18.getD (j.val % 64) zero
  | 19 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows19.getD (j.val % 64) zero
  | 20 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows20.getD (j.val % 64) zero
  | 21 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows21.getD (j.val % 64) zero
  | 22 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows22.getD (j.val % 64) zero
  | 23 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows23.getD (j.val % 64) zero
  | 24 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows24.getD (j.val % 64) zero
  | 25 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows25.getD (j.val % 64) zero
  | 26 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows26.getD (j.val % 64) zero
  | 27 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows27.getD (j.val % 64) zero
  | 28 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows28.getD (j.val % 64) zero
  | 29 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows29.getD (j.val % 64) zero
  | 30 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows30.getD (j.val % 64) zero
  | 31 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows31.getD (j.val % 64) zero
  | 32 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows32.getD (j.val % 64) zero
  | 33 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows33.getD (j.val % 64) zero
  | 34 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows34.getD (j.val % 64) zero
  | 35 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.inverseRows35.getD (j.val % 64) zero
  | _ => zero

def witness : RightInverse.Witness 151 2304 151 := ⟨selectedAt,raw⟩

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
