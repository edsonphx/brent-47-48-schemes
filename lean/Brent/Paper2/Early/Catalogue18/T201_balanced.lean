import Brent.Paper2.Early.Catalogue18.BoreasInteger
import Brent.Paper2.Data

/-! Catalogue table `201-balanced` from scan-inputs.npz (int64, shape (48,3,16),
stored scale 4) and its map from dps48-catalogue-maps.json. WRITING
BRANCH: not compiled. The generator replayed the map in exact rational
arithmetic; no property is asserted on its authority. -/
namespace Brent.Paper2.Early.Catalogue18.T201_balanced
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

private def tableChunk0 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1]

private def tableChunk1 : Array Int :=
  #[2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk2 : Array Int :=
  #[0, 0, 0, 0, 2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0]

private def tableChunk3 : Array Int :=
  #[0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0, -1, -1, 0, -1, 1, 1, 0, 1, -1, 0, 1, -2]

private def tableChunk4 : Array Int :=
  #[-2, -2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk5 : Array Int :=
  #[2, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk6 : Array Int :=
  #[2, 2, -2, -2, -2, -2, 2, 2, 0, 0, 0, 0, 2, 2, -2, -2, -2, 2, 0, 2, 0, 0, 0, 0, 2, -2, 0, -2, -2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

private def tableChunk7 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk8 : Array Int :=
  #[2, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, -2, 1, 0, 2, -2, 2, 0, 0, 0, 0, 0, -1, -2, -1, 0, -1, -1, -1, 0, 0, -1, 0, 0, -1, 0, -1, 0]

private def tableChunk9 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 1, 0, -1, 1, 1, 0, -1, 1, 0, 0, 0, 0]

private def tableChunk10 : Array Int :=
  #[2, 0, 0, -2, -2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk11 : Array Int :=
  #[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 1, 0, 1, 0, -1, 0, 1, 1, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, -1, 1]

private def tableChunk12 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, 0]

private def tableChunk13 : Array Int :=
  #[0, 0, 0, 0, 2, 0, 2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 1]

private def tableChunk14 : Array Int :=
  #[0, 0, 0, 0, 1, 2, -2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 0]

private def tableChunk15 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

private def tableChunk16 : Array Int :=
  #[2, 0, 2, 0, -1, 0, -2, 0, -1, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0]

private def tableChunk17 : Array Int :=
  #[2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, 0, -1]

private def tableChunk18 : Array Int :=
  #[-2, 0, -1, 1, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, -1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 1, -1, -1, 0, -1]

private def tableChunk19 : Array Int :=
  #[2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 2, 0, 2, -2, 2, 0, 2, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]

private def tableChunk20 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0]

private def tableChunk21 : Array Int :=
  #[0, 0, -1, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, -2, 2, 2, 0, -1, 2, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, 1, 2, -1, 0, 0, 0, 0, 0, 1, 1, -1]

private def tableChunk22 : Array Int :=
  #[-2, -2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

private def tableChunk23 : Array Int :=
  #[2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, 2, -2, 2, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0]

private def tableChunk24 : Array Int :=
  #[2, 2, -1, -1, -2, -2, 2, 2, -2, -2, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0]

private def tableChunk25 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 2, 0, -2, -2, 0, 0, 0, 0, 1, 0, -1, 1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1]

private def tableChunk26 : Array Int :=
  #[0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk27 : Array Int :=
  #[0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, 0, 0, 0, 0, 1, 0, -1, -2, 2, 0, -2, -2, 0, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 0, 0, 1, -1, 0, 1, -2]

private def tableChunk28 : Array Int :=
  #[2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0]

private def tableChunk29 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1]

private def tableChunk30 : Array Int :=
  #[0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -2, 2, -2, 0, -2, 2, -2, 0, 2, -2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk31 : Array Int :=
  #[2, 0, 1, -1, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 1, -1, 0, 0, 0, 0, 2, -2, 0, -2, 2, -1, 0, -1, 0, -1, 0, -1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]

private def tableChunk32 : Array Int :=
  #[2, 2, -2, -2, -2, -2, 2, 2, -2, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

private def tableChunk33 : Array Int :=
  #[0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, -2, -2, 0, 2, 2, 0, 0, 0, 0, 2, -1, 0, -1, -2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0]

private def tableChunk34 : Array Int :=
  #[0, 0, -1, -1, 0, -2, 2, 2, 0, 2, 0, 0, 0, 2, -1, -1, 0, 0, 0, 0, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk35 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, -2, 2, 2, 0, 0, 0, 0, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 0, 0, 0, -1, -1, 1]

private def tableChunk36 : Array Int :=
  #[0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk37 : Array Int :=
  #[-2, -2, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, -1, 0, -1, 0, -2, 0, 0, 0, 2, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0]

private def tableChunk38 : Array Int :=
  #[0, 2, -2, -2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 2, -2, -2, 2, -2, 0, -2, -2, 2, 0, 2, -2, 2, 0, 2, 2, -2, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk39 : Array Int :=
  #[2, 0, 0, -2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -2, 2, -2, 0, -2, 1, 0, 1, 2, -1, 0, -1, -1, 0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk40 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0, 0, 1, 1, -1, 0, -1, -1, 1]

private def tableChunk41 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 2, 2, 0, 0, 0, 0, 2, 0, -2, -2, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

private def tableChunk42 : Array Int :=
  #[0, 0, 0, 0, 0, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk43 : Array Int :=
  #[0, 0, 0, 0, -1, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, -1, -2, 1, 2, 1, 0, 1, -1, -1, -1, 0]

private def tableChunk44 : Array Int :=
  #[0, 0, 0, 0, 0, 2, -2, -2, 0, -2, 2, 2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk45 : Array Int :=
  #[0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk46 : Array Int :=
  #[2, 0, 2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, -1, -1, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0]

private def tableChunk47 : Array Int :=
  #[2, 2, -2, -2, -1, -2, 2, 2, -1, 0, 0, 0, 0, 2, -2, -2, -2, 2, 0, 2, 1, -2, 1, 0, 2, -2, 0, -2, -2, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]

def table : Array Int :=
  (((((tableChunk0 ++ (tableChunk1 ++ tableChunk2)) ++ (tableChunk3 ++ (tableChunk4 ++ tableChunk5))) ++ ((tableChunk6 ++ (tableChunk7 ++ tableChunk8)) ++ (tableChunk9 ++ (tableChunk10 ++ tableChunk11)))) ++ (((tableChunk12 ++ (tableChunk13 ++ tableChunk14)) ++ (tableChunk15 ++ (tableChunk16 ++ tableChunk17))) ++ ((tableChunk18 ++ (tableChunk19 ++ tableChunk20)) ++ (tableChunk21 ++ (tableChunk22 ++ tableChunk23))))) ++ ((((tableChunk24 ++ (tableChunk25 ++ tableChunk26)) ++ (tableChunk27 ++ (tableChunk28 ++ tableChunk29))) ++ ((tableChunk30 ++ (tableChunk31 ++ tableChunk32)) ++ (tableChunk33 ++ (tableChunk34 ++ tableChunk35)))) ++ (((tableChunk36 ++ (tableChunk37 ++ tableChunk38)) ++ (tableChunk39 ++ (tableChunk40 ++ tableChunk41))) ++ ((tableChunk42 ++ (tableChunk43 ++ tableChunk44)) ++ (tableChunk45 ++ (tableChunk46 ++ tableChunk47))))))

def G : Fin 3 → M :=
  ![!![0, -2, 0, 0; 1, 1, 1, -1; 1, 1, -1, 1; 0, 0, 0, 2],
    !![-1, -1, 0, 0; 0, 1, 1, 1; 0, 1, 1, 0; -1, 0, 0, 1],
    !![0, 1, 0, -1; 0, 0, -1, -1; -1, 0, -1, 0; 1, 1, 0, 0]]

def Gi (m : Fin 3) : M := Residual.InverseReplay.inverse (G m)

def perm : Fin 48 → Fin 48 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

def scale : Fin 48 → Fin 3 → ℚ :=
  ![![1, 1, (1/4)],
    ![-1, (-1/2), (1/2)],
    ![-1, (-1/4), 1],
    ![1, (1/2), (1/2)],
    ![1, -1, (-1/4)],
    ![1, -1, (-1/4)],
    ![1, (-1/4), -1],
    ![-1, 1, (-1/4)],
    ![(-1/2), 1, (-1/2)],
    ![1, (1/4), 1],
    ![1, 1, (1/4)],
    ![(1/2), 1, (1/2)],
    ![-1, (-1/4), 1],
    ![-1, (-1/2), (1/2)],
    ![-1, (-1/4), 1],
    ![-1, 1, (-1/4)],
    ![1, (1/2), (1/2)],
    ![1, -1, (-1/4)],
    ![(-1/2), 1, (-1/2)],
    ![-1, 1, (-1/4)],
    ![1, (-1/2), (-1/2)],
    ![(1/2), -1, (-1/2)],
    ![1, (-1/4), -1],
    ![-1, 1, (-1/4)],
    ![(1/2), 1, (1/2)],
    ![1, 1, (1/4)],
    ![-1, (-1/2), (1/2)],
    ![(1/2), -1, (-1/2)],
    ![1, 1, (1/4)],
    ![-1, (-1/2), (1/2)],
    ![-1, (-1/2), (1/2)],
    ![(1/2), 1, (1/2)],
    ![1, 1, (1/4)],
    ![-1, (-1/2), (1/2)],
    ![(1/2), 1, (1/2)],
    ![1, 1, (1/4)],
    ![1, (-1/4), -1],
    ![1, (1/4), 1],
    ![1, (-1/4), -1],
    ![1, (-1/2), (-1/2)],
    ![1, 1, (1/4)],
    ![-1, (1/2), (-1/2)],
    ![1, (1/4), 1],
    ![1, (1/4), 1],
    ![-1, -1, (1/4)],
    ![1, 1, (1/4)],
    ![1, (1/2), (1/2)],
    ![1, (1/4), 1]]

theorem left_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (Gi m * G m) i j = (1 : M) i j := by
  decide +kernel
theorem right_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (G m * Gi m) i j = (1 : M) i j := by
  decide +kernel
private theorem perm_id : ∀ s : Fin 48, perm s = s := by decide +kernel

theorem perm_injective : Function.Injective perm := by
  intro a b h
  simpa only [perm_id] using h

private def GZ : Fin 3 → Boreas.ZM :=
  ![!![0, -2, 0, 0; 1, 1, 1, -1; 1, 1, -1, 1; 0, 0, 0, 2],
    !![-1, -1, 0, 0; 0, 1, 1, 1; 0, 1, 1, 0; -1, 0, 0, 1],
    !![0, 1, 0, -1; 0, 0, -1, -1; -1, 0, -1, 0; 1, 1, 0, 0]]

private def kZ : Fin 48 → Fin 3 → Int :=
  ![![4, 4, 1],
    ![-4, -2, 2],
    ![-4, -1, 4],
    ![4, 2, 2],
    ![4, -4, -1],
    ![4, -4, -1],
    ![4, -1, -4],
    ![-4, 4, -1],
    ![-2, 4, -2],
    ![4, 1, 4],
    ![4, 4, 1],
    ![2, 4, 2],
    ![-4, -1, 4],
    ![-4, -2, 2],
    ![-4, -1, 4],
    ![-4, 4, -1],
    ![4, 2, 2],
    ![4, -4, -1],
    ![-2, 4, -2],
    ![-4, 4, -1],
    ![4, -2, -2],
    ![2, -4, -2],
    ![4, -1, -4],
    ![-4, 4, -1],
    ![2, 4, 2],
    ![4, 4, 1],
    ![-4, -2, 2],
    ![2, -4, -2],
    ![4, 4, 1],
    ![-4, -2, 2],
    ![-4, -2, 2],
    ![2, 4, 2],
    ![4, 4, 1],
    ![-4, -2, 2],
    ![2, 4, 2],
    ![4, 4, 1],
    ![4, -1, -4],
    ![4, 1, 4],
    ![4, -1, -4],
    ![4, -2, -2],
    ![4, 4, 1],
    ![-4, 2, -2],
    ![4, 1, 4],
    ![4, 1, 4],
    ![-4, -4, 1],
    ![4, 4, 1],
    ![4, 2, 2],
    ![4, 1, 4]]

private theorem GZ_bind : ∀ m : Fin 3, ∀ i j : Fin 4,
    Boreas.castM (GZ m) i j = G m i j := by decide +kernel

private theorem GZ_matrix (m : Fin 3) : Boreas.castM (GZ m) = G m :=
  Matrix.ext (GZ_bind m)

private theorem kZ_bind : ∀ s : Fin 48, ∀ m : Fin 3,
    scale s m = (kZ s m : ℚ) / 4 := by decide +kernel

private theorem kZ_product : ∀ s : Fin 48,
    kZ s 0 * kZ s 1 * kZ s 2 = 16 := by decide +kernel

theorem scale_product : ∀ s : Fin 48, scale s 0 * scale s 1 * scale s 2 = 4 / 16 := by
  intro s
  simp only [kZ_bind]
  exact Boreas.restoreScale _ _ _ (kZ_product s)

private def packedRows : Array Nat := #[
  19932176020545274485888187320543393136437739057218206545223314148898285876993905159060054548602740023802436211736704,
  19778261933876444469476054223941302209313567600776278689535376767407856910619015592413240179316085208440882293932162,
  19778259585333862240319520366480704673276116175158965035748632561054011243312174995060649882563151077686682608238720,
  19471034978230144700655360119201863836297045438011878895933235568086068543446790606187839311434437483807027677397120,
  19778261933876444467340099907910761999485514506081773148726940915687966783556603458531783685344834282662173865967230,
  19778261933876444469476054223443978972787988869437500139299286412704623610911840226688175122103477417334909964419202,
  19778264282419027241173295077003665679730899178343105744921065262229574804203360168289752219984309527091448647680642,
  19778261933876444467340099780098690242171255603932846077377184904969767079700003766908773738237340292904182842687616,
  19777660697801259355260727517906325388735805081328263270837332628467262746132693105732741885237995451742099028804226,
  19778261933912140401312824085332441229233967912184288860303393974207030006890342089340586144294102161672883434193024,
  19778261933876444467340067188020392126801849165922671046485479466655861349445758487348586191406067688983258021789826,
  19931572445101502157561300919783006988139943081769088414053406998327482635175508277415443830007815545221978995654784,
  19777658349258817661235235168615768356139150533890722468437491023972761435935231024256170809200235483098454327066752,
  19932178378261851174741376851966462812679284027056215453231754916249834696994781067500808845608561734786390597599360,
  19778264282454862610243802575295360907900494542329681829786173291434639242982069533364677065534227370827722359079040,
  19778261933876584451386453300286228730535506224675540290974516942949569545946598591022590505268077884954686697537664,
  19778261933912280932171924113737024602679317699959446329614039317563079760934290576984072814762261537887273082847362,
  19624345489491037759947101350252755479081965549905985081950549895235344859026352748451519729784524677825534655365250,
  19624345489491037762083088386173665561477439575825761495833584927741255484820824568178178796745671475874119167213694,
  19932178378297687639564889951011215763339750284142447547631846260630696275241639421520789336811298146577230988476546,
  19778261943050438929164366198542765625616079862386118221579521423452807011771108451497316844332631524620775232405632,
  19624951422615551408048391396750247877335057088987154629972291375208217575737999920307887814820826819512886225764480,
  19778865518494211806439920830479727331217350476869277419563923955607236614704950905062180886405331471471110128696958,
  19778865518494211806439953550867428058618824996624056172582483251776117407274062804071660105858401522874052736221826,
  19778261933876445014152715662888356874425976599751624452289978124914848750222944757976761102777597783165187236266626,
  19931574802853914764425289634607463412847818945310956651098298063099858321571280093132064253512535414824654533066880,
  19778261933876444467340067187521133839693876521846745286670451297843585550959606683402458245927954183051338307502208,
  19471034978230144151706724607418350121893343487112286855795946538707690753441116552131620848005537778401400435212416,
  19778259585333862240319520493795453223824271411689767409319896564550692683389837934185980724402911161457443637985922,
  19931572445137337526623464591400880022203928970021170252395591392036283839947491191828731455432620874760382077501568,
  19778261933876444467340067187523076478943330939912767347481230045071799057451752668478428279081545857728625137188992,
  19932178378297687639564889950513892526929511322236419744635278830334429130409163039926213609497010944619929606914178,
  19778261933876445014152748383276049983518523956422862163235765908931257641787459206453315740564199410553599362499202,
  19778863169951629030470705905575543695895540356814943157425005923972216444482596317401546001255987623657682713477248,
  19778261933912280383223223162172755906524728797925233503138741618420847692310413088434386617351433086205451611111552,
  19931572445137337526631775570871511255228709838519070679959503527859877064845200932251090147233304818531570198544512,
  19778261933876444467340067187525003970850624724822000402866348661418875718953750217268593144049145330969536058392192,
  19777658349258677128240213544564475369110926288112566251621810347820124295624667360532423255950955095168384394886782,
  19778261933876444467340067187525011559284288252838418888030239226087986299908453101754503401642552660429148449047168,
  19778261933876444465204080151104843160022274662709656446378674167816295138124348176922227858788591332822122351329410,
  19931572445101642141607687032546166828282930915483202625810063187721140566871624654163020132063000681557926973833344,
  19778863160777634568646406894555846960672883497283713410137224641067764796814349201969063354781517551155609419677824,
  19778261933912280383223255754252996690783643554274618734172574567435084734085180134704723621606561624536670235820160,
  19777658349294513595207992066425140694980151282860983197378604483200664389914048761951148807455063559287893471035520,
  19778261933912280383214912054891987966882966897361140992094781651637417010686283709556951356106232124581160941551744,
  19778261933876444467348378294803836830035633689475287175182987130082938064214271008356181535180935593198115750969472,
  19778261933840608002508210261307178127407978318655044078066274585295065115716037884486054752878803304387594447650946,
  19778259585333861693506839298044414769949070156048927390188147461588418114066324334788564896047308039547004896838274
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem table_eq_unpackTable : table = unpackTable packedRows := by
  decide +kernel

private def GaugeZ (s : Fin 48) : Prop :=
  ∀ m : Fin 3, ∀ i j : Fin 4,
    kZ s m * (GZ m * Boreas.packedZ dps48PackedRows s (m + 1)) i j =
      4 * (Boreas.packedZ packedRows s m * GZ (m + 1)) i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_0 : GaugeZ 0 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_1 : GaugeZ 1 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_2 : GaugeZ 2 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_3 : GaugeZ 3 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_4 : GaugeZ 4 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_5 : GaugeZ 5 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_6 : GaugeZ 6 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_7 : GaugeZ 7 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_8 : GaugeZ 8 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_9 : GaugeZ 9 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_10 : GaugeZ 10 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_11 : GaugeZ 11 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_12 : GaugeZ 12 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_13 : GaugeZ 13 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_14 : GaugeZ 14 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_15 : GaugeZ 15 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_16 : GaugeZ 16 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_17 : GaugeZ 17 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_18 : GaugeZ 18 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_19 : GaugeZ 19 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_20 : GaugeZ 20 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_21 : GaugeZ 21 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_22 : GaugeZ 22 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_23 : GaugeZ 23 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_24 : GaugeZ 24 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_25 : GaugeZ 25 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_26 : GaugeZ 26 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_27 : GaugeZ 27 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_28 : GaugeZ 28 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_29 : GaugeZ 29 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_30 : GaugeZ 30 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_31 : GaugeZ 31 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_32 : GaugeZ 32 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_33 : GaugeZ 33 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_34 : GaugeZ 34 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_35 : GaugeZ 35 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_36 : GaugeZ 36 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_37 : GaugeZ 37 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_38 : GaugeZ 38 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_39 : GaugeZ 39 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_40 : GaugeZ 40 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_41 : GaugeZ 41 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_42 : GaugeZ 42 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_43 : GaugeZ 43 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_44 : GaugeZ 44 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_45 : GaugeZ 45 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_46 : GaugeZ 46 := by
  unfold GaugeZ
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gaugeZ_47 : GaugeZ 47 := by
  unfold GaugeZ
  decide +kernel

private theorem gaugeZ_all (s : Fin 48) : GaugeZ s := by
  fin_cases s
  · exact gaugeZ_0
  · exact gaugeZ_1
  · exact gaugeZ_2
  · exact gaugeZ_3
  · exact gaugeZ_4
  · exact gaugeZ_5
  · exact gaugeZ_6
  · exact gaugeZ_7
  · exact gaugeZ_8
  · exact gaugeZ_9
  · exact gaugeZ_10
  · exact gaugeZ_11
  · exact gaugeZ_12
  · exact gaugeZ_13
  · exact gaugeZ_14
  · exact gaugeZ_15
  · exact gaugeZ_16
  · exact gaugeZ_17
  · exact gaugeZ_18
  · exact gaugeZ_19
  · exact gaugeZ_20
  · exact gaugeZ_21
  · exact gaugeZ_22
  · exact gaugeZ_23
  · exact gaugeZ_24
  · exact gaugeZ_25
  · exact gaugeZ_26
  · exact gaugeZ_27
  · exact gaugeZ_28
  · exact gaugeZ_29
  · exact gaugeZ_30
  · exact gaugeZ_31
  · exact gaugeZ_32
  · exact gaugeZ_33
  · exact gaugeZ_34
  · exact gaugeZ_35
  · exact gaugeZ_36
  · exact gaugeZ_37
  · exact gaugeZ_38
  · exact gaugeZ_39
  · exact gaugeZ_40
  · exact gaugeZ_41
  · exact gaugeZ_42
  · exact gaugeZ_43
  · exact gaugeZ_44
  · exact gaugeZ_45
  · exact gaugeZ_46
  · exact gaugeZ_47

theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m * cycRaw dps48Table s (m + 1))) i j =
      (cycRaw table (perm s) m * G (m + 1)) i j := by
  intro s m i j
  have h := Boreas.restore (GZ m) (Boreas.packedZ dps48PackedRows s (m + 1))
    (Boreas.packedZ packedRows s m) (GZ (m + 1)) (kZ s m) (scale s m)
    (kZ_bind s m) i j (gaugeZ_all s m i j)
  simp only [GZ_matrix, Boreas.cast_packedZ] at h
  simpa only [perm_id, dps48Table_eq_unpackTable, table_eq_unpackTable,
    cycRaw_unpackTable] using h

theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (4 / 16) :=
  rawEquivalent_of_gauge _ _ _ _ G Gi (fun m => Matrix.ext (right_entries m))
    (fun m => Matrix.ext (left_entries m)) scale perm perm_injective scale_product
    (fun s m => Matrix.ext (gauge_entries s m))

/-- The rational table `201-balanced` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.T201_balanced
