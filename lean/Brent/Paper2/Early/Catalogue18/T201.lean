import Brent.Paper2.Early.Catalogue18.BoreasInteger
import Brent.Paper2.Data

/-! Catalogue table `201` from scan-inputs.npz (int64, shape (48,3,16),
stored scale 4) and its map from dps48-catalogue-maps.json. WRITING
BRANCH: not compiled. The generator replayed the map in exact rational
arithmetic; no property is asserted on its authority. -/
namespace Brent.Paper2.Early.Catalogue18.T201
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

private def tableChunk0 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1]

private def tableChunk1 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 0, 2, -2, 2, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]

private def tableChunk2 : Array Int :=
  #[0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

private def tableChunk3 : Array Int :=
  #[2, -2, 0, -1, -2, 2, 0, 1, -2, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1, -1, -1, 0, -1, 1, 0, -1, 2, 0, 0, 0, 0]

private def tableChunk4 : Array Int :=
  #[0, 0, -2, -2, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk5 : Array Int :=
  #[2, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 2, -2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk6 : Array Int :=
  #[0, 0, 0, 0, 0, 2, -2, -2, 0, 2, -2, -2, 0, -2, 2, 2, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

private def tableChunk7 : Array Int :=
  #[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, -2, 2, 2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk8 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 2, 2, 0, 0, 0, 0, 2, -2, 2, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 1, 0, 1, 0, -1, -2, -1, 0]

private def tableChunk9 : Array Int :=
  #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 1, 0, -1, 1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1]

private def tableChunk10 : Array Int :=
  #[0, 0, 0, 0, 2, 0, 0, -2, 2, 0, 0, -2, -2, 0, 0, 2, 2, -2, 0, -2, 2, -2, 0, -2, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk11 : Array Int :=
  #[2, -2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 1, -1, 0, 1, 1, -1]

private def tableChunk12 : Array Int :=
  #[0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0]

private def tableChunk13 : Array Int :=
  #[-2, 2, 0, 2, 2, -2, 0, -2, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 1, 0, 0, 0, 0]

private def tableChunk14 : Array Int :=
  #[0, 0, 0, 1, 0, -2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, -2, 2, 2, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1]

private def tableChunk15 : Array Int :=
  #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk16 : Array Int :=
  #[2, -2, 0, -1, 2, -2, 0, -1, 0, 0, 0, 0, -2, 2, 0, 2, 0, -1, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, -1, -1, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, -1, -2, -1, 0]

private def tableChunk17 : Array Int :=
  #[2, -2, 0, -2, 0, 0, 0, 0, -2, 2, 0, 2, -2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1]

private def tableChunk18 : Array Int :=
  #[2, -2, 0, -2, 0, 0, 0, 0, -2, 1, 0, 2, -2, 1, 0, 2, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, -1, 0, 0, 0, 0, -1, -1, 0, -1, -1, -1, 0, -1]

private def tableChunk19 : Array Int :=
  #[0, 0, 0, 0, -2, 2, 0, 2, -2, 2, 0, 2, 2, -2, 0, -2, 0, 0, 0, 0, 2, -2, 0, -2, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 1]

private def tableChunk20 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 2, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk21 : Array Int :=
  #[0, 0, 0, 0, -2, 2, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, -2, 2, 2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, -1, 0, -1, -1, 1, 0, 1, 1, -1]

private def tableChunk22 : Array Int :=
  #[0, 0, 2, 2, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0]

private def tableChunk23 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, -2, 2, 0, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, 0, 1, 1, 1, 0]

private def tableChunk24 : Array Int :=
  #[0, 0, -2, -2, 0, 2, -2, -2, 0, 1, 0, 0, 0, -1, 2, 2, 0, -2, 0, 0, 0, -2, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk25 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 1, 0, -1, 1, -1, 0, 1, -1]

private def tableChunk26 : Array Int :=
  #[2, -2, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1]

private def tableChunk27 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 1, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, -1, 1, 0, -1, 2, -1, 0, 1, 0]

private def tableChunk28 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]

private def tableChunk29 : Array Int :=
  #[2, -2, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0]

private def tableChunk30 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, -2, 2, 0, 0, 0, 0, 0, -2, 2, -2, 0, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

private def tableChunk31 : Array Int :=
  #[0, 0, 0, 0, 2, -2, 0, -2, 2, -1, 0, -2, -2, 1, 0, 2, 0, -1, 0, -1, 2, -2, 0, -2, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 1]

private def tableChunk32 : Array Int :=
  #[0, 2, -2, -2, 0, 2, -2, -2, 0, 0, 0, 0, 0, -2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk33 : Array Int :=
  #[0, 0, 0, 1, 0, 0, 0, -1, 2, 0, 0, -2, 0, 0, 0, 0, -2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 2, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0]

private def tableChunk34 : Array Int :=
  #[0, 0, 2, 0, 0, 2, -2, 0, 0, 1, -2, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk35 : Array Int :=
  #[0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, -1, -1, 1, 0, 1, 1, -1]

private def tableChunk36 : Array Int :=
  #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1]

private def tableChunk37 : Array Int :=
  #[0, 0, 2, 1, 0, 0, 0, 1, 0, 0, -2, 0, 0, 0, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1, 0, 1, -1]

private def tableChunk38 : Array Int :=
  #[0, 0, 0, 0, 0, 2, -2, 0, 0, 2, -2, 0, 0, -2, 2, 0, 2, -2, 0, -2, 0, 0, 0, 0, -2, 2, 0, 2, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def tableChunk39 : Array Int :=
  #[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, -2, 2, -1, 0, -1, 0, 0, 0, 0, -2, 2, -2, 0, 2, -2, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0]

private def tableChunk40 : Array Int :=
  #[2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0, -1, -1, 1, 0, -1, -1, 1]

private def tableChunk41 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]

private def tableChunk42 : Array Int :=
  #[0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 0, -2, 2, 2, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1]

private def tableChunk43 : Array Int :=
  #[0, 0, -2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, -1, -2, 1, 1, 1, 1, 0, 1, 0, -1, 1]

private def tableChunk44 : Array Int :=
  #[0, -2, 2, 0, 0, 2, -2, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk45 : Array Int :=
  #[0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk46 : Array Int :=
  #[2, -2, 0, -2, 2, -2, 0, -2, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1]

private def tableChunk47 : Array Int :=
  #[0, 0, 0, -1, 0, 2, -2, -1, 0, 2, -2, 0, 0, -2, 2, 2, 2, -2, 0, -2, 0, 0, 0, 0, -1, 2, -1, 0, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1]

def table : Array Int :=
  (((((tableChunk0 ++ (tableChunk1 ++ tableChunk2)) ++ (tableChunk3 ++ (tableChunk4 ++ tableChunk5))) ++ ((tableChunk6 ++ (tableChunk7 ++ tableChunk8)) ++ (tableChunk9 ++ (tableChunk10 ++ tableChunk11)))) ++ (((tableChunk12 ++ (tableChunk13 ++ tableChunk14)) ++ (tableChunk15 ++ (tableChunk16 ++ tableChunk17))) ++ ((tableChunk18 ++ (tableChunk19 ++ tableChunk20)) ++ (tableChunk21 ++ (tableChunk22 ++ tableChunk23))))) ++ ((((tableChunk24 ++ (tableChunk25 ++ tableChunk26)) ++ (tableChunk27 ++ (tableChunk28 ++ tableChunk29))) ++ ((tableChunk30 ++ (tableChunk31 ++ tableChunk32)) ++ (tableChunk33 ++ (tableChunk34 ++ tableChunk35)))) ++ (((tableChunk36 ++ (tableChunk37 ++ tableChunk38)) ++ (tableChunk39 ++ (tableChunk40 ++ tableChunk41))) ++ ((tableChunk42 ++ (tableChunk43 ++ tableChunk44)) ++ (tableChunk45 ++ (tableChunk46 ++ tableChunk47))))))

def G : Fin 3 → M :=
  ![!![-1, -1, 1, -1; -1, -1, -1, 1; 0, 0, 0, 2; 0, 2, 0, 0],
    !![1, 0, 0, -1; 1, -1, -1, -1; 0, -1, -1, -1; 1, 1, 0, 0],
    !![0, 1, 0, -1; 0, 0, -1, -1; -1, 0, -1, 0; 1, 1, 0, 0]]

def Gi (m : Fin 3) : M := Residual.InverseReplay.inverse (G m)

def perm : Fin 48 → Fin 48 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

def scale : Fin 48 → Fin 3 → ℚ :=
  ![![1, -1, (-1/4)],
    ![1, (1/2), (1/2)],
    ![-1, (1/4), -1],
    ![1, (-1/2), (-1/2)],
    ![-1, 1, (-1/4)],
    ![1, 1, (1/4)],
    ![1, (-1/4), -1],
    ![-1, -1, (1/4)],
    ![(-1/2), -1, (1/2)],
    ![1, (-1/4), -1],
    ![1, -1, (-1/4)],
    ![(1/2), -1, (-1/2)],
    ![-1, (1/4), -1],
    ![1, (1/2), (1/2)],
    ![-1, (1/4), -1],
    ![-1, -1, (1/4)],
    ![1, (1/2), (1/2)],
    ![1, 1, (1/4)],
    ![(1/2), -1, (-1/2)],
    ![1, 1, (1/4)],
    ![1, (1/2), (1/2)],
    ![(1/2), 1, (1/2)],
    ![1, (1/4), 1],
    ![-1, -1, (1/4)],
    ![(1/2), -1, (-1/2)],
    ![-1, -1, (1/4)],
    ![-1, (1/2), (-1/2)],
    ![(1/2), 1, (1/2)],
    ![1, -1, (-1/4)],
    ![-1, (1/2), (-1/2)],
    ![-1, (1/2), (-1/2)],
    ![(1/2), -1, (-1/2)],
    ![1, -1, (-1/4)],
    ![-1, (1/2), (-1/2)],
    ![(1/2), -1, (-1/2)],
    ![-1, -1, (1/4)],
    ![1, (1/4), 1],
    ![1, (-1/4), -1],
    ![1, (1/4), 1],
    ![-1, (1/2), (-1/2)],
    ![-1, -1, (1/4)],
    ![1, (1/2), (1/2)],
    ![1, (1/4), 1],
    ![1, (-1/4), -1],
    ![1, 1, (1/4)],
    ![-1, -1, (1/4)],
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
  ![!![-1, -1, 1, -1; -1, -1, -1, 1; 0, 0, 0, 2; 0, 2, 0, 0],
    !![1, 0, 0, -1; 1, -1, -1, -1; 0, -1, -1, -1; 1, 1, 0, 0],
    !![0, 1, 0, -1; 0, 0, -1, -1; -1, 0, -1, 0; 1, 1, 0, 0]]

private def kZ : Fin 48 → Fin 3 → Int :=
  ![![4, -4, -1],
    ![4, 2, 2],
    ![-4, 1, -4],
    ![4, -2, -2],
    ![-4, 4, -1],
    ![4, 4, 1],
    ![4, -1, -4],
    ![-4, -4, 1],
    ![-2, -4, 2],
    ![4, -1, -4],
    ![4, -4, -1],
    ![2, -4, -2],
    ![-4, 1, -4],
    ![4, 2, 2],
    ![-4, 1, -4],
    ![-4, -4, 1],
    ![4, 2, 2],
    ![4, 4, 1],
    ![2, -4, -2],
    ![4, 4, 1],
    ![4, 2, 2],
    ![2, 4, 2],
    ![4, 1, 4],
    ![-4, -4, 1],
    ![2, -4, -2],
    ![-4, -4, 1],
    ![-4, 2, -2],
    ![2, 4, 2],
    ![4, -4, -1],
    ![-4, 2, -2],
    ![-4, 2, -2],
    ![2, -4, -2],
    ![4, -4, -1],
    ![-4, 2, -2],
    ![2, -4, -2],
    ![-4, -4, 1],
    ![4, 1, 4],
    ![4, -1, -4],
    ![4, 1, 4],
    ![-4, 2, -2],
    ![-4, -4, 1],
    ![4, 2, 2],
    ![4, 1, 4],
    ![4, -1, -4],
    ![4, 4, 1],
    ![-4, -4, 1],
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
  19624347847135942617042257319761021153585553594167906690452980446766932414261459954590036173481580456090858032234624,
  19778261924702450003379781140582462072659044188579625668089640386458147298121126172720477964868139859545221748523136,
  19778261933876445014152748255961301492256826541182263368466953670614945859112593133017079608101048310842683459403904,
  19778261933947976317171014018249462171950818259801475930893607346738292361336285376408448069855802168208069834604162,
  19778261933876444467340034467135375781300419834149775810792623970713376790463956858123133262948060361231904353976448,
  19778261933876444467340067187523068890508759252451344326785851595770247721919371712754570918109572621611829188132994,
  19778261933876445014152748383276049983517619303172630136631065390461176430418210000232245966104380656795538746802304,
  19778261933876444467340099780098690242170347458345254125534646351382344769001761252822336947013911023226190773125248,
  19777656000716234340589326083382190444033791534049886601559630965490069783864504555102557581936674764000830620205184,
  19931574802853914764425289634607463412847822479005296832437789372013809595340920466139355476918835890477731451928704,
  19778261933876444467340067188020392126802753805369199751724393410835804974339173518061121026794690416516219973697664,
  19624951422579856023040892224790536976112456296508646098229908694648025170916854035811925951453640141384623801269890,
  19778261933876585000335088811572434415272464571930626923091863135901323402630019347376257528312717285185967578316928,
  19778261933912280932155236459396684028729815458524253544073787843078927182404443436178478336883418361041648086975102,
  19932176020581109854958694818837031003858598090557299203918787042032584297564450614424303018224517042275855917678720,
  19778261933876444467340067187523076478943327419968211410510354331691308535530069438337476941753365734442794555048066,
  19777656000716094354398641827912733149256241209592512865350072761888968105836171242165040844110390585238950485458562,
  19932178378333524104380059222882888203024901290694114114017332138470817981626600840149101841198206551246274566323842,
  19624345489419364830300075152163249577645240946496625953283658098043619447728854611727566257664336249727446230793858,
  19932178378261851174741376851966462812679284027056004825447046876226546709919388869620819504416602948638604666110080,
  19778261933876444465204080152099482044292848169299918265693930478819800113730888889391171460343493167017722562773120,
  19624951422651246793064168955604961071254698211881435562203609682381664996618534835436273685099555709965375304138880,
  19778261933876303934345012843086017874729853149925671968957942479092277715256970409000959346800083581046793141649536,
  19778865518494071273444899206430369424646783792537334613838027163916902891373460919120197259043270294176041736896640,
  19778261933876444467340034467135375810943194678902722244181460386441839641264062259935404494173559941889239916904576,
  19624949064934670104219290530967278767137354229522844934877244276437196158210092429059606780032109404283364253401216,
  19624951422615551408056669783645257758582909968300349228155127877076454564195948882438973698378156268449584384081538,
  19778863151675171954517100398729326503944767798568966787156357437578697099312936067364714309959318020733723564081280,
  19778264282419027787985976272756646802498326163054864406408681394393398633076898965873044629442617727026659055403136,
  19778261933840749082324289628670290747172868987633972277319207755419669133198443188038412142981750462854030392589954,
  19778863160777634568646406894555846960671978857891104598220057773006359004257813767329607681561278956914788960075904,
  19932178378261851174741376851469139576269497384900622577300226036126084850044163359381583265603198437205355781980288,
  19778261933876444467340067187523068920035742007966974159796452773731030059715522308250659364440279484454760838234752,
  19778261933876304481157694039336322204150312641532535662850353313223874573489281197436664065208016239981033661956224,
  19778261933876444467348378294805779498926954792849251140266263343608731208788588314600620273630504112322708508934272,
  19624951422651246793064136363029339719477317916750421012153032858887360632734866119301602438100434902036760240357504,
  19931574802853914764416978527324760392748399483246943102516924136449175442144978079456203991347983894581136328917120,
  19624949064899114703258210192158428403700648856631228591219908419994788784460672731301713122142817940069838915534976,
  19932176020581110401763032187914254881818155255292755077170039687689005200257086664939389855359820406729516569886848,
  19777660716149248829994013527430897637847889003005021938689771960088428175930112700841596201486361069468523473961088,
  19931572445173032911639242150255593216123117773165226885346579380622398886331500366593039119344661747551731064012418,
  19778261933876304483293681074759909050249523476109269332307598909836646268946498916688725963210347530185427407372416,
  19624347847171778532908758487770874175066201294665720157303655809788637651506237936273414086518715429429496156029056,
  19931574802854055297420311258656828937727316354027766478768574959127618559321611309399390458260445219135386971701376,
  19778261933876444467340067187521126221500741434143108669455506131709313530376713674325512836364541278712342927015552,
  19778261933876444467331756080242300950751205262650146244901755933842738602571189984237572586359442637478356806959232,
  19932178378297687639564889951011215763339750270338744229479886734255888532677667447323246619852085199738394745273986,
  19624347847171777986104420991378901805840413012836691400831136579225706698440788572226401300772631781790936614338688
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

/-- The rational table `201` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.T201
