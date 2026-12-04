import Brent.Paper2.Early.Catalogue18.BoreasInteger
import Brent.Paper2.Data

/-! Catalogue table `202` from scan-inputs.npz (int64, shape (48,3,16),
stored scale 4) and its map from dps48-catalogue-maps.json. WRITING
BRANCH: not compiled. The generator replayed the map in exact rational
arithmetic; no property is asserted on its authority. -/
namespace Brent.Paper2.Early.Catalogue18.T202
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

private def tableChunk0 : Array Int :=
  #[2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]

private def tableChunk1 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]

private def tableChunk2 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0]

private def tableChunk3 : Array Int :=
  #[2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, -1, 0, -1, 0, -2, 1, 0, -1, 0, 0, 0, 0, -1, 1, -1, 0, 1, -1, 1, 0]

private def tableChunk4 : Array Int :=
  #[0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0]

private def tableChunk5 : Array Int :=
  #[0, 0, -2, 2, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

private def tableChunk6 : Array Int :=
  #[-2, -2, 2, -2, -2, -2, 2, -2, 2, 2, -2, 2, 0, 0, 0, 0, -2, -2, -2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk7 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk8 : Array Int :=
  #[1, 0, 0, 1, 1, 2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, -1, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, -2, 1, 0, 1, -1, 1, 0, 0, -1, 0]

private def tableChunk9 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 1, -1, 0, 1, 1, -1, 0, 1]

private def tableChunk10 : Array Int :=
  #[0, 0, 2, -2, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

private def tableChunk11 : Array Int :=
  #[1, 0, 0, 1, -1, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, -1, 0, 1, -1, 0, 0, 0, 0, -1, 0, 1, 0]

private def tableChunk12 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, -1, 1]

private def tableChunk13 : Array Int :=
  #[-2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, -1, 1, -1, 0]

private def tableChunk14 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -1, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 2, 1, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, -1, 0]

private def tableChunk15 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def tableChunk16 : Array Int :=
  #[0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, -2, 0, 0, 0, -2, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 1, -1, 1, 0, 1, -1, 1, 0]

private def tableChunk17 : Array Int :=
  #[2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0]

private def tableChunk18 : Array Int :=
  #[1, 0, 2, -1, -1, 0, -2, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, -1, 1, 0, -1, 1, -1, 0, 0, 0, 0, 0, -1, 2, -1, 0]

private def tableChunk19 : Array Int :=
  #[2, 0, 2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 2, 2, 0, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, 1, 0, 1, -1, 1, 0, 0, 0, 0, 0]

private def tableChunk20 : Array Int :=
  #[0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0]

private def tableChunk21 : Array Int :=
  #[1, 0, 0, 1, 1, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 2, 2, 0, -2, -2, 0, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, -1, 0, 1, -1, -1, 0, 1, -2, 0, 0, 0, 0]

private def tableChunk22 : Array Int :=
  #[0, 2, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk23 : Array Int :=
  #[0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, 1, 0, 1, -1, 1, 0, 0, 0, 0]

private def tableChunk24 : Array Int :=
  #[1, 0, 0, 1, 1, 2, -2, 1, -2, -2, 2, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, -1, -2, -1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 1, 0]

private def tableChunk25 : Array Int :=
  #[0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, -2, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 1, -1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0]

private def tableChunk26 : Array Int :=
  #[0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk27 : Array Int :=
  #[1, 2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, -2, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0, -1, 0, 1, 0, -1, -1, 1, 0, -1, 1, 0, 0, 0]

private def tableChunk28 : Array Int :=
  #[0, 0, 0, 0, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0]

private def tableChunk29 : Array Int :=
  #[-2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk30 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk31 : Array Int :=
  #[-1, 0, -2, 1, -1, 0, -2, 1, 2, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 0, -2, -2, -2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, -1, 1, 0, 1, -1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0]

private def tableChunk32 : Array Int :=
  #[0, 0, 0, 0, -2, -2, 2, -2, 2, 2, -2, 2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

private def tableChunk33 : Array Int :=
  #[0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 2, 1, 0, 0, 0, 0, 0, -2, -2, 0, 2, -1, -2, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0]

private def tableChunk34 : Array Int :=
  #[1, 2, 0, 1, 1, 0, 0, 1, -2, -2, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 0, 0]

private def tableChunk35 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 1, 0, -1, 1, 1, 0, -1, 1, 0, 0, 0, 0]

private def tableChunk36 : Array Int :=
  #[0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk37 : Array Int :=
  #[0, 2, 0, 0, 0, -2, 2, 0, 0, 0, -1, 0, 0, 2, -1, 0, 0, -2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, -1, 1, -1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk38 : Array Int :=
  #[2, 2, 0, 2, 2, 2, 0, 2, -2, -2, 0, -2, 0, 0, 0, 0, -2, -2, -2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk39 : Array Int :=
  #[0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 1, 0, 0, 0, 1, 0, -1, -2, -1, 0, 0, 2, 2, 2, 0, 2, 2, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0]

private def tableChunk40 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1]

private def tableChunk41 : Array Int :=
  #[0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, 0, 0, 2, 2, 0, -2, 2, 2, 0, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def tableChunk42 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, -2, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]

private def tableChunk43 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 0, 1, 1, 0, -1, 2, 1, -2, 1, 0]

private def tableChunk44 : Array Int :=
  #[2, 2, 0, 2, 0, 0, 0, 0, -2, -2, 0, -2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

private def tableChunk45 : Array Int :=
  #[0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0]

private def tableChunk46 : Array Int :=
  #[0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, 1, 0, 1, -1, 1, 0]

private def tableChunk47 : Array Int :=
  #[2, 2, 0, 2, 2, 2, -2, 2, -2, -2, 1, -2, 0, 0, 1, 0, 2, 2, 2, 0, 0, -1, -2, -1, -2, -2, -2, 0, -2, -2, -2, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def table : Array Int :=
  (((((tableChunk0 ++ (tableChunk1 ++ tableChunk2)) ++ (tableChunk3 ++ (tableChunk4 ++ tableChunk5))) ++ ((tableChunk6 ++ (tableChunk7 ++ tableChunk8)) ++ (tableChunk9 ++ (tableChunk10 ++ tableChunk11)))) ++ (((tableChunk12 ++ (tableChunk13 ++ tableChunk14)) ++ (tableChunk15 ++ (tableChunk16 ++ tableChunk17))) ++ ((tableChunk18 ++ (tableChunk19 ++ tableChunk20)) ++ (tableChunk21 ++ (tableChunk22 ++ tableChunk23))))) ++ ((((tableChunk24 ++ (tableChunk25 ++ tableChunk26)) ++ (tableChunk27 ++ (tableChunk28 ++ tableChunk29))) ++ ((tableChunk30 ++ (tableChunk31 ++ tableChunk32)) ++ (tableChunk33 ++ (tableChunk34 ++ tableChunk35)))) ++ (((tableChunk36 ++ (tableChunk37 ++ tableChunk38)) ++ (tableChunk39 ++ (tableChunk40 ++ tableChunk41))) ++ ((tableChunk42 ++ (tableChunk43 ++ tableChunk44)) ++ (tableChunk45 ++ (tableChunk46 ++ tableChunk47))))))

def G : Fin 3 → M :=
  ![!![0, 0, 0, 2; 0, -2, 0, 0; 1, 1, 1, -1; 1, 1, -1, 1],
    !![0, 1, 1, 0; 0, -1, -1, -1; -1, -1, 0, 0; -1, 0, 0, 1],
    !![1, 1, 0, 0; 0, -1, 0, 1; 0, 0, -1, -1; 1, 0, 1, 0]]

def Gi (m : Fin 3) : M := Residual.InverseReplay.inverse (G m)

def perm : Fin 48 → Fin 48 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

def scale : Fin 48 → Fin 3 → ℚ :=
  ![![-1, -1, (1/4)],
    ![-1, (1/2), (-1/2)],
    ![-1, (1/4), -1],
    ![-1, (-1/2), (1/2)],
    ![1, -1, (-1/4)],
    ![1, 1, (1/4)],
    ![1, (-1/4), -1],
    ![-1, -1, (1/4)],
    ![(1/2), -1, (-1/2)],
    ![-1, (-1/4), 1],
    ![1, -1, (-1/4)],
    ![(-1/2), -1, (1/2)],
    ![-1, (1/4), -1],
    ![-1, (-1/2), (1/2)],
    ![1, (1/4), 1],
    ![-1, -1, (1/4)],
    ![-1, (-1/2), (1/2)],
    ![-1, 1, (-1/4)],
    ![(-1/2), -1, (1/2)],
    ![-1, 1, (-1/4)],
    ![-1, (1/2), (-1/2)],
    ![(-1/2), 1, (-1/2)],
    ![-1, (-1/4), 1],
    ![-1, -1, (1/4)],
    ![(-1/2), -1, (1/2)],
    ![-1, -1, (1/4)],
    ![1, (1/2), (1/2)],
    ![(-1/2), 1, (-1/2)],
    ![-1, -1, (1/4)],
    ![-1, (1/2), (-1/2)],
    ![-1, (1/2), (-1/2)],
    ![(-1/2), -1, (1/2)],
    ![1, 1, (1/4)],
    ![1, (1/2), (1/2)],
    ![(-1/2), -1, (1/2)],
    ![1, 1, (1/4)],
    ![-1, (1/4), -1],
    ![-1, (-1/4), 1],
    ![-1, (1/4), -1],
    ![-1, (1/2), (-1/2)],
    ![1, -1, (-1/4)],
    ![-1, (1/2), (-1/2)],
    ![-1, (-1/4), 1],
    ![-1, (-1/4), 1],
    ![-1, -1, (1/4)],
    ![1, 1, (1/4)],
    ![-1, (1/2), (-1/2)],
    ![-1, (-1/4), 1]]

theorem left_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (Gi m * G m) i j = (1 : M) i j := by
  decide +kernel
theorem right_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (G m * Gi m) i j = (1 : M) i j := by
  decide +kernel
private theorem perm_id : ∀ s : Fin 48, perm s = s := by decide +kernel

theorem perm_injective : Function.Injective perm := by
  intro a b h
  simpa only [perm_id] using h

private def GZ : Fin 3 → Boreas.ZM :=
  ![!![0, 0, 0, 2; 0, -2, 0, 0; 1, 1, 1, -1; 1, 1, -1, 1],
    !![0, 1, 1, 0; 0, -1, -1, -1; -1, -1, 0, 0; -1, 0, 0, 1],
    !![1, 1, 0, 0; 0, -1, 0, 1; 0, 0, -1, -1; 1, 0, 1, 0]]

private def kZ : Fin 48 → Fin 3 → Int :=
  ![![-4, -4, 1],
    ![-4, 2, -2],
    ![-4, 1, -4],
    ![-4, -2, 2],
    ![4, -4, -1],
    ![4, 4, 1],
    ![4, -1, -4],
    ![-4, -4, 1],
    ![2, -4, -2],
    ![-4, -1, 4],
    ![4, -4, -1],
    ![-2, -4, 2],
    ![-4, 1, -4],
    ![-4, -2, 2],
    ![4, 1, 4],
    ![-4, -4, 1],
    ![-4, -2, 2],
    ![-4, 4, -1],
    ![-2, -4, 2],
    ![-4, 4, -1],
    ![-4, 2, -2],
    ![-2, 4, -2],
    ![-4, -1, 4],
    ![-4, -4, 1],
    ![-2, -4, 2],
    ![-4, -4, 1],
    ![4, 2, 2],
    ![-2, 4, -2],
    ![-4, -4, 1],
    ![-4, 2, -2],
    ![-4, 2, -2],
    ![-2, -4, 2],
    ![4, 4, 1],
    ![4, 2, 2],
    ![-2, -4, 2],
    ![4, 4, 1],
    ![-4, 1, -4],
    ![-4, -1, 4],
    ![-4, 1, -4],
    ![-4, 2, -2],
    ![4, -4, -1],
    ![-4, 2, -2],
    ![-4, -1, 4],
    ![-4, -1, 4],
    ![-4, -4, 1],
    ![4, 4, 1],
    ![-4, 2, -2],
    ![-4, -1, 4]]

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
  19778261924702450003379781140582462072890624847109702121965906260716501792492350950852398633799698521022532027449986,
  19778264282419027787985976400071395293760931710079985354110185202731428673180328941159068047829266537148284066103424,
  19777660706975394350080113593253458248806854773003284930790091810742228438513139684406748650173660615067780987781248,
  19778860821408906819403773098585502283650258441252035781064683746994403059476054600881452658918831093787792616095874,
  19778261933840747988698927237164328560920854336820252624726404635526118005652419034146108017810094266067385290096768,
  19778264282419027241173295077003665679729994552700069733263278892919120067553835366644906635802917596303458480062592,
  19778261933876444467340067187523076478943330967519754380173151113774988068577385076245523241831633643391453105389182,
  19778261933912280383214912054891987966882970431001350655529090307226757152944360478315610514379471551461569253638272,
  19777660707010950844683146072373545720481051277448829393653533697070152615482062989404553906471893286801054241947777,
  19932173681248357463096584624955430509962702121374614095120047354295139741976917235004345479543168635314360771707008,
  19778261933876445014152748383276049983518527490170911613338726162802438707974338728018311378016157434049871040643200,
  19778863151603640104677809740833730520279521468930143739997288382192159483294608807796141878113966418975295124045953,
  19931577142186806595648780420001398161420322418531935510827803285019031356100915602128852865838121385703638904635520,
  19777663046343982115276361276458700416678016556747943378426076276886101583610401738025067807158090493184208720003198,
  19777660716149388816176386676114975148820010884514479250212766380014433598419772684237032076835886630657707602903168,
  19932176020581110401763032187914254881819964520436450315185700280189352035740774008224876239297503965919900459892864,
  19778860821409185698134878362927050709595319058052276302519952121030443403994303185814668737140315689855784811790464,
  19778860821409046258773497517276722260801704769720247536076225710629400514152550284065357019728232461461151753076866,
  19777665394886425449739864747250012309321255165516332909916725995086676904281987415905336587306423505307845395644545,
  19778261933876583906709791606212361346110131664492716229264939333128250089540372268907838936241372975881783739580546,
  19778264282419026694360613881250684556961662914738500294312528254907036749563785714114953897069122166841459624542336,
  19778261933804912617492465422344777475062873072613925906182542375276419080149663545705264486413448548514058385522817,
  19778261933876444467340067187525004000377607466480217645760199099131162280701459337503027137665427347387003480998528,
  19778261933912140945989518371981937553987079490558181194442913537379636170692342579380687671501744034587495110836352,
  19778863160813331047287546844914587290144095231728583281422351082243187343262927564165423613483295031731422266163329,
  19778261933912279838546561467603500366030531975900726400033005772092027874773457964147338006270148629273302664249984,
  19778261933876444467331756080242300950751208796344065999839307798371988767047053359964354332052987672646382988066944,
  19778261943014603560093858954383244232257744666631655872088003358125028810332295796747805720714420069468213539275393,
  19778863160777634568646439487131460723898995376323379932151684971370930102136737786255374104805652949606553347981440,
  19778261933876444467340067187521133809935309601606055859833104153153928176299119346835953687368734006687251510100094,
  19778261933876444467348410886882134945403230889948753177986021910745911227204171805605549015274094701758329491849344,
  19778261933876584453522472801965342439235690210772082292608777279523526931687473848656078680963447964958082423750783,
  19778863160777634568646406894555846960671978871640678218017840843842350542138220341904289578038630344645725514662016,
  19778264282419026694360613881248741888069435404990063413773096938038714882640457259102717836243639095488892576366720,
  19778261943086274302498503941503200537359874961560525298967180498180015195493858836727045301620467808730870609642113,
  19778261933912140401312824085332441229233967912184288860303443397185288421347520463128105216586731523152996569481344,
  19778261933876444467348410760064709660906728980934772363665636863818555146126867194906962922699186128956435357270656,
  19778261933876444467331723614983363229863845690169951503841878357284807883448467574787705591249339217979365457429120,
  19778261933876444467340067188020392126802757352920953349171898616817869597297209141016053491096234410867713520992898,
  19778264282419027787977632700712329238751577937217777959795126186152652458381999625369496752859032003400853371256960,
  19931574802853914764425289634603593251932503822203063342056766916932638119388807583992246166547694697295030180151424,
  19778261933876444467340067187521126221499836822303144102237232475605829278762555987781676322624003430808973178077312,
  19778261943050438933436340270384585790406123274725011003461819665244130223665637531924156146190810832750339044704384,
  19778858472937995334787871392477101238935346866056917340237837274853631597657103101765882810316833277910446124335232,
  19778261943050438931300353233966352471601314926454207981369706385298326198512490123260775122510787459604705179632258,
  19778261933912279838538217895059916956151527198482105128962683081956991326809944829887131614441316665050881299874432,
  19778860821409185698143189470207818649237082725490395184119900879599151681840093485678047159835741633870827475730560,
  19778261933876444467340067188020384538252390001063684130698206235978000822186923869106976226478584745754317857784450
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

/-- The rational table `202` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.T202
