import Brent.Paper2.Early.Catalogue18.accurate_262
import Brent.Paper2.Early.Catalogue18.Base
import Brent.Paper2.Data

/-! Catalogue table `accurate_262-47ALT-composed` from scan-inputs.npz (int64, shape (48,3,16),
stored scale 8) and its map from dps48-catalogue-maps.json. WRITING
BRANCH: not compiled. The generator replayed the map in exact rational
arithmetic; no property is asserted on its authority. -/
namespace Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

private def tableChunk0 : Array Int :=
  #[1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1]

private def tableChunk1 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]

private def tableChunk2 : Array Int :=
  #[1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1]

private def tableChunk3 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0]

private def tableChunk4 : Array Int :=
  #[0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk5 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, -1]

private def tableChunk6 : Array Int :=
  #[0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

private def tableChunk7 : Array Int :=
  #[0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1]

private def tableChunk8 : Array Int :=
  #[2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1]

private def tableChunk9 : Array Int :=
  #[1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0]

private def tableChunk10 : Array Int :=
  #[0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0]

private def tableChunk11 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0]

private def tableChunk12 : Array Int :=
  #[0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0]

private def tableChunk13 : Array Int :=
  #[1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1]

private def tableChunk14 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk15 : Array Int :=
  #[1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

private def tableChunk16 : Array Int :=
  #[0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0]

private def tableChunk17 : Array Int :=
  #[0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0]

private def tableChunk18 : Array Int :=
  #[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk19 : Array Int :=
  #[0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0]

private def tableChunk20 : Array Int :=
  #[0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0]

private def tableChunk21 : Array Int :=
  #[1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0]

private def tableChunk22 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0]

private def tableChunk23 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0]

private def tableChunk24 : Array Int :=
  #[0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0]

private def tableChunk25 : Array Int :=
  #[0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]

private def tableChunk26 : Array Int :=
  #[0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0]

private def tableChunk27 : Array Int :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0]

private def tableChunk28 : Array Int :=
  #[0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0]

private def tableChunk29 : Array Int :=
  #[0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0]

private def tableChunk30 : Array Int :=
  #[1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]

private def tableChunk31 : Array Int :=
  #[0, 1, 0, -1, -1, 1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 1, 1, 0, -3, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0]

private def tableChunk32 : Array Int :=
  #[1, 0, -1, 0, 1, 1, 0, 0, 1, 0, -1, 0, 1, 1, 0, 0, 1, 0, 0, -1, 1, 0, 0, 3, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1]

private def tableChunk33 : Array Int :=
  #[0, 1, -1, -2, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 2, -1, 2, 1, 0, -1, 0, 1, 0, -1, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0]

private def tableChunk34 : Array Int :=
  #[1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, -2, -2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1]

private def tableChunk35 : Array Int :=
  #[0, 1, 0, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -3, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0]

private def tableChunk36 : Array Int :=
  #[0, 1, 1, 0, 0, 0, 0, 0, 2, -1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, -2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0]

private def tableChunk37 : Array Int :=
  #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 2, 0, 1, 0, 1, 0, -1, 0, -1, 2, -1, -2, -1, 0, 1, 0, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1]

private def tableChunk38 : Array Int :=
  #[1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 3, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1]

private def tableChunk39 : Array Int :=
  #[0, 0, 1, -1, 0, 1, 0, 1, 0, 0, 1, -1, 0, 1, 0, 1, 0, 1, 1, 0, 0, -3, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0]

private def tableChunk40 : Array Int :=
  #[0, 0, 0, 0, 2, -1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -2, -1, -2, 1, 0, 1, 0, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1]

private def tableChunk41 : Array Int :=
  #[0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, -1, -1, 0, 3, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1]

private def tableChunk42 : Array Int :=
  #[0, 0, 1, -1, 0, -1, 0, -1, 0, 0, -1, 1, 0, 1, 0, 1, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -3, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0]

private def tableChunk43 : Array Int :=
  #[0, 0, 0, 0, 1, 0, 0, -1, 1, 0, -2, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 2, -1, 1, 2, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0]

private def tableChunk44 : Array Int :=
  #[0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -3, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1]

private def tableChunk45 : Array Int :=
  #[1, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 2, -2, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1]

private def tableChunk46 : Array Int :=
  #[0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, -2, -1, -1, 2, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, 0, 0, 0]

private def tableChunk47 : Array Int :=
  #[0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]

def table : Array Int :=
  (((((tableChunk0 ++ (tableChunk1 ++ tableChunk2)) ++ (tableChunk3 ++ (tableChunk4 ++ tableChunk5))) ++ ((tableChunk6 ++ (tableChunk7 ++ tableChunk8)) ++ (tableChunk9 ++ (tableChunk10 ++ tableChunk11)))) ++ (((tableChunk12 ++ (tableChunk13 ++ tableChunk14)) ++ (tableChunk15 ++ (tableChunk16 ++ tableChunk17))) ++ ((tableChunk18 ++ (tableChunk19 ++ tableChunk20)) ++ (tableChunk21 ++ (tableChunk22 ++ tableChunk23))))) ++ ((((tableChunk24 ++ (tableChunk25 ++ tableChunk26)) ++ (tableChunk27 ++ (tableChunk28 ++ tableChunk29))) ++ ((tableChunk30 ++ (tableChunk31 ++ tableChunk32)) ++ (tableChunk33 ++ (tableChunk34 ++ tableChunk35)))) ++ (((tableChunk36 ++ (tableChunk37 ++ tableChunk38)) ++ (tableChunk39 ++ (tableChunk40 ++ tableChunk41))) ++ ((tableChunk42 ++ (tableChunk43 ++ tableChunk44)) ++ (tableChunk45 ++ (tableChunk46 ++ tableChunk47))))))

def G : Fin 3 → M :=
  ![!![1, 0, -1, 0; 0, -1, 0, 1; 0, -1, 0, -1; 1, 0, 1, 0],
    !![-1, -1, 1, 0; 1, -1, -1, 0; 1, -1, -1, -2; 1, 1, 1, 0],
    !![0, 0, -1, -1; 0, 0, -1, 1; 1, 1, 0, 0; -1, 1, 0, 0]]

def Gi (m : Fin 3) : M := Residual.InverseReplay.inverse (G m)

def perm : Fin 48 → Fin 48 :=
  ![47, 0, 1, 31, 2, 3, 4, 5, 32, 6, 7, 33, 8, 9, 34, 10, 35, 11, 36, 12, 13, 37, 14, 15, 38, 16, 17, 39, 18, 19, 20, 40, 21, 41, 42, 22, 23, 43, 24, 44, 25, 26, 27, 45, 28, 29, 30, 46]

def scale : Fin 48 → Fin 3 → ℚ :=
  ![![-2, 1, (-1/4)],
    ![-2, (-1/2), (1/2)],
    ![-2, (1/4), -1],
    ![2, (-1/2), (-1/2)],
    ![2, 1, (1/4)],
    ![2, 1, (1/4)],
    ![2, (-1/4), -1],
    ![2, 1, (1/4)],
    ![-1, -1, (1/2)],
    ![-2, (1/4), -1],
    ![2, 1, (1/4)],
    ![1, -1, (-1/2)],
    ![-2, (-1/4), 1],
    ![2, (-1/2), (-1/2)],
    ![-2, (1/4), -1],
    ![2, -1, (-1/4)],
    ![2, (1/2), (1/2)],
    ![2, 1, (1/4)],
    ![1, -1, (-1/2)],
    ![-2, 1, (-1/4)],
    ![2, (-1/2), (-1/2)],
    ![1, -1, (-1/2)],
    ![-2, (-1/4), 1],
    ![-2, 1, (-1/4)],
    ![-1, 1, (-1/2)],
    ![2, -1, (-1/4)],
    ![-2, (-1/2), (1/2)],
    ![1, 1, (1/2)],
    ![2, -1, (-1/4)],
    ![-2, (-1/2), (1/2)],
    ![2, (1/2), (1/2)],
    ![1, -1, (-1/2)],
    ![-2, -1, (1/4)],
    ![2, (-1/2), (-1/2)],
    ![-1, 1, (-1/2)],
    ![-2, -1, (1/4)],
    ![2, (1/4), 1],
    ![-2, (-1/4), 1],
    ![2, (-1/4), -1],
    ![2, (-1/2), (-1/2)],
    ![-2, -1, (1/4)],
    ![-2, (1/2), (-1/2)],
    ![2, (1/4), 1],
    ![-2, (1/4), -1],
    ![2, 1, (1/4)],
    ![2, -1, (-1/4)],
    ![-2, (1/2), (-1/2)],
    ![2, (1/4), 1]]

theorem left_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (Gi m * G m) i j = (1 : M) i j := by
  decide +kernel
theorem right_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (G m * Gi m) i j = (1 : M) i j := by
  decide +kernel
private def cataloguePermInv : Fin 48 → Fin 48 :=
  ![1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29, 30, 32, 35, 36, 38, 40, 41, 42, 44, 45, 46, 3, 8, 11, 14, 16, 18, 21, 24, 27, 31, 33, 34, 37, 39, 43, 47, 0]

private theorem catalogue_perm_left_inverse : ∀ s : Fin 48, cataloguePermInv (perm s) = s := by
  decide +kernel

theorem perm_injective : Function.Injective perm :=
  Function.LeftInverse.injective catalogue_perm_left_inverse
theorem scale_product : ∀ s : Fin 48, scale s 0 * scale s 1 * scale s 2 = 8 / 16 := by decide +kernel

theorem cronosTable_parent : table = accurate_262.table := by rfl
theorem cronosG_parent : G = accurate_262.G := by rfl
theorem cronosPerm_parent : perm = accurate_262.perm := by rfl
theorem cronosScale_parent : scale = accurate_262.scale := by rfl

theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m * cycRaw dps48Table s (m + 1))) i j =
      (cycRaw table (perm s) m * G (m + 1)) i j := by
  simpa only [cronosTable_parent, cronosG_parent, cronosPerm_parent, cronosScale_parent]
    using accurate_262.gauge_entries

theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (8 / 16) :=
  rawEquivalent_of_gauge _ _ _ _ G Gi (fun m => Matrix.ext (right_entries m))
    (fun m => Matrix.ext (left_entries m)) scale perm perm_injective scale_product
    (fun s m => Matrix.ext (gauge_entries s m))

/-- The rational table `accurate_262-47ALT-composed` is equivalent to the rational DPS48 table. -/
theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 8) 1 1 :=
  rational_of_raw (by norm_num) (by norm_num) raw

end Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed
