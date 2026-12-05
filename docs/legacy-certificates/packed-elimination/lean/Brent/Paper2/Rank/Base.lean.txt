import Brent.Paper2.Rank.Original
import Brent.Paper2.Rank.Witnesses.AT47
import Brent.Paper2.Rank.Witnesses.KM47
import Brent.Paper2.Rank.Witnesses.C3
import Brent.Paper2.Rank.Witnesses.C4
import Brent.Paper2.Rank.Witnesses.C5
import Brent.Paper2.Rank.Witnesses.Gamma47B
import Brent.Paper2.Rank.Witnesses.DPS48

/-! Actual rank goals, with explicit packed elimination witnesses. Every
row identity, pivot, coverage and ordering check remains kernel checked. -/
namespace Brent.Paper2
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def binaryTrace : BinaryPoint → Trace 2256 4096 2117
  | .at47 => RankWitness.at47
  | .km47 => RankWitness.km47
  | .c3 => RankWitness.c3
  | .c4 => RankWitness.c4
  | .c5 => RankWitness.c5
  | .gamma47B => RankWitness.gamma47B

def dpsTrace : Trace 2304 4096 2153 := RankWitness.dps48


end Brent.Paper2
