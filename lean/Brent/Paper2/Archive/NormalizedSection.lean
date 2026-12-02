import Brent.Paper2.Archive.Transport.Decode
import Brent.Paper2.Archive.Transport.ParserMarkEvaluation
import Brent.Paper2.Archive.KernelReflexivity

/-! Original normalized five-base section and coordinate map, with
the exact archive coefficients. The sixth exponent is unused. -/
namespace Brent.Paper2.Archive.NormalizedSection
open SparseRat TransportCheck
open ActualTransport (parsePoly parseFraction Factored)

def dictionary : Array Poly :=
  ((ActualTransport.split 124 ("0082.|0102.|1002.|1102.0082.|0012.|0001.0082.|0003.0082.|0802.|1902.0081.0882.|0001.0802.|0903.0082.|0101.0082.|0103.0082.|0002.0803.0081.0882.|0004.0807.0882.|1101.1902.0882.|1181.1112.0092.|1181.1982.1112.0092.|1182.1983.11G1.19G2.1111.0091.1192.00H2.|0002.0081.0882.|0104.0081.0882.|0001.0804.|0003.0804.0082.|1182.11G1.19G2.1111.0091.1192.00H2.|1203.1112.0092.|1181.1912.0892.|1101.1902.0081.0884.|1182.1111.0091.1192.00H2.".toList.map Char.toNat)).map parsePoly).toArray

def fractionRows : Array String := #[
  "0.1..|4.1..|4.1.000102.0304|0.1..|0.1..|0.1..|3.1..|7.1.05.06|2.1..|2.1.0307.08|2.1.0009.08|1.1.00.08|0.1..|0.1..|0.1..|0.1..|0.1..|1.2.06030804.0007020101|3.1.060804.070000|0.1..|2.1.06030804.0007020101|0.1..|2.1.060804.070000|2.1.08.0107",
  "1.1.0009.07|1.1.0609.07|3.1.09.07|3.1..|4.1.09.07|0.1..|1.1.06.07|4.1.0009.07|0.1..|0.1..|4.1..|0.1..|0.1..|8.1.020101.0003|4.1.0A0102.000307|0.1..|0.1..|0.1..|4.1.0B07.0C|1.1.0007.0C|0.1..|0.1..|1.1.07.|0.1..",
  "2.1.09.|2.1.09.|0.1..|0.1..|0.1..|0.1..|2.1..|3.1.0D.06|2.1..|0.1..|2.1.0009.0102|1.1.00.0102|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|4.1.060102.0307|0.1..|0.1..|1.1.0602.07|3.1.060102.0307|2.1.0002.07",
  "0.1..|0.1..|2.1..|3.1.07.0E|4.1.09.0E|0.1..|0.1..|4.1.09.0E|3.1..|3.1..|0.1..|4.1.00.0102|0.1..|0.1..|4.1.00.03|4.1.00.0102|3.1.010E02.030704|0.1..|3.1.010E02.0007|0.1..|0.1..|0.1..|2.1.010E02.0007|0.1..",
  "3.1..|0.1..|4.1.000102.0304|0.1..|0.1..|0.1..|0.1..|0.1..|1.1..|0.1..|2.1.09.|2.1.0F.0102|0.1..|0.1..|0.1..|2.1.0307.0102|4.1..07|2.2.060304.07020101|4.1.0504.0007|0.1..|1.1.050304.07020101|2.1.02.07|1.1.0604.0007|0.1..",
  "4.1..|4.1..|0.1..|0.1..|0.1..|0.1..|3.1.0G.0H|7.1.0I.060H|2.1..|0.1..|1.1.09.|2.1..|0.1..|3.1.0107.00|4.1.0107.00|0.1..|0.1..|1.2.0603040H.070201010G|1.1.060H.000307|0.1..|2.2.0603040H.070201010G|0.1..|2.1.060H.000307|0.1..",
  "2.1.0009.07|2.1.0609.07|4.1..|0.1..|3.1..|0.1..|2.1.06.07|3.1.0J.07|1.1..|0.1..|1.1.000K.0C0102|2.1.00.0102|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|3.1.0102.03|4.1.0102.00|3.1.0102.00|1.1.0C02.00|0.1..|2.1.0C02.00",
  "2.1.0009.06|2.1.09.|0.1..|0.1..|0.1..|0.1..|2.1..|3.1.0509.06|0.1..|0.1..|4.1..|4.1..|0.1..|0.1..|4.1.0102.03|0.1..|0.1..|0.1..|4.1.06.07|1.1.06.07|0.1..|1.1.06.07|1.1.06.07|2.1.06.07",
  "2.1.0009.0L|2.1.0609.0L|4.1..|4.1.07.0L|3.1.09.0L|4.1.07.0L|2.1.0M.0L|3.1.0009.0L|0.1..|0.1..|0.1..|0.1..|0.1..|4.1..|2.1.0A.0107|0.1..|0.1..|0.1..|0.1..|3.1.020L0101.0C03|4.1.010L.0C|0.1..|0.1..|0.1..",
  "3.1..|3.1.06.00|7.1.010902.0H|0.1..|8.1.010702.0H|0.1..|4.1.060G.000H|8.1.0N.000H|2.1..|0.1..|1.1.0K.0C|2.1..|0.1..|3.1.0107.0C|4.1.0109.0C|0.1..|0.1..|0.1..|2.1.0H.0307|0.1..|1.2.000O0H.070201010G|0.1..|0.1..|0.1..",
  "0.1..|4.1..|3.1.0P.030704|0.1..|4.1..|0.1..|0.1..|0.1..|1.1..|1.1.0307.08|1.1.0009.08|2.1.00.08|3.1.0107.08|3.1.0109.08|4.1.010L.08|0.1..|0.1..|2.2.06030804.010G|0.1..|0.1..|1.1.06030804.010G|0.1..|0.1..|2.1.08.01",
  "2.1.0009.07|2.1.0609.07|0.1..|0.1..|0.1..|4.1..|2.1.0M.07|3.1.0509.07|4.1..|0.1..|0.1..|0.1..|0.1..|0.1..|4.1.00.03|0.1..|4.1..00|0.1..|0.1..|2.1.0102.00|1.1.03.00|2.1.0102.00|0.1..|1.1.0102.00",
  "0.1..|0.1..|2.1..|0.1..|0.1..|2.1.0304.000102|2.1.0304.000102|0.1..|0.1..|0.1..|0.1..|0.1..|4.1..|4.1.09.07|3.1.0Q.0307|0.1..|4.1.000102.0304|0.1..|0.1..|0.1..|0.1..|4.1.01010202.0304|0.1..|4.1.000102.0304",
  "4.1..|0.1..|4.1.0P.030704|0.1..|3.1..|0.1..|0.1..|7.1..|1.1..|0.1..|2.1.09.|2.1.0F.0102|4.1.0107.00|4.1.0109.00|3.1.0109.00|2.1.0307.0102|0.1..|1.2.00060304.010G|0.1..|0.1..|2.1.00050304.010G|2.1.02.|0.1..|0.1..",
  "0.1..|0.1..|2.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|2.1..|0.1..|8.1.01020000.030304|4.1.06.|8.1.060102.03|8.1.0102.03|7.1.05.|8.1.0001010202.030304|3.1.060102.03|7.1.0001010202.030304",
  "1.1.030904.010E02|1.1.06030904.00010E02|2.1..|3.1.07.0E|4.1.09.0E|2.1.06030704.00010E02|2.1.06030904.00010E02|4.1.090R.00010E02|4.1.09.07|4.1..|4.1.09.07|4.1.09.07|4.1..|4.1.09.07|3.1.0Q.0307|4.1..|3.1.010E02.030704|0.1..|0.1..|0.1..|0.1..|0.1..|0.1..|0.1.."
]

def fractions : Array Factored :=
  (fractionRows.toList.flatMap fun r =>
    (ActualTransport.split 124 (r.toList.map Char.toNat)).map parseFraction).toArray

def coordinates : Array Factored :=
  ((ActualTransport.split 124 ("2.2.000304.0G|1.2.060304.0G|2.1..|2.1.07.|2.2.0003.020101|2.1.00.0102".toList.map Char.toNat)).map parseFraction).toArray

def expand (q : Rat) (fs : List Nat) : Poly :=
  if q=0 then [] else
    fs.foldl (fun p i => ActualTransport.normal (mul p (dictionary.getD i [])))
      [(fun _ => 0,q)]

def num (x : Factored) : Poly := expand x.scalar x.numerator
def den (x : Factored) : Poly := expand 1 x.denominator

-- The original encoded rows and parser remain the authoritative data.
-- Check their complete decoded array once, then use the identical compact
-- fraction records in every closed section and moving-frame certificate.
private def fractionReplayTable : Array Factored :=
  #[⟨0,[],[]⟩,⟨2,[],[]⟩,⟨2,[0,1,2],[3,4]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-2,[],[]⟩,⟨-4,[5],[6]⟩,
    ⟨1,[],[]⟩,⟨1,[3,7],[8]⟩,⟨1,[0,9],[8]⟩,⟨-1,[0],[8]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨(-1/2),[6,3,8,4],[0,7,2,1,1]⟩,⟨-2,[6,8,4],[7,0,0]⟩,⟨0,[],[]⟩,⟨1,[6,3,8,4],[0,7,2,1,1]⟩,⟨0,[],[]⟩,⟨1,[6,8,4],[7,0,0]⟩,⟨1,[8],[1,7]⟩,
    ⟨-1,[0,9],[7]⟩,⟨-1,[6,9],[7]⟩,⟨-2,[9],[7]⟩,⟨-2,[],[]⟩,⟨2,[9],[7]⟩,⟨0,[],[]⟩,⟨-1,[6],[7]⟩,⟨2,[0,9],[7]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨4,[2,1,1],[0,3]⟩,⟨2,[10,1,2],[0,3,7]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[11,7],[12]⟩,⟨-1,[0,7],[12]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-1,[7],[]⟩,⟨0,[],[]⟩,
    ⟨1,[9],[]⟩,⟨1,[9],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[],[]⟩,⟨-2,[13],[6]⟩,
    ⟨1,[],[]⟩,⟨0,[],[]⟩,⟨1,[0,9],[1,2]⟩,⟨-1,[0],[1,2]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[6,1,2],[3,7]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-1,[6,2],[7]⟩,⟨-2,[6,1,2],[3,7]⟩,⟨1,[0,2],[7]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[],[]⟩,⟨-2,[7],[14]⟩,⟨2,[9],[14]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[9],[14]⟩,
    ⟨-2,[],[]⟩,⟨-2,[],[]⟩,⟨0,[],[]⟩,⟨2,[0],[1,2]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[0],[3]⟩,⟨2,[0],[1,2]⟩,
    ⟨-2,[1,14,2],[3,7,4]⟩,⟨0,[],[]⟩,⟨-2,[1,14,2],[0,7]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[1,14,2],[0,7]⟩,⟨0,[],[]⟩,
    ⟨-2,[],[]⟩,⟨0,[],[]⟩,⟨2,[0,1,2],[3,4]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨-1,[],[]⟩,⟨0,[],[]⟩,⟨1,[9],[]⟩,⟨1,[15],[1,2]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[3,7],[1,2]⟩,
    ⟨2,[],[7]⟩,⟨(1/2),[6,3,4],[7,2,1,1]⟩,⟨2,[5,4],[0,7]⟩,⟨0,[],[]⟩,⟨-1,[5,3,4],[7,2,1,1]⟩,⟨1,[2],[7]⟩,⟨-1,[6,4],[0,7]⟩,⟨0,[],[]⟩,
    ⟨2,[],[]⟩,⟨2,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-2,[16],[17]⟩,⟨-4,[18],[6,17]⟩,
    ⟨1,[],[]⟩,⟨0,[],[]⟩,⟨-1,[9],[]⟩,⟨1,[],[]⟩,⟨0,[],[]⟩,⟨-2,[1,7],[0]⟩,⟨2,[1,7],[0]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨(-1/2),[6,3,4,17],[7,2,1,1,16]⟩,⟨-1,[6,17],[0,3,7]⟩,⟨0,[],[]⟩,⟨(1/2),[6,3,4,17],[7,2,1,1,16]⟩,⟨0,[],[]⟩,⟨1,[6,17],[0,3,7]⟩,⟨0,[],[]⟩,
    ⟨1,[0,9],[7]⟩,⟨1,[6,9],[7]⟩,⟨2,[],[]⟩,⟨0,[],[]⟩,⟨-2,[],[]⟩,⟨0,[],[]⟩,⟨1,[6],[7]⟩,⟨-2,[19],[7]⟩,
    ⟨-1,[],[]⟩,⟨0,[],[]⟩,⟨-1,[0,20],[12,1,2]⟩,⟨1,[0],[1,2]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-2,[1,2],[3]⟩,⟨2,[1,2],[0]⟩,⟨-2,[1,2],[0]⟩,⟨-1,[12,2],[0]⟩,⟨0,[],[]⟩,⟨1,[12,2],[0]⟩,
    ⟨1,[0,9],[6]⟩,⟨1,[9],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[],[]⟩,⟨-2,[5,9],[6]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[],[]⟩,⟨2,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[1,2],[3]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[6],[7]⟩,⟨-1,[6],[7]⟩,⟨0,[],[]⟩,⟨-1,[6],[7]⟩,⟨-1,[6],[7]⟩,⟨1,[6],[7]⟩,
    ⟨1,[0,9],[21]⟩,⟨1,[6,9],[21]⟩,⟨2,[],[]⟩,⟨2,[7],[21]⟩,⟨-2,[9],[21]⟩,⟨2,[7],[21]⟩,⟨1,[22],[21]⟩,⟨-2,[0,9],[21]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[],[]⟩,⟨1,[10],[1,7]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-2,[2,21,1,1],[12,3]⟩,⟨2,[1,21],[12]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨-2,[],[]⟩,⟨-2,[6],[0]⟩,⟨-4,[1,9,2],[17]⟩,⟨0,[],[]⟩,⟨4,[1,7,2],[17]⟩,⟨0,[],[]⟩,⟨2,[6,16],[0,17]⟩,⟨4,[23],[0,17]⟩,
    ⟨1,[],[]⟩,⟨0,[],[]⟩,⟨-1,[20],[12]⟩,⟨1,[],[]⟩,⟨0,[],[]⟩,⟨-2,[1,7],[12]⟩,⟨2,[1,9],[12]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[17],[3,7]⟩,⟨0,[],[]⟩,⟨(-1/2),[0,24,17],[7,2,1,1,16]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨2,[],[]⟩,⟨-2,[25],[3,7,4]⟩,⟨0,[],[]⟩,⟨2,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨-1,[],[]⟩,⟨-1,[3,7],[8]⟩,⟨-1,[0,9],[8]⟩,⟨1,[0],[8]⟩,⟨-2,[1,7],[8]⟩,⟨-2,[1,9],[8]⟩,⟨2,[1,21],[8]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨(1/2),[6,3,8,4],[1,16]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-1,[6,3,8,4],[1,16]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[8],[1]⟩,
    ⟨1,[0,9],[7]⟩,⟨1,[6,9],[7]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[],[]⟩,⟨1,[22],[7]⟩,⟨-2,[5,9],[7]⟩,
    ⟨2,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[0],[3]⟩,⟨0,[],[]⟩,
    ⟨2,[],[0]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[1,2],[0]⟩,⟨-1,[3],[0]⟩,⟨1,[1,2],[0]⟩,⟨0,[],[]⟩,⟨-1,[1,2],[0]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[3,4],[0,1,2]⟩,⟨1,[3,4],[0,1,2]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[],[]⟩,⟨2,[9],[7]⟩,⟨-2,[26],[3,7]⟩,⟨0,[],[]⟩,
    ⟨2,[0,1,2],[3,4]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨2,[1,1,2,2],[3,4]⟩,⟨0,[],[]⟩,⟨2,[0,1,2],[3,4]⟩,
    ⟨2,[],[]⟩,⟨0,[],[]⟩,⟨2,[25],[3,7,4]⟩,⟨0,[],[]⟩,⟨-2,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨-4,[],[]⟩,
    ⟨-1,[],[]⟩,⟨0,[],[]⟩,⟨1,[9],[]⟩,⟨1,[15],[1,2]⟩,⟨2,[1,7],[0]⟩,⟨2,[1,9],[0]⟩,⟨-2,[1,9],[0]⟩,⟨1,[3,7],[1,2]⟩,
    ⟨0,[],[]⟩,⟨(-1/2),[0,6,3,4],[1,16]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[0,5,3,4],[1,16]⟩,⟨1,[2],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,
    ⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨1,[],[]⟩,⟨0,[],[]⟩,
    ⟨4,[1,2,0,0],[3,3,4]⟩,⟨2,[6],[]⟩,⟨4,[6,1,2],[3]⟩,⟨4,[1,2],[3]⟩,⟨-4,[5],[]⟩,⟨4,[0,1,1,2,2],[3,3,4]⟩,⟨-2,[6,1,2],[3]⟩,⟨-4,[0,1,1,2,2],[3,3,4]⟩,
    ⟨-1,[3,9,4],[1,14,2]⟩,⟨-1,[6,3,9,4],[0,1,14,2]⟩,⟨1,[],[]⟩,⟨-2,[7],[14]⟩,⟨2,[9],[14]⟩,⟨1,[6,3,7,4],[0,1,14,2]⟩,⟨1,[6,3,9,4],[0,1,14,2]⟩,⟨2,[9,27],[0,1,14,2]⟩,
    ⟨2,[9],[7]⟩,⟨2,[],[]⟩,⟨2,[9],[7]⟩,⟨2,[9],[7]⟩,⟨2,[],[]⟩,⟨2,[9],[7]⟩,⟨-2,[26],[3,7]⟩,⟨2,[],[]⟩,
    ⟨-2,[1,14,2],[3,7,4]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩,⟨0,[],[]⟩]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fractions_replay : fractions = fractionReplayTable := by
  kernel_rfl

def factor (s : Fin 16) (m : Fin 3) (i : Fin 8) : Factored :=
  fractionReplayTable.getD (24*s.val+8*m.val+i.val) ⟨0,[],[]⟩

/-- The public factor is exactly the original decoded fraction, not a
new rational function or a replacement for the source archive. -/
theorem factor_original (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    factor s m i = fractions.getD (24*s.val+8*m.val+i.val) ⟨0,[],[]⟩ := by
  unfold factor
  rw [fractions_replay]

def coordinate (i : Fin 6) : Factored :=
  coordinates.getD i.val ⟨0,[],[]⟩

def commonFactors : List Nat := [7,7,0,0,1,1,1,14,2,2,3,3,4,16,12,6,21,8,17]
def commonDen : Poly := expand 1 commonFactors

def term (s : Fin 16) (e : Equation) : Factored :=
  let a := factor s 0 e.1
  let b := factor s 1 e.2.1
  let c := factor s 2 e.2.2
  ⟨a.scalar*b.scalar*c.scalar,a.numerator++b.numerator++c.numerator,
    a.denominator++b.denominator++c.denominator⟩

def scaledTerm (s : Fin 16) (e : Equation) : Poly :=
  let f := term s e
  expand f.scalar (ActualTransport.cancel (commonFactors++f.numerator) f.denominator)

def scaledTensor (e : Equation) : Poly :=
  ActualTransport.normal (sumFin (fun s : Fin 16 => scaledTerm s e))

-- The 24 support masks describe exactly which original scalar
-- coefficients are nonzero. The original tensor remains unchanged.
private def factorSupportMask : Fin 3 → Fin 8 → Nat :=
  ![![44022,36839,63323,33034,42826,39168,39911,44015],
    ![44669,33801,42743,42749,46080,46882,65450,40984],
    ![55320,25649,17151,18882,28529,30932,16575,23749]]

private def factorSupport (s : Fin 16) (m : Fin 3) (i : Fin 8) : Bool :=
  (factorSupportMask m i).testBit s.val

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem factor_support_checked : ∀ (s : Fin 16) (m : Fin 3) (i : Fin 8),
    factorSupport s m i = decide ((factor s m i).scalar ≠ 0) := by
  decide +kernel

private def activeTerm (s : Fin 16) (e : Equation) : Bool :=
  factorSupport s 0 e.1 && factorSupport s 1 e.2.1 &&
    factorSupport s 2 e.2.2

private theorem scaledTerm_inactive (s : Fin 16) (e : Equation)
    (h : activeTerm s e = false) : scaledTerm s e = [] := by
  have hz : (term s e).scalar = 0 := by
    by_contra hn
    have ha : (factor s 0 e.1).scalar ≠ 0 := by
      intro hh
      apply hn
      simp [term, hh]
    have hb : (factor s 1 e.2.1).scalar ≠ 0 := by
      intro hh
      apply hn
      simp [term, hh]
    have hc : (factor s 2 e.2.2).scalar ≠ 0 := by
      intro hh
      apply hn
      simp [term, hh]
    simp [activeTerm, factor_support_checked, ha, hb, hc] at h
  simp only [scaledTerm, expand, hz, if_pos]

private theorem flatten_active_eq (xs : List (Fin 16)) (e : Equation) :
    ((xs.filter (fun s => activeTerm s e)).map
      (fun s => scaledTerm s e)).flatten =
      (xs.map (fun s => scaledTerm s e)).flatten := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases hs : activeTerm s e
    · simp [List.filter_cons, hs, scaledTerm_inactive s e hs, ih]
    · simp [List.filter_cons, hs, ih]

/-- Replay the exact original tensor using only its supported terms. -/
def scaledTensorReplay (e : Equation) : Poly :=
  ActualTransport.normal (sums
    (((List.ofFn fun s : Fin 16 => s).filter (fun s => activeTerm s e)).map
      (fun s => scaledTerm s e)))

theorem scaledTensorReplay_eq (e : Equation) :
    scaledTensorReplay e = scaledTensor e := by
  unfold scaledTensorReplay scaledTensor sumFin sums
  rw [flatten_active_eq, ← List.ofFn_comp']


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem data_sizes : dictionary.size=28 ∧ fractions.size=384 ∧ coordinates.size=6 := by decide +kernel

-- A compact table of marked values is useful for closed fraction checks.
-- Its entries are checked against the original parsed polynomial dictionary.
private def dictionaryMarks : Array Rat :=
  #[1,1,1,2,1,0,-1,1,1,0,-1,0,-1,-1,-1,1,1,2,-1,1,2,1,1,1,0,1,1,1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem dictionary_marks_checked : ∀ i : Fin 28,
    mark (dictionary.getD i.val [])=dictionaryMarks.getD i.val 0 := by
  decide +kernel

/-- Retain the original lookup for every index outside the certified table. -/
def dictionaryMark (i : Nat) : Rat :=
  if i<28 then dictionaryMarks.getD i 0 else mark (dictionary.getD i [])

theorem dictionary_mark (i : Nat) :
    mark (dictionary.getD i [])=dictionaryMark i := by
  by_cases h : i<28
  · simpa only [dictionaryMark, if_pos h] using dictionary_marks_checked ⟨i,h⟩
  · simp only [dictionaryMark, if_neg h]

def factorMarks (fs : List Nat) : Rat := (fs.map dictionaryMark).prod

private theorem mark_fold (p : Poly) (fs : List Nat) :
    mark (fs.foldl (fun p i => ActualTransport.normal (mul p (dictionary.getD i []))) p) =
      mark p * (fs.map (fun i => mark (dictionary.getD i []))).prod := by
  induction fs generalizing p with
  | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
  | cons i rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, ActualTransport.ParserMarkEvaluation.mark_normal,
      ActualTransport.ParserMarkEvaluation.mark_mul, mul_assoc]

/-- Exact evaluation at the all-one mark commutes with the original
normalization and multiplication; no expanded product is needed. -/
theorem mark_expand (q : Rat) (fs : List Nat) :
    mark (expand q fs) = q * factorMarks fs := by
  by_cases hq : q=0
  · simp [expand, hq, mark]
  · rw [expand, if_neg hq, mark_fold]
    have hinit : mark ([(fun _ : Fin 6 => 0,q)] : Poly)=q := by
      simp only [mark, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hinit]
    simp only [dictionary_mark, factorMarks]

theorem num_mark (x : Factored) :
    mark (num x)=x.scalar*factorMarks x.numerator :=
  mark_expand _ _

theorem den_mark (x : Factored) :
    mark (den x)=factorMarks x.denominator :=
  (mark_expand 1 _).trans (one_mul _)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem factor_units_factored : ∀ s : Fin 16, ∀ m : Fin 3, ∀ i : Fin 8,
    factorMarks (factor s m i).denominator≠0 := by decide +kernel

theorem factor_units : ∀ s : Fin 16, ∀ m : Fin 3, ∀ i : Fin 8,
    mark (den (factor s m i))≠0 := by
  intro s m i
  rw [den_mark]
  exact factor_units_factored s m i

private theorem coordinate_units_factored : ∀ i : Fin 6,
    factorMarks (coordinate i).denominator≠0 := by decide +kernel

theorem coordinate_units : ∀ i : Fin 6, mark (den (coordinate i))≠0 := by
  intro i
  rw [den_mark]
  exact coordinate_units_factored i

private theorem common_unit_factored : factorMarks commonFactors≠0 := by decide +kernel

theorem common_unit : mark commonDen≠0 := by
  rw [commonDen, mark_expand, one_mul]
  exact common_unit_factored

end Brent.Paper2.Archive.NormalizedSection
