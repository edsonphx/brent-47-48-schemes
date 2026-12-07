import Brent.Paper2.JetCertificate.Data.BlockD02B000
import Brent.Paper2.JetCertificate.Data.BlockD03B000
import Brent.Paper2.JetCertificate.Data.BlockD03B001
import Brent.Paper2.JetCertificate.Data.BlockD04B000
import Brent.Paper2.JetCertificate.Data.BlockD04B001
import Brent.Paper2.JetCertificate.Data.BlockD04B002
import Brent.Paper2.JetCertificate.Data.BlockD04B003
import Brent.Paper2.JetCertificate.Data.BlockD04B004
import Brent.Paper2.JetCertificate.Data.BlockD04B005
import Brent.Paper2.JetCertificate.Data.BlockD05B000
import Brent.Paper2.JetCertificate.Data.BlockD05B001
import Brent.Paper2.JetCertificate.Data.BlockD05B002
import Brent.Paper2.JetCertificate.Data.BlockD05B003
import Brent.Paper2.JetCertificate.Data.BlockD05B004
import Brent.Paper2.JetCertificate.Data.BlockD05B005
import Brent.Paper2.JetCertificate.Data.BlockD05B006
import Brent.Paper2.JetCertificate.Data.BlockD05B007
import Brent.Paper2.JetCertificate.Data.BlockD05B008
import Brent.Paper2.JetCertificate.Data.BlockD05B009
import Brent.Paper2.JetCertificate.Data.BlockD05B010
import Brent.Paper2.JetCertificate.Data.BlockD05B011
import Brent.Paper2.JetCertificate.Data.BlockD05B012
import Brent.Paper2.JetCertificate.Data.BlockD05B013
import Brent.Paper2.JetCertificate.Data.BlockD05B014
import Brent.Paper2.JetCertificate.Data.BlockD05B015
import Brent.Paper2.JetCertificate.Data.BlockD06B000
import Brent.Paper2.JetCertificate.Data.BlockD06B001
import Brent.Paper2.JetCertificate.Data.BlockD06B002
import Brent.Paper2.JetCertificate.Data.BlockD06B003
import Brent.Paper2.JetCertificate.Data.BlockD06B004
import Brent.Paper2.JetCertificate.Data.BlockD06B005
import Brent.Paper2.JetCertificate.Data.BlockD06B006
import Brent.Paper2.JetCertificate.Data.BlockD06B007
import Brent.Paper2.JetCertificate.Data.BlockD06B008
import Brent.Paper2.JetCertificate.Data.BlockD06B009
import Brent.Paper2.JetCertificate.Data.BlockD06B010
import Brent.Paper2.JetCertificate.Data.BlockD06B011
import Brent.Paper2.JetCertificate.Data.BlockD06B012
import Brent.Paper2.JetCertificate.Data.BlockD06B013
import Brent.Paper2.JetCertificate.Data.BlockD06B014
import Brent.Paper2.JetCertificate.Data.BlockD06B015
import Brent.Paper2.JetCertificate.Data.BlockD06B016
import Brent.Paper2.JetCertificate.Data.BlockD06B017
import Brent.Paper2.JetCertificate.Data.BlockD06B018
import Brent.Paper2.JetCertificate.Data.BlockD06B019
import Brent.Paper2.JetCertificate.Data.BlockD06B020
import Brent.Paper2.JetCertificate.Data.BlockD06B021
import Brent.Paper2.JetCertificate.Data.BlockD06B022
import Brent.Paper2.JetCertificate.Data.BlockD06B023
import Brent.Paper2.JetCertificate.Data.BlockD06B024
import Brent.Paper2.JetCertificate.Data.BlockD06B025
import Brent.Paper2.JetCertificate.Data.BlockD06B026
import Brent.Paper2.JetCertificate.Data.BlockD06B027
import Brent.Paper2.JetCertificate.Data.BlockD06B028
import Brent.Paper2.JetCertificate.Data.BlockD06B029
import Brent.Paper2.JetCertificate.Data.BlockD06B030
import Brent.Paper2.JetCertificate.Data.BlockD06B031
import Brent.Paper2.JetCertificate.Data.BlockD06B032
import Brent.Paper2.JetCertificate.Data.BlockD06B033
import Brent.Paper2.JetCertificate.Data.BlockD06B034
import Brent.Paper2.JetCertificate.Data.BlockD06B035
import Brent.Paper2.JetCertificate.Data.BlockD06B036
import Brent.Paper2.JetCertificate.Data.BlockD06B037
import Brent.Paper2.JetCertificate.Data.BlockD06B038
import Brent.Paper2.JetCertificate.Data.BlockD06B039

/-! Original higher coefficients in compact signed radix storage.
No arithmetic correctness is inferred from archive provenance. -/
namespace Brent.Paper2.JetCertificate

def archiveBlock : Nat → Nat → Array (Array Nat)
  | 2, 0 => Data.BlockD02B000
  | 3, 0 => Data.BlockD03B000
  | 3, 1 => Data.BlockD03B001
  | 4, 0 => Data.BlockD04B000
  | 4, 1 => Data.BlockD04B001
  | 4, 2 => Data.BlockD04B002
  | 4, 3 => Data.BlockD04B003
  | 4, 4 => Data.BlockD04B004
  | 4, 5 => Data.BlockD04B005
  | 5, 0 => Data.BlockD05B000
  | 5, 1 => Data.BlockD05B001
  | 5, 2 => Data.BlockD05B002
  | 5, 3 => Data.BlockD05B003
  | 5, 4 => Data.BlockD05B004
  | 5, 5 => Data.BlockD05B005
  | 5, 6 => Data.BlockD05B006
  | 5, 7 => Data.BlockD05B007
  | 5, 8 => Data.BlockD05B008
  | 5, 9 => Data.BlockD05B009
  | 5, 10 => Data.BlockD05B010
  | 5, 11 => Data.BlockD05B011
  | 5, 12 => Data.BlockD05B012
  | 5, 13 => Data.BlockD05B013
  | 5, 14 => Data.BlockD05B014
  | 5, 15 => Data.BlockD05B015
  | 6, 0 => Data.BlockD06B000
  | 6, 1 => Data.BlockD06B001
  | 6, 2 => Data.BlockD06B002
  | 6, 3 => Data.BlockD06B003
  | 6, 4 => Data.BlockD06B004
  | 6, 5 => Data.BlockD06B005
  | 6, 6 => Data.BlockD06B006
  | 6, 7 => Data.BlockD06B007
  | 6, 8 => Data.BlockD06B008
  | 6, 9 => Data.BlockD06B009
  | 6, 10 => Data.BlockD06B010
  | 6, 11 => Data.BlockD06B011
  | 6, 12 => Data.BlockD06B012
  | 6, 13 => Data.BlockD06B013
  | 6, 14 => Data.BlockD06B014
  | 6, 15 => Data.BlockD06B015
  | 6, 16 => Data.BlockD06B016
  | 6, 17 => Data.BlockD06B017
  | 6, 18 => Data.BlockD06B018
  | 6, 19 => Data.BlockD06B019
  | 6, 20 => Data.BlockD06B020
  | 6, 21 => Data.BlockD06B021
  | 6, 22 => Data.BlockD06B022
  | 6, 23 => Data.BlockD06B023
  | 6, 24 => Data.BlockD06B024
  | 6, 25 => Data.BlockD06B025
  | 6, 26 => Data.BlockD06B026
  | 6, 27 => Data.BlockD06B027
  | 6, 28 => Data.BlockD06B028
  | 6, 29 => Data.BlockD06B029
  | 6, 30 => Data.BlockD06B030
  | 6, 31 => Data.BlockD06B031
  | 6, 32 => Data.BlockD06B032
  | 6, 33 => Data.BlockD06B033
  | 6, 34 => Data.BlockD06B034
  | 6, 35 => Data.BlockD06B035
  | 6, 36 => Data.BlockD06B036
  | 6, 37 => Data.BlockD06B037
  | 6, 38 => Data.BlockD06B038
  | 6, 39 => Data.BlockD06B039
  | _, _ => #[]

def storageWidth (d : Nat) : Nat :=
  match d with
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | _ => 1

def archiveWord (d row chunk : Nat) : Nat :=
  ((archiveBlock d (row/128)).getD (row%128) #[]).getD chunk 0

def archiveDigit (d row x : Nat) : Nat :=
  ((archiveWord d row (x/384)) >>> (storageWidth d * (x%384))) %
    (2 ^ storageWidth d)

def decodeSigned (n : Nat) : Int :=
  if n%2 = 0 then Int.ofNat (n/2) else -Int.ofNat (n/2+1)

def archiveCoeff (d row x : Nat) : Int := decodeSigned (archiveDigit d row x)

end Brent.Paper2.JetCertificate
