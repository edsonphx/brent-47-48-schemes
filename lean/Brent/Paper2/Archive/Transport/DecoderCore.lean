import Init
import Brent.Paper2.Archive.Transport.Packed0
import Brent.Paper2.Archive.Transport.Packed1
import Brent.Paper2.Archive.Transport.Packed2
import Brent.Paper2.Archive.Transport.Packed3
import Brent.Paper2.Archive.Transport.Packed4
import Brent.Paper2.Archive.Transport.Packed5
import Brent.Paper2.Archive.Transport.Packed6
import Brent.Paper2.Archive.Transport.Packed7

/-! The original packed payload, base64 digit map, and byte decoder for the
transport archive. These definitions are unchanged from `Transport.Decode`;
separating them permits independent kernel checks of evaluation certificates. -/

namespace Brent.Paper2.Archive.ActualTransport

def payload : String :=
  packed0 ++ packed1 ++ packed2 ++ packed3 ++ packed4 ++ packed5 ++ packed6 ++ packed7

def digit64 (c : Nat) : Nat :=
  if 65≤c ∧ c≤90 then c-65
  else if 97≤c ∧ c≤122 then c-97+26
  else if 48≤c ∧ c≤57 then c-48+52
  else if c=43 then 62 else 63

def decode64 (s : String) : Array Nat := Id.run do
  let mut a : Array Nat := #[]
  let mut x := 0
  let mut n := 0
  for c in s.toList do
    if c != '=' then
      x := 64*x+digit64 c.toNat
      n := n+6
      if n≥8 then
        n := n-8
        a := a.push (x / 2^n)
        x := x % 2^n
  return a

end Brent.Paper2.Archive.ActualTransport
