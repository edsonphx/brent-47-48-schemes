import Brent.Paper2.Archive.Transport.DecoderCore

/-! The original bounded LZ decompressor and raw byte stream of the transport
archive, retained verbatim for independent evaluation certificates. -/

namespace Brent.Paper2.Archive.ActualTransport

def decompress (a : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut i := 0
  for _ in List.range a.size do
    if i≥a.size then break
    let tag := a.getD i 0
    i := i+1
    if tag<128 then
      for _ in List.range tag do
        out := out.push (a.getD i 0)
        i := i+1
    else
      let d := 256*a.getD i 0+a.getD (i+1) 0
      i := i+2
      for _ in List.range (tag-128+4) do
        out := out.push (out.getD (out.size-d) 0)
  return out

def raw : Array Nat := decompress (decode64 payload)

end Brent.Paper2.Archive.ActualTransport
