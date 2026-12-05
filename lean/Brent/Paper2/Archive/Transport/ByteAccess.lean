import Brent.Paper2.Archive.Transport.ByteCertificate

/-! Random access to the exact original compressed bytes through their eight
small certified blocks. The equality includes every out-of-range index. -/
namespace Brent.Paper2.Archive.ActualTransport.ByteCertificate

private theorem getD_append (xs ys : List Nat) (i : Nat) :
    (xs ++ ys).getD i 0 =
      if i < xs.length then xs.getD i 0 else ys.getD (i - xs.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

set_option maxRecDepth 16384 in
private theorem bytes0_length : bytes0.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes1_length : bytes1.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes2_length : bytes2.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes3_length : bytes3.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes4_length : bytes4.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes5_length : bytes5.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes6_length : bytes6.length = 1536 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem bytes7_length : bytes7.length = 1511 := by
  decide +kernel

theorem decodedBytes_size : decodedBytes.size = 12263 := by
  change decodedList.toArray.size = 12263
  simp only [List.size_toArray, decodedList, List.length_append,
    bytes0_length, bytes1_length, bytes2_length, bytes3_length,
    bytes4_length, bytes5_length, bytes6_length, bytes7_length, Nat.reduceAdd]

def blockRead (i : Nat) : Nat :=
  if i < 10752 then
    if i < 9216 then
      if i < 7680 then
        if i < 6144 then
          if i < 4608 then
            if i < 3072 then
              if i < 1536 then bytes0.getD i 0
              else bytes1.getD (i - 1536) 0
            else bytes2.getD (i - 3072) 0
          else bytes3.getD (i - 4608) 0
        else bytes4.getD (i - 6144) 0
      else bytes5.getD (i - 7680) 0
    else bytes6.getD (i - 9216) 0
  else bytes7.getD (i - 10752) 0

theorem decodedBytes_getD (i : Nat) : decodedBytes.getD i 0 = blockRead i := by
  change decodedList.toArray.getD i 0 = _
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
  simp only [decodedList, getD_append, List.length_append,
    bytes0_length, bytes1_length, bytes2_length, bytes3_length,
    bytes4_length, bytes5_length, bytes6_length, Nat.reduceAdd, blockRead]

end Brent.Paper2.Archive.ActualTransport.ByteCertificate
