import Brent.Paper2.Archive.Transport.TransportLineProperties
import Brent.Paper2.Archive.KernelReflexivity

/-! Exact count of the monomial tokens in the original 266 dictionary lines.
The later rational parser maps these tokens without changing their count. -/
namespace Brent.Paper2.Archive.ActualTransport.TransportTokenCertificate

def tokenCount (xs : List Nat) : Nat :=
  ((split 46 xs).filter (fun s => !s.isEmpty)).length

def prefixCount (n : Nat) : Nat :=
  ((TransportLineData.lineList.take n).map tokenCount).sum

def blockCount (start count : Nat) : Nat :=
  (((TransportLineData.lineList.drop start).take count).map tokenCount).sum

private theorem prefix_add (first rest : Nat) :
    prefixCount (first + rest) = prefixCount first + blockCount first rest := by
  unfold prefixCount blockCount
  rw [List.take_add, List.map_append, List.sum_append]

private theorem advance (first rest a b : Nat)
    (h : prefixCount first = a) (k : blockCount first rest = b) :
    prefixCount (first + rest) = a + b :=
  (prefix_add first rest).trans
    ((congrArg (fun x => x + blockCount first rest) h).trans
      (congrArg (fun y => a + y) k))

private theorem count000 : prefixCount 0 = 0 := rfl

set_option maxRecDepth 65536 in
private theorem block00 : blockCount 0 16 = 109 := by
  kernel_rfl

private theorem count016 : prefixCount 16 = 109 :=
  advance 0 16 0 109 count000 block00

set_option maxRecDepth 65536 in
private theorem block01 : blockCount 16 16 = 312 := by
  kernel_rfl

private theorem count032 : prefixCount 32 = 421 :=
  advance 16 16 109 312 count016 block01

set_option maxRecDepth 65536 in
private theorem block02 : blockCount 32 16 = 265 := by
  kernel_rfl

private theorem count048 : prefixCount 48 = 686 :=
  advance 32 16 421 265 count032 block02

set_option maxRecDepth 65536 in
private theorem block03 : blockCount 48 16 = 181 := by
  kernel_rfl

private theorem count064 : prefixCount 64 = 867 :=
  advance 48 16 686 181 count048 block03

set_option maxRecDepth 65536 in
private theorem block04 : blockCount 64 16 = 233 := by
  kernel_rfl

private theorem count080 : prefixCount 80 = 1100 :=
  advance 64 16 867 233 count064 block04

set_option maxRecDepth 65536 in
private theorem block05 : blockCount 80 16 = 316 := by
  kernel_rfl

private theorem count096 : prefixCount 96 = 1416 :=
  advance 80 16 1100 316 count080 block05

set_option maxRecDepth 65536 in
private theorem block06 : blockCount 96 16 = 425 := by
  kernel_rfl

private theorem count112 : prefixCount 112 = 1841 :=
  advance 96 16 1416 425 count096 block06

set_option maxRecDepth 65536 in
private theorem block07 : blockCount 112 16 = 439 := by
  kernel_rfl

private theorem count128 : prefixCount 128 = 2280 :=
  advance 112 16 1841 439 count112 block07

set_option maxRecDepth 65536 in
private theorem block08 : blockCount 128 16 = 313 := by
  kernel_rfl

private theorem count144 : prefixCount 144 = 2593 :=
  advance 128 16 2280 313 count128 block08

set_option maxRecDepth 65536 in
private theorem block09 : blockCount 144 16 = 379 := by
  kernel_rfl

private theorem count160 : prefixCount 160 = 2972 :=
  advance 144 16 2593 379 count144 block09

set_option maxRecDepth 65536 in
private theorem block10 : blockCount 160 16 = 432 := by
  kernel_rfl

private theorem count176 : prefixCount 176 = 3404 :=
  advance 160 16 2972 432 count160 block10

set_option maxRecDepth 65536 in
private theorem block11 : blockCount 176 16 = 340 := by
  kernel_rfl

private theorem count192 : prefixCount 192 = 3744 :=
  advance 176 16 3404 340 count176 block11

set_option maxRecDepth 65536 in
private theorem block12 : blockCount 192 16 = 237 := by
  kernel_rfl

private theorem count208 : prefixCount 208 = 3981 :=
  advance 192 16 3744 237 count192 block12

set_option maxRecDepth 65536 in
private theorem block13 : blockCount 208 16 = 317 := by
  kernel_rfl

private theorem count224 : prefixCount 224 = 4298 :=
  advance 208 16 3981 317 count208 block13

set_option maxRecDepth 65536 in
private theorem block14 : blockCount 224 16 = 163 := by
  kernel_rfl

private theorem count240 : prefixCount 240 = 4461 :=
  advance 224 16 4298 163 count224 block14

set_option maxRecDepth 65536 in
private theorem block15 : blockCount 240 16 = 160 := by
  kernel_rfl

private theorem count256 : prefixCount 256 = 4621 :=
  advance 240 16 4461 160 count240 block15

set_option maxRecDepth 65536 in
private theorem block16 : blockCount 256 10 = 135 := by
  kernel_rfl

private theorem count266 : prefixCount 266 = 4756 :=
  advance 256 10 4621 135 count256 block16

theorem polynomial_token_count : prefixCount 266 = 4756 := count266

end Brent.Paper2.Archive.ActualTransport.TransportTokenCertificate
