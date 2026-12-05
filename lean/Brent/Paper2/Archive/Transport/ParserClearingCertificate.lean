import Brent.Paper2.Archive.Transport.ParserCore
import Brent.Paper2.Archive.Transport.TransportTextCertificate
import Brent.Paper2.Archive.KernelReflexivity

/-! Clearing validity for every original tensor and coefficient fraction.
All finite checks use the exact line witnesses of the original payload. -/
namespace Brent.Paper2.Archive.ActualTransport.ParserClearingCertificate

def validity (clearing index : Nat) : Bool :=
  valid (parseFraction (TransportLineData.lineList.getD clearing []))
    (parseFraction (TransportLineData.lineList.getD index []))

def block (clearing offset count : Nat) : Bool :=
  (List.range count).all (fun i => validity clearing (offset+i))

private theorem block_add (clearing offset first rest : Nat) :
    block clearing offset (first+rest) =
      (block clearing offset first && block clearing (offset+first) rest) := by
  simp only [block, List.range_add, List.all_append, List.all_map,
    Function.comp_def, Nat.add_assoc]

private theorem block_valid_add (clearing offset first rest : Nat)
    (h : block clearing offset first = true)
    (k : block clearing (offset+first) rest = true) :
    block clearing offset (first+rest) = true := by
  rw [block_add, h, k]
  rfl

set_option maxRecDepth 65536 in
private theorem tensor_block00 : block 979 267 16 = true := by
  kernel_rfl

set_option maxRecDepth 65536 in
private theorem tensor_block01 : block 979 283 16 = true := by
  kernel_rfl

private theorem tensor_prefix01 : block 979 267 32 = true :=
  block_valid_add 979 267 16 16 tensor_block00 tensor_block01

set_option maxRecDepth 65536 in
private theorem tensor_block02 : block 979 299 16 = true := by
  kernel_rfl

private theorem tensor_prefix02 : block 979 267 48 = true :=
  block_valid_add 979 267 32 16 tensor_prefix01 tensor_block02

set_option maxRecDepth 65536 in
private theorem tensor_block03 : block 979 315 16 = true := by
  kernel_rfl

private theorem tensor_prefix03 : block 979 267 64 = true :=
  block_valid_add 979 267 48 16 tensor_prefix02 tensor_block03

set_option maxRecDepth 65536 in
private theorem tensor_block04 : block 979 331 16 = true := by
  kernel_rfl

private theorem tensor_prefix04 : block 979 267 80 = true :=
  block_valid_add 979 267 64 16 tensor_prefix03 tensor_block04

set_option maxRecDepth 65536 in
private theorem tensor_block05 : block 979 347 16 = true := by
  kernel_rfl

private theorem tensor_prefix05 : block 979 267 96 = true :=
  block_valid_add 979 267 80 16 tensor_prefix04 tensor_block05

set_option maxRecDepth 65536 in
private theorem tensor_block06 : block 979 363 16 = true := by
  kernel_rfl

private theorem tensor_prefix06 : block 979 267 112 = true :=
  block_valid_add 979 267 96 16 tensor_prefix05 tensor_block06

set_option maxRecDepth 65536 in
private theorem tensor_block07 : block 979 379 16 = true := by
  kernel_rfl

private theorem tensor_prefix07 : block 979 267 128 = true :=
  block_valid_add 979 267 112 16 tensor_prefix06 tensor_block07

set_option maxRecDepth 65536 in
private theorem tensor_block08 : block 979 395 16 = true := by
  kernel_rfl

private theorem tensor_prefix08 : block 979 267 144 = true :=
  block_valid_add 979 267 128 16 tensor_prefix07 tensor_block08

set_option maxRecDepth 65536 in
private theorem tensor_block09 : block 979 411 16 = true := by
  kernel_rfl

private theorem tensor_prefix09 : block 979 267 160 = true :=
  block_valid_add 979 267 144 16 tensor_prefix08 tensor_block09

set_option maxRecDepth 65536 in
private theorem tensor_block10 : block 979 427 16 = true := by
  kernel_rfl

private theorem tensor_prefix10 : block 979 267 176 = true :=
  block_valid_add 979 267 160 16 tensor_prefix09 tensor_block10

set_option maxRecDepth 65536 in
private theorem tensor_block11 : block 979 443 16 = true := by
  kernel_rfl

private theorem tensor_prefix11 : block 979 267 192 = true :=
  block_valid_add 979 267 176 16 tensor_prefix10 tensor_block11

set_option maxRecDepth 65536 in
private theorem tensor_block12 : block 979 459 16 = true := by
  kernel_rfl

private theorem tensor_prefix12 : block 979 267 208 = true :=
  block_valid_add 979 267 192 16 tensor_prefix11 tensor_block12

set_option maxRecDepth 65536 in
private theorem tensor_block13 : block 979 475 16 = true := by
  kernel_rfl

private theorem tensor_prefix13 : block 979 267 224 = true :=
  block_valid_add 979 267 208 16 tensor_prefix12 tensor_block13

set_option maxRecDepth 65536 in
private theorem tensor_block14 : block 979 491 16 = true := by
  kernel_rfl

private theorem tensor_prefix14 : block 979 267 240 = true :=
  block_valid_add 979 267 224 16 tensor_prefix13 tensor_block14

set_option maxRecDepth 65536 in
private theorem tensor_block15 : block 979 507 16 = true := by
  kernel_rfl

private theorem tensor_prefix15 : block 979 267 256 = true :=
  block_valid_add 979 267 240 16 tensor_prefix14 tensor_block15

set_option maxRecDepth 65536 in
private theorem tensor_block16 : block 979 523 16 = true := by
  kernel_rfl

private theorem tensor_prefix16 : block 979 267 272 = true :=
  block_valid_add 979 267 256 16 tensor_prefix15 tensor_block16

set_option maxRecDepth 65536 in
private theorem tensor_block17 : block 979 539 16 = true := by
  kernel_rfl

private theorem tensor_prefix17 : block 979 267 288 = true :=
  block_valid_add 979 267 272 16 tensor_prefix16 tensor_block17

set_option maxRecDepth 65536 in
private theorem tensor_block18 : block 979 555 16 = true := by
  kernel_rfl

private theorem tensor_prefix18 : block 979 267 304 = true :=
  block_valid_add 979 267 288 16 tensor_prefix17 tensor_block18

set_option maxRecDepth 65536 in
private theorem tensor_block19 : block 979 571 16 = true := by
  kernel_rfl

private theorem tensor_prefix19 : block 979 267 320 = true :=
  block_valid_add 979 267 304 16 tensor_prefix18 tensor_block19

set_option maxRecDepth 65536 in
private theorem tensor_block20 : block 979 587 16 = true := by
  kernel_rfl

private theorem tensor_prefix20 : block 979 267 336 = true :=
  block_valid_add 979 267 320 16 tensor_prefix19 tensor_block20

set_option maxRecDepth 65536 in
private theorem tensor_block21 : block 979 603 16 = true := by
  kernel_rfl

private theorem tensor_prefix21 : block 979 267 352 = true :=
  block_valid_add 979 267 336 16 tensor_prefix20 tensor_block21

set_option maxRecDepth 65536 in
private theorem tensor_block22 : block 979 619 16 = true := by
  kernel_rfl

private theorem tensor_prefix22 : block 979 267 368 = true :=
  block_valid_add 979 267 352 16 tensor_prefix21 tensor_block22

set_option maxRecDepth 65536 in
private theorem tensor_block23 : block 979 635 16 = true := by
  kernel_rfl

private theorem tensor_prefix23 : block 979 267 384 = true :=
  block_valid_add 979 267 368 16 tensor_prefix22 tensor_block23

set_option maxRecDepth 65536 in
private theorem tensor_block24 : block 979 651 16 = true := by
  kernel_rfl

private theorem tensor_prefix24 : block 979 267 400 = true :=
  block_valid_add 979 267 384 16 tensor_prefix23 tensor_block24

set_option maxRecDepth 65536 in
private theorem tensor_block25 : block 979 667 16 = true := by
  kernel_rfl

private theorem tensor_prefix25 : block 979 267 416 = true :=
  block_valid_add 979 267 400 16 tensor_prefix24 tensor_block25

set_option maxRecDepth 65536 in
private theorem tensor_block26 : block 979 683 16 = true := by
  kernel_rfl

private theorem tensor_prefix26 : block 979 267 432 = true :=
  block_valid_add 979 267 416 16 tensor_prefix25 tensor_block26

set_option maxRecDepth 65536 in
private theorem tensor_block27 : block 979 699 16 = true := by
  kernel_rfl

private theorem tensor_prefix27 : block 979 267 448 = true :=
  block_valid_add 979 267 432 16 tensor_prefix26 tensor_block27

set_option maxRecDepth 65536 in
private theorem tensor_block28 : block 979 715 16 = true := by
  kernel_rfl

private theorem tensor_prefix28 : block 979 267 464 = true :=
  block_valid_add 979 267 448 16 tensor_prefix27 tensor_block28

set_option maxRecDepth 65536 in
private theorem tensor_block29 : block 979 731 16 = true := by
  kernel_rfl

private theorem tensor_prefix29 : block 979 267 480 = true :=
  block_valid_add 979 267 464 16 tensor_prefix28 tensor_block29

set_option maxRecDepth 65536 in
private theorem tensor_block30 : block 979 747 16 = true := by
  kernel_rfl

private theorem tensor_prefix30 : block 979 267 496 = true :=
  block_valid_add 979 267 480 16 tensor_prefix29 tensor_block30

set_option maxRecDepth 65536 in
private theorem tensor_block31 : block 979 763 16 = true := by
  kernel_rfl

private theorem tensor_prefix31 : block 979 267 512 = true :=
  block_valid_add 979 267 496 16 tensor_prefix30 tensor_block31

theorem tensor_validity (i : Fin 512) :
    validity 979 (267+i.val) = true :=
  (List.all_eq_true.mp tensor_prefix31) i.val (List.mem_range.mpr i.isLt)

set_option maxRecDepth 65536 in
private theorem coefficient_block00 : block 980 780 16 = true := by
  kernel_rfl

set_option maxRecDepth 65536 in
private theorem coefficient_block01 : block 980 796 16 = true := by
  kernel_rfl

private theorem coefficient_prefix01 : block 980 780 32 = true :=
  block_valid_add 980 780 16 16 coefficient_block00 coefficient_block01

set_option maxRecDepth 65536 in
private theorem coefficient_block02 : block 980 812 16 = true := by
  kernel_rfl

private theorem coefficient_prefix02 : block 980 780 48 = true :=
  block_valid_add 980 780 32 16 coefficient_prefix01 coefficient_block02

set_option maxRecDepth 65536 in
private theorem coefficient_block03 : block 980 828 16 = true := by
  kernel_rfl

private theorem coefficient_prefix03 : block 980 780 64 = true :=
  block_valid_add 980 780 48 16 coefficient_prefix02 coefficient_block03

set_option maxRecDepth 65536 in
private theorem coefficient_block04 : block 980 844 16 = true := by
  kernel_rfl

private theorem coefficient_prefix04 : block 980 780 80 = true :=
  block_valid_add 980 780 64 16 coefficient_prefix03 coefficient_block04

set_option maxRecDepth 65536 in
private theorem coefficient_block05 : block 980 860 16 = true := by
  kernel_rfl

private theorem coefficient_prefix05 : block 980 780 96 = true :=
  block_valid_add 980 780 80 16 coefficient_prefix04 coefficient_block05

set_option maxRecDepth 65536 in
private theorem coefficient_block06 : block 980 876 16 = true := by
  kernel_rfl

private theorem coefficient_prefix06 : block 980 780 112 = true :=
  block_valid_add 980 780 96 16 coefficient_prefix05 coefficient_block06

set_option maxRecDepth 65536 in
private theorem coefficient_block07 : block 980 892 16 = true := by
  kernel_rfl

private theorem coefficient_prefix07 : block 980 780 128 = true :=
  block_valid_add 980 780 112 16 coefficient_prefix06 coefficient_block07

set_option maxRecDepth 65536 in
private theorem coefficient_block08 : block 980 908 16 = true := by
  kernel_rfl

private theorem coefficient_prefix08 : block 980 780 144 = true :=
  block_valid_add 980 780 128 16 coefficient_prefix07 coefficient_block08

set_option maxRecDepth 65536 in
private theorem coefficient_block09 : block 980 924 16 = true := by
  kernel_rfl

private theorem coefficient_prefix09 : block 980 780 160 = true :=
  block_valid_add 980 780 144 16 coefficient_prefix08 coefficient_block09

set_option maxRecDepth 65536 in
private theorem coefficient_block10 : block 980 940 16 = true := by
  kernel_rfl

private theorem coefficient_prefix10 : block 980 780 176 = true :=
  block_valid_add 980 780 160 16 coefficient_prefix09 coefficient_block10

set_option maxRecDepth 65536 in
private theorem coefficient_block11 : block 980 956 16 = true := by
  kernel_rfl

private theorem coefficient_prefix11 : block 980 780 192 = true :=
  block_valid_add 980 780 176 16 coefficient_prefix10 coefficient_block11

set_option maxRecDepth 65536 in
private theorem coefficient_block12 : block 980 972 6 = true := by
  kernel_rfl

private theorem coefficient_prefix12 : block 980 780 198 = true :=
  block_valid_add 980 780 192 6 coefficient_prefix11 coefficient_block12

theorem coefficient_validity (i : Fin 198) :
    validity 980 (780+i.val) = true :=
  (List.all_eq_true.mp coefficient_prefix12) i.val (List.mem_range.mpr i.isLt)

private theorem array_getD {α : Type} (xs : List α) (i : Nat) (fallback : α) :
    xs.toArray.getD i fallback = xs.getD i fallback := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

private theorem ofFn_getD {α : Type} {n : Nat} (f : Fin n → α)
    (i : Fin n) (fallback : α) :
    (Array.ofFn f).getD i.val fallback = f i := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]

private theorem lines_getD (i : Nat) :
    lines.getD i [] = TransportLineData.lineList.getD i [] :=
  (congrArg (fun a : Array (List Nat) => a.getD i [])
    TransportTextCertificate.lines_eq).trans
      (array_getD TransportLineData.lineList i [])

private theorem valid_reindex (clearing index : Nat) :
    valid (parseFraction (lines.getD clearing []))
      (parseFraction (lines.getD index [])) = validity clearing index :=
  (congrArg (fun xs : List Nat =>
    valid (parseFraction xs) (parseFraction (lines.getD index [])))
    (lines_getD clearing)).trans
    (congrArg (fun xs : List Nat =>
      valid (parseFraction (TransportLineData.lineList.getD clearing []))
        (parseFraction xs)) (lines_getD index))

theorem tensor_clearing_valid (i : Fin 512) :
    valid scaleFraction (tensorFractions.getD i.val ⟨0,[],[]⟩) = true :=
  (congrArg (valid scaleFraction)
    (ofFn_getD (fun j : Fin 512 => parseFraction (lines.getD (267+j.val) []))
      i ⟨0,[],[]⟩)).trans
    ((valid_reindex 979 (267+i.val)).trans (tensor_validity i))

theorem coefficient_clearing_valid (i : Fin 198) :
    valid clearFraction (coeffFractions.getD i.val ⟨0,[],[]⟩) = true :=
  (congrArg (valid clearFraction)
    (ofFn_getD (fun j : Fin 198 => parseFraction (lines.getD (780+j.val) []))
      i ⟨0,[],[]⟩)).trans
    ((valid_reindex 980 (780+i.val)).trans (coefficient_validity i))

end Brent.Paper2.Archive.ActualTransport.ParserClearingCertificate
