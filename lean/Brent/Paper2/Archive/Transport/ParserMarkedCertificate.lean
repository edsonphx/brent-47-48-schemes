import Brent.Paper2.Archive.Transport.ParserMarkEvaluation
import Brent.Paper2.Archive.KernelReflexivity

/-! Exact marked values of the original factored transport archive. -/
namespace Brent.Paper2.Archive.ActualTransport.ParserMarkedCertificate
open SparseRat TransportCheck ParserMarkEvaluation

def sourceFraction (i : Nat) : Factored :=
  parseFraction (TransportLineData.lineList.getD i [])

def numeratorMark (i : Nat) : Rat :=
  (sourceFraction i).scalar * ((sourceFraction i).numerator.map sourceMark).prod

def denominatorMark (i : Nat) : Rat :=
  ((sourceFraction i).denominator.map sourceMark).prod

private theorem numerator_mark (i : Nat) :
    mark (numerator (sourceFraction i)) = numeratorMark i :=
  mark_expand _ _

private theorem denominator_mark (i : Nat) :
    mark (denominatorPoly (sourceFraction i)) = denominatorMark i :=
  (mark_expand 1 _).trans (one_mul _)

set_option maxRecDepth 65536 in
private theorem scale_value : numeratorMark 979 = 1 := by
  kernel_rfl

set_option maxRecDepth 65536 in
private theorem commonDen_value : numeratorMark 980 = -8 := by
  kernel_rfl

theorem scale_mark : mark (numerator scaleFraction) = 1 :=
  (congrArg (fun x : Factored => mark (numerator x)) scaleFraction_source).trans
    ((numerator_mark 979).trans scale_value)

theorem commonDen_mark : mark (numerator clearFraction) = -8 :=
  (congrArg (fun x : Factored => mark (numerator x)) clearFraction_source).trans
    ((numerator_mark 980).trans commonDen_value)

def block (offset count : Nat) : Bool :=
  (List.range count).all (fun i => decide (denominatorMark (offset+i) ≠ 0))

private theorem block_add (offset first rest : Nat) :
    block offset (first+rest) = (block offset first && block (offset+first) rest) := by
  simp only [block, List.range_add, List.all_append, List.all_map,
    Function.comp_def, Nat.add_assoc]

private theorem block_valid_add (offset first rest : Nat)
    (h : block offset first = true) (k : block (offset+first) rest = true) :
    block offset (first+rest) = true := by
  rw [block_add, h, k]
  rfl

set_option maxRecDepth 65536 in
private theorem tensor_block00 : block 267 16 = true := by
  kernel_rfl

set_option maxRecDepth 65536 in
private theorem tensor_block01 : block 283 16 = true := by
  kernel_rfl

private theorem tensor_prefix01 : block 267 32 = true :=
  block_valid_add 267 16 16 tensor_block00 tensor_block01

set_option maxRecDepth 65536 in
private theorem tensor_block02 : block 299 16 = true := by
  kernel_rfl

private theorem tensor_prefix02 : block 267 48 = true :=
  block_valid_add 267 32 16 tensor_prefix01 tensor_block02

set_option maxRecDepth 65536 in
private theorem tensor_block03 : block 315 16 = true := by
  kernel_rfl

private theorem tensor_prefix03 : block 267 64 = true :=
  block_valid_add 267 48 16 tensor_prefix02 tensor_block03

set_option maxRecDepth 65536 in
private theorem tensor_block04 : block 331 16 = true := by
  kernel_rfl

private theorem tensor_prefix04 : block 267 80 = true :=
  block_valid_add 267 64 16 tensor_prefix03 tensor_block04

set_option maxRecDepth 65536 in
private theorem tensor_block05 : block 347 16 = true := by
  kernel_rfl

private theorem tensor_prefix05 : block 267 96 = true :=
  block_valid_add 267 80 16 tensor_prefix04 tensor_block05

set_option maxRecDepth 65536 in
private theorem tensor_block06 : block 363 16 = true := by
  kernel_rfl

private theorem tensor_prefix06 : block 267 112 = true :=
  block_valid_add 267 96 16 tensor_prefix05 tensor_block06

set_option maxRecDepth 65536 in
private theorem tensor_block07 : block 379 16 = true := by
  kernel_rfl

private theorem tensor_prefix07 : block 267 128 = true :=
  block_valid_add 267 112 16 tensor_prefix06 tensor_block07

set_option maxRecDepth 65536 in
private theorem tensor_block08 : block 395 16 = true := by
  kernel_rfl

private theorem tensor_prefix08 : block 267 144 = true :=
  block_valid_add 267 128 16 tensor_prefix07 tensor_block08

set_option maxRecDepth 65536 in
private theorem tensor_block09 : block 411 16 = true := by
  kernel_rfl

private theorem tensor_prefix09 : block 267 160 = true :=
  block_valid_add 267 144 16 tensor_prefix08 tensor_block09

set_option maxRecDepth 65536 in
private theorem tensor_block10 : block 427 16 = true := by
  kernel_rfl

private theorem tensor_prefix10 : block 267 176 = true :=
  block_valid_add 267 160 16 tensor_prefix09 tensor_block10

set_option maxRecDepth 65536 in
private theorem tensor_block11 : block 443 16 = true := by
  kernel_rfl

private theorem tensor_prefix11 : block 267 192 = true :=
  block_valid_add 267 176 16 tensor_prefix10 tensor_block11

set_option maxRecDepth 65536 in
private theorem tensor_block12 : block 459 16 = true := by
  kernel_rfl

private theorem tensor_prefix12 : block 267 208 = true :=
  block_valid_add 267 192 16 tensor_prefix11 tensor_block12

set_option maxRecDepth 65536 in
private theorem tensor_block13 : block 475 16 = true := by
  kernel_rfl

private theorem tensor_prefix13 : block 267 224 = true :=
  block_valid_add 267 208 16 tensor_prefix12 tensor_block13

set_option maxRecDepth 65536 in
private theorem tensor_block14 : block 491 16 = true := by
  kernel_rfl

private theorem tensor_prefix14 : block 267 240 = true :=
  block_valid_add 267 224 16 tensor_prefix13 tensor_block14

set_option maxRecDepth 65536 in
private theorem tensor_block15 : block 507 16 = true := by
  kernel_rfl

private theorem tensor_prefix15 : block 267 256 = true :=
  block_valid_add 267 240 16 tensor_prefix14 tensor_block15

set_option maxRecDepth 65536 in
private theorem tensor_block16 : block 523 16 = true := by
  kernel_rfl

private theorem tensor_prefix16 : block 267 272 = true :=
  block_valid_add 267 256 16 tensor_prefix15 tensor_block16

set_option maxRecDepth 65536 in
private theorem tensor_block17 : block 539 16 = true := by
  kernel_rfl

private theorem tensor_prefix17 : block 267 288 = true :=
  block_valid_add 267 272 16 tensor_prefix16 tensor_block17

set_option maxRecDepth 65536 in
private theorem tensor_block18 : block 555 16 = true := by
  kernel_rfl

private theorem tensor_prefix18 : block 267 304 = true :=
  block_valid_add 267 288 16 tensor_prefix17 tensor_block18

set_option maxRecDepth 65536 in
private theorem tensor_block19 : block 571 16 = true := by
  kernel_rfl

private theorem tensor_prefix19 : block 267 320 = true :=
  block_valid_add 267 304 16 tensor_prefix18 tensor_block19

set_option maxRecDepth 65536 in
private theorem tensor_block20 : block 587 16 = true := by
  kernel_rfl

private theorem tensor_prefix20 : block 267 336 = true :=
  block_valid_add 267 320 16 tensor_prefix19 tensor_block20

set_option maxRecDepth 65536 in
private theorem tensor_block21 : block 603 16 = true := by
  kernel_rfl

private theorem tensor_prefix21 : block 267 352 = true :=
  block_valid_add 267 336 16 tensor_prefix20 tensor_block21

set_option maxRecDepth 65536 in
private theorem tensor_block22 : block 619 16 = true := by
  kernel_rfl

private theorem tensor_prefix22 : block 267 368 = true :=
  block_valid_add 267 352 16 tensor_prefix21 tensor_block22

set_option maxRecDepth 65536 in
private theorem tensor_block23 : block 635 16 = true := by
  kernel_rfl

private theorem tensor_prefix23 : block 267 384 = true :=
  block_valid_add 267 368 16 tensor_prefix22 tensor_block23

set_option maxRecDepth 65536 in
private theorem tensor_block24 : block 651 16 = true := by
  kernel_rfl

private theorem tensor_prefix24 : block 267 400 = true :=
  block_valid_add 267 384 16 tensor_prefix23 tensor_block24

set_option maxRecDepth 65536 in
private theorem tensor_block25 : block 667 16 = true := by
  kernel_rfl

private theorem tensor_prefix25 : block 267 416 = true :=
  block_valid_add 267 400 16 tensor_prefix24 tensor_block25

set_option maxRecDepth 65536 in
private theorem tensor_block26 : block 683 16 = true := by
  kernel_rfl

private theorem tensor_prefix26 : block 267 432 = true :=
  block_valid_add 267 416 16 tensor_prefix25 tensor_block26

set_option maxRecDepth 65536 in
private theorem tensor_block27 : block 699 16 = true := by
  kernel_rfl

private theorem tensor_prefix27 : block 267 448 = true :=
  block_valid_add 267 432 16 tensor_prefix26 tensor_block27

set_option maxRecDepth 65536 in
private theorem tensor_block28 : block 715 16 = true := by
  kernel_rfl

private theorem tensor_prefix28 : block 267 464 = true :=
  block_valid_add 267 448 16 tensor_prefix27 tensor_block28

set_option maxRecDepth 65536 in
private theorem tensor_block29 : block 731 16 = true := by
  kernel_rfl

private theorem tensor_prefix29 : block 267 480 = true :=
  block_valid_add 267 464 16 tensor_prefix28 tensor_block29

set_option maxRecDepth 65536 in
private theorem tensor_block30 : block 747 16 = true := by
  kernel_rfl

private theorem tensor_prefix30 : block 267 496 = true :=
  block_valid_add 267 480 16 tensor_prefix29 tensor_block30

set_option maxRecDepth 65536 in
private theorem tensor_block31 : block 763 16 = true := by
  kernel_rfl

private theorem tensor_prefix31 : block 267 512 = true :=
  block_valid_add 267 496 16 tensor_prefix30 tensor_block31

theorem tensor_source_nonzero (i : Fin 512) :
    denominatorMark (267+i.val) ≠ 0 :=
  of_decide_eq_true ((List.all_eq_true.mp tensor_prefix31) i.val (List.mem_range.mpr i.isLt))

set_option maxRecDepth 65536 in
private theorem coefficient_block00 : block 780 16 = true := by
  kernel_rfl

set_option maxRecDepth 65536 in
private theorem coefficient_block01 : block 796 16 = true := by
  kernel_rfl

private theorem coefficient_prefix01 : block 780 32 = true :=
  block_valid_add 780 16 16 coefficient_block00 coefficient_block01

set_option maxRecDepth 65536 in
private theorem coefficient_block02 : block 812 16 = true := by
  kernel_rfl

private theorem coefficient_prefix02 : block 780 48 = true :=
  block_valid_add 780 32 16 coefficient_prefix01 coefficient_block02

set_option maxRecDepth 65536 in
private theorem coefficient_block03 : block 828 16 = true := by
  kernel_rfl

private theorem coefficient_prefix03 : block 780 64 = true :=
  block_valid_add 780 48 16 coefficient_prefix02 coefficient_block03

set_option maxRecDepth 65536 in
private theorem coefficient_block04 : block 844 16 = true := by
  kernel_rfl

private theorem coefficient_prefix04 : block 780 80 = true :=
  block_valid_add 780 64 16 coefficient_prefix03 coefficient_block04

set_option maxRecDepth 65536 in
private theorem coefficient_block05 : block 860 16 = true := by
  kernel_rfl

private theorem coefficient_prefix05 : block 780 96 = true :=
  block_valid_add 780 80 16 coefficient_prefix04 coefficient_block05

set_option maxRecDepth 65536 in
private theorem coefficient_block06 : block 876 16 = true := by
  kernel_rfl

private theorem coefficient_prefix06 : block 780 112 = true :=
  block_valid_add 780 96 16 coefficient_prefix05 coefficient_block06

set_option maxRecDepth 65536 in
private theorem coefficient_block07 : block 892 16 = true := by
  kernel_rfl

private theorem coefficient_prefix07 : block 780 128 = true :=
  block_valid_add 780 112 16 coefficient_prefix06 coefficient_block07

set_option maxRecDepth 65536 in
private theorem coefficient_block08 : block 908 16 = true := by
  kernel_rfl

private theorem coefficient_prefix08 : block 780 144 = true :=
  block_valid_add 780 128 16 coefficient_prefix07 coefficient_block08

set_option maxRecDepth 65536 in
private theorem coefficient_block09 : block 924 16 = true := by
  kernel_rfl

private theorem coefficient_prefix09 : block 780 160 = true :=
  block_valid_add 780 144 16 coefficient_prefix08 coefficient_block09

set_option maxRecDepth 65536 in
private theorem coefficient_block10 : block 940 16 = true := by
  kernel_rfl

private theorem coefficient_prefix10 : block 780 176 = true :=
  block_valid_add 780 160 16 coefficient_prefix09 coefficient_block10

set_option maxRecDepth 65536 in
private theorem coefficient_block11 : block 956 16 = true := by
  kernel_rfl

private theorem coefficient_prefix11 : block 780 192 = true :=
  block_valid_add 780 176 16 coefficient_prefix10 coefficient_block11

set_option maxRecDepth 65536 in
private theorem coefficient_block12 : block 972 6 = true := by
  kernel_rfl

private theorem coefficient_prefix12 : block 780 198 = true :=
  block_valid_add 780 192 6 coefficient_prefix11 coefficient_block12

theorem coefficient_source_nonzero (i : Fin 198) :
    denominatorMark (780+i.val) ≠ 0 :=
  of_decide_eq_true ((List.all_eq_true.mp coefficient_prefix12) i.val (List.mem_range.mpr i.isLt))

theorem tensor_den_mark (i : Fin 512) :
    mark (denominatorPoly (tensorFractions.getD i.val ⟨0,[],[]⟩)) ≠ 0 := by
  have h := (congrArg (fun x : Factored => mark (denominatorPoly x))
    (tensorFraction_source i)).trans (denominator_mark (267+i.val))
  exact fun hz => tensor_source_nonzero i (h.symm.trans hz)

theorem coefficient_den_mark (i : Fin 198) :
    mark (denominatorPoly (coeffFractions.getD i.val ⟨0,[],[]⟩)) ≠ 0 := by
  have h := (congrArg (fun x : Factored => mark (denominatorPoly x))
    (coefficientFraction_source i)).trans (denominator_mark (780+i.val))
  exact fun hz => coefficient_source_nonzero i (h.symm.trans hz)

end Brent.Paper2.Archive.ActualTransport.ParserMarkedCertificate
