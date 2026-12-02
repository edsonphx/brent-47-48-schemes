import Brent.Paper2.Archive.Transport.ParserCore
import Brent.Paper2.Archive.Transport.TransportTextCertificate

/-! Evaluate the original normalized polynomial products at the marked point
without expanding the products. The sparse-polynomial operations are unchanged. -/
namespace Brent.Paper2.Archive.ActualTransport.ParserMarkEvaluation
open SparseRat TransportCheck

theorem mark_normal (p : Poly) : mark (normal p) = mark p := by
  rw [← eval_mark (normal p), ← eval_mark p]
  simp only [normal, denote_collapse, denote_sortTerms]

theorem mark_mul (p q : Poly) : mark (mul p q) = mark p * mark q := by
  rw [← eval_mark (mul p q), denote_mul, map_mul, eval_mark, eval_mark]

private theorem mark_fold (d : Array Poly) (factors : List Nat) (p : Poly) :
    mark (factors.foldl (fun p i => normal (mul p (d.getD i []))) p) =
      mark p * (factors.map (fun i => mark (d.getD i []))).prod := by
  induction factors generalizing p with
  | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
  | cons i rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, mark_normal, mark_mul, mul_assoc]

private theorem array_getD {α : Type} (xs : List α) (i : Nat) (fallback : α) :
    xs.toArray.getD i fallback = xs.getD i fallback := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

private theorem ofFn_getD_nat {α : Type} {n : Nat} (f : Fin n → α)
    (i : Nat) (fallback : α) :
    (Array.ofFn f).getD i fallback = if h : i < n then f ⟨i,h⟩ else fallback := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem lines_getD (i : Nat) :
    lines.getD i [] = TransportLineData.lineList.getD i [] :=
  (congrArg (fun a : Array (List Nat) => a.getD i [])
    TransportTextCertificate.lines_eq).trans
      (array_getD TransportLineData.lineList i [])

-- Evaluate each of the 266 original dictionary polynomials at the
-- all-one mark once. The decoded polynomial data and parser are unchanged.
private def sourceMarkTable : Array Rat :=
  #[-1,-1,1,0,1,-1,1,-1,0,1,0,1,0,1,-1,1,
    2,0,-1,1,0,2,2,2,1,1,2,-2,0,0,-1,2,
    1,2,3,4,2,0,2,1,1,0,-1,0,1,1,-1,0,
    -1,2,-2,1,-1,1,-1,-1,-2,0,-2,-1,0,-1,0,2,
    1,0,-2,-1,1,0,0,2,2,2,-2,-1,-2,2,1,2,
    2,0,0,-2,1,-2,-2,2,0,-1,1,0,-1,2,1,-1,
    1,1,2,1,1,-1,0,0,0,1,0,0,1,2,-2,1,
    -1,0,-2,1,0,1,2,2,1,1,2,-2,0,-18,-8,-9,
    -2,8,-6,-8,-7,-24,-2,-2,-4,0,-11,-7,7,1,0,1,
    1,-6,-23,-6,2,2,1,1,4,-6,21,-7,-2,0,-21,-6,
    -1,0,-7,-2,-1,-1,13,-2,0,4,-8,2,0,0,-21,-2,
    1,7,7,-1,-8,-2,-1,-2,-6,5,0,-7,2,-1,-1,-5,
    -1,-7,0,-7,11,-1,-1,-2,-7,1,1,-1,-7,-6,2,-1,
    -6,0,4,0,1,-2,-7,7,11,-1,1,-6,5,-2,1,2,
    -2,-1,0,0,1,0,-3,-2,-1,-1,-3,-4,2,-1,-3,-4,
    0,2,0,-2,-4,0,0,0,1,-3,-2,1,1,-1,0,1,
    -1,-1,0,-2,0,0,0,-8,0,0]

private def markBlock (offset count : Nat) : Bool :=
  (List.range count).all (fun i =>
    decide (mark (parsePoly (TransportLineData.lineList.getD (offset+i) [])) =
      sourceMarkTable.getD (offset+i) 0))

private theorem mark_block_add (offset first rest : Nat) :
    markBlock offset (first+rest) =
      (markBlock offset first && markBlock (offset+first) rest) := by
  simp only [markBlock, List.range_add, List.all_append, List.all_map,
    Function.comp_def, Nat.add_assoc]

private theorem mark_block_valid_add (offset first rest : Nat)
    (h : markBlock offset first = true)
    (k : markBlock (offset+first) rest = true) :
    markBlock offset (first+rest) = true := by
  rw [mark_block_add, h, k]
  rfl

set_option maxRecDepth 65536 in
private theorem source_mark_block00 : markBlock 0 16 = true := by
  kernel_rfl

set_option maxRecDepth 65536 in
private theorem source_mark_block01 : markBlock 16 16 = true := by
  kernel_rfl

private theorem source_mark_prefix01 : markBlock 0 32 = true :=
  mark_block_valid_add 0 16 16 source_mark_block00 source_mark_block01

set_option maxRecDepth 65536 in
private theorem source_mark_block02 : markBlock 32 16 = true := by
  kernel_rfl

private theorem source_mark_prefix02 : markBlock 0 48 = true :=
  mark_block_valid_add 0 32 16 source_mark_prefix01 source_mark_block02

set_option maxRecDepth 65536 in
private theorem source_mark_block03 : markBlock 48 16 = true := by
  kernel_rfl

private theorem source_mark_prefix03 : markBlock 0 64 = true :=
  mark_block_valid_add 0 48 16 source_mark_prefix02 source_mark_block03

set_option maxRecDepth 65536 in
private theorem source_mark_block04 : markBlock 64 16 = true := by
  kernel_rfl

private theorem source_mark_prefix04 : markBlock 0 80 = true :=
  mark_block_valid_add 0 64 16 source_mark_prefix03 source_mark_block04

set_option maxRecDepth 65536 in
private theorem source_mark_block05 : markBlock 80 16 = true := by
  kernel_rfl

private theorem source_mark_prefix05 : markBlock 0 96 = true :=
  mark_block_valid_add 0 80 16 source_mark_prefix04 source_mark_block05

set_option maxRecDepth 65536 in
private theorem source_mark_block06 : markBlock 96 16 = true := by
  kernel_rfl

private theorem source_mark_prefix06 : markBlock 0 112 = true :=
  mark_block_valid_add 0 96 16 source_mark_prefix05 source_mark_block06

set_option maxRecDepth 65536 in
private theorem source_mark_block07 : markBlock 112 16 = true := by
  kernel_rfl

private theorem source_mark_prefix07 : markBlock 0 128 = true :=
  mark_block_valid_add 0 112 16 source_mark_prefix06 source_mark_block07

set_option maxRecDepth 65536 in
private theorem source_mark_block08 : markBlock 128 16 = true := by
  kernel_rfl

private theorem source_mark_prefix08 : markBlock 0 144 = true :=
  mark_block_valid_add 0 128 16 source_mark_prefix07 source_mark_block08

set_option maxRecDepth 65536 in
private theorem source_mark_block09 : markBlock 144 16 = true := by
  kernel_rfl

private theorem source_mark_prefix09 : markBlock 0 160 = true :=
  mark_block_valid_add 0 144 16 source_mark_prefix08 source_mark_block09

set_option maxRecDepth 65536 in
private theorem source_mark_block10 : markBlock 160 16 = true := by
  kernel_rfl

private theorem source_mark_prefix10 : markBlock 0 176 = true :=
  mark_block_valid_add 0 160 16 source_mark_prefix09 source_mark_block10

set_option maxRecDepth 65536 in
private theorem source_mark_block11 : markBlock 176 16 = true := by
  kernel_rfl

private theorem source_mark_prefix11 : markBlock 0 192 = true :=
  mark_block_valid_add 0 176 16 source_mark_prefix10 source_mark_block11

set_option maxRecDepth 65536 in
private theorem source_mark_block12 : markBlock 192 16 = true := by
  kernel_rfl

private theorem source_mark_prefix12 : markBlock 0 208 = true :=
  mark_block_valid_add 0 192 16 source_mark_prefix11 source_mark_block12

set_option maxRecDepth 65536 in
private theorem source_mark_block13 : markBlock 208 16 = true := by
  kernel_rfl

private theorem source_mark_prefix13 : markBlock 0 224 = true :=
  mark_block_valid_add 0 208 16 source_mark_prefix12 source_mark_block13

set_option maxRecDepth 65536 in
private theorem source_mark_block14 : markBlock 224 16 = true := by
  kernel_rfl

private theorem source_mark_prefix14 : markBlock 0 240 = true :=
  mark_block_valid_add 0 224 16 source_mark_prefix13 source_mark_block14

set_option maxRecDepth 65536 in
private theorem source_mark_block15 : markBlock 240 16 = true := by
  kernel_rfl

private theorem source_mark_prefix15 : markBlock 0 256 = true :=
  mark_block_valid_add 0 240 16 source_mark_prefix14 source_mark_block15

set_option maxRecDepth 65536 in
private theorem source_mark_block16 : markBlock 256 10 = true := by
  kernel_rfl

private theorem source_mark_prefix16 : markBlock 0 266 = true :=
  mark_block_valid_add 0 256 10 source_mark_prefix15 source_mark_block16

private theorem source_mark_table_checked (i : Fin 266) :
    mark (parsePoly (TransportLineData.lineList.getD i.val [])) =
      sourceMarkTable.getD i.val 0 := by
  have h := of_decide_eq_true ((List.all_eq_true.mp source_mark_prefix16)
    i.val (List.mem_range.mpr i.isLt))
  simpa only [Nat.zero_add] using h

def sourceMark (i : Nat) : Rat :=
  if i < 266 then sourceMarkTable.getD i 0 else 0

/-- The compact evaluation agrees with the original parser on every
natural index, including the original out-of-range fallback. -/
theorem sourceMark_original (i : Nat) :
    sourceMark i =
      (if i < 266 then mark (parsePoly (TransportLineData.lineList.getD i [])) else 0) := by
  by_cases hi : i < 266
  · simp only [sourceMark, if_pos hi]
    exact (source_mark_table_checked ⟨i,hi⟩).symm
  · simp only [sourceMark, if_neg hi]

theorem mark_dictionary_getD (i : Nat) : mark (dictionary.getD i []) = sourceMark i := by
  rw [sourceMark_original]
  unfold dictionary
  rw [ofFn_getD_nat]
  by_cases hi : i < 266
  · simp only [dif_pos hi, if_pos hi]
    exact congrArg (fun xs : List Nat => mark (parsePoly xs)) (lines_getD i)
  · simp only [dif_neg hi, if_neg hi, mark, List.map_nil, List.sum_nil]

-- Replay the original decoded dictionary directly from its already
-- certified delimiter-free text. This avoids re-running decompression
-- whenever a polynomial product is reduced inside a finite certificate.
def dictionaryReplay : Array Poly :=
  Array.ofFn (fun i : Fin 266 =>
    parsePoly (TransportLineData.lineList.toArray.getD i.val []))

theorem dictionaryReplay_eq : dictionaryReplay = dictionary := by
  unfold dictionaryReplay dictionary
  rw [TransportTextCertificate.lines_eq]

/-- The exact same normalization and multiplication, over the certified
decoded dictionary instead of re-decoding the compressed source. -/
def expandReplay (q : Rat) (factors : List Nat) : Poly :=
  if q=0 then [] else
    factors.foldl (fun p i => normal (mul p (dictionaryReplay.getD i [])))
      [(fun _ => 0,q)]

theorem expandReplay_eq (q : Rat) (factors : List Nat) :
    expandReplay q factors = expand q factors := by
  unfold expandReplay expand
  rw [dictionaryReplay_eq]

theorem mark_expand (q : Rat) (factors : List Nat) :
    mark (expand q factors) = q * (factors.map sourceMark).prod := by
  by_cases hq : q = 0
  · simp [expand, hq, mark]
  · rw [expand, if_neg hq, mark_fold]
    have hinit : mark ([(fun _ : Fin 6 => 0,q)] : Poly) = q := by
      simp only [mark, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hinit]
    simp only [mark_dictionary_getD]

theorem scaleFraction_source :
    scaleFraction = parseFraction (TransportLineData.lineList.getD 979 []) :=
  congrArg parseFraction (lines_getD 979)

theorem clearFraction_source :
    clearFraction = parseFraction (TransportLineData.lineList.getD 980 []) :=
  congrArg parseFraction (lines_getD 980)

theorem tensorFraction_source (i : Fin 512) :
    tensorFractions.getD i.val ⟨0,[],[]⟩ =
      parseFraction (TransportLineData.lineList.getD (267+i.val) []) := by
  unfold tensorFractions
  rw [ofFn_getD_nat, dif_pos i.isLt]
  exact congrArg parseFraction (lines_getD (267+i.val))

theorem coefficientFraction_source (i : Fin 198) :
    coeffFractions.getD i.val ⟨0,[],[]⟩ =
      parseFraction (TransportLineData.lineList.getD (780+i.val) []) := by
  unfold coeffFractions
  rw [ofFn_getD_nat, dif_pos i.isLt]
  exact congrArg parseFraction (lines_getD (780+i.val))

end Brent.Paper2.Archive.ActualTransport.ParserMarkEvaluation
