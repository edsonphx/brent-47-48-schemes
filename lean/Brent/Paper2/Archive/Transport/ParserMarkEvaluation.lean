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

def sourceMark (i : Nat) : Rat :=
  if i < 266 then mark (parsePoly (TransportLineData.lineList.getD i [])) else 0

theorem mark_dictionary_getD (i : Nat) : mark (dictionary.getD i []) = sourceMark i := by
  unfold dictionary
  rw [ofFn_getD_nat]
  by_cases hi : i < 266
  · simp only [dif_pos hi, sourceMark, if_pos hi]
    exact congrArg (fun xs : List Nat => mark (parsePoly xs)) (lines_getD i)
  · simp only [dif_neg hi, sourceMark, if_neg hi, mark, List.map_nil, List.sum_nil]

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
