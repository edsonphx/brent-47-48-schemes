import Brent.Paper2.Archive.Ambient.Residual
import Brent.Paper2.Archive.Transport.SourceReader
import Brent.Paper2.Archive.SparseExpression

/-! A projected-only evaluator for the original sparse identities.

The cached-key sorter already has an exact stable-order equality theorem.
Every helper below is equal to the original sparse list or Boolean result;
no polynomial-semantic weakening, new data, or global arithmetic instance is
introduced. In particular the final checker retains both normalizations in
the original `eqCheck` rather than assuming normalization is idempotent.
-/
namespace Brent.Paper2.Archive.AmbientChart.ProjectedEval
open SparseRat SparsePullback TransportCheck
open scoped AmbientChart

def fastNormalize (p : S) : S := SparseExpression.normalize p

theorem fastNormalize_eq (p : S) :
    fastNormalize p = SparsePullback.normal p :=
  SparseExpression.normalize_eq p

def fastMul (p q : S) : S := fastNormalize (SparseRat.mul p q)

/-- Explicit normalized multiplication avoids relying on reduction of the
scoped `Mul S` instance when rewriting a recursive sparse product. -/
theorem fastMul_eq_mulN (p q : S) :
    fastMul p q = SparsePullback.mulN p q :=
  fastNormalize_eq (SparseRat.mul p q)

theorem fastMul_eq (p q : S) : fastMul p q = p*q :=
  fastMul_eq_mulN p q

def fastSub (p q : S) : S := fastNormalize (p++SparseRat.neg q)

theorem fastSub_eq (p q : S) : fastSub p q = p-q :=
  fastNormalize_eq (p++SparseRat.neg q)

def fastEqCheck (p q : S) : Bool :=
  (fastNormalize (fastSub p q)).isEmpty

theorem fastEqCheck_eq (p q : S) :
    fastEqCheck p q = AmbientChart.eqCheck p q := by
  simp only [fastEqCheck, fastNormalize_eq, fastSub_eq,
    AmbientChart.eqCheck, SparseRat.check, SparsePullback.normal]

def fastProduct : List S → S
  | [] => SparsePullback.scalar 1
  | p::ps => fastMul p (fastProduct ps)

theorem fastProduct_eq (ps : List S) :
    fastProduct ps = SparsePullback.product ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [fastProduct, SparsePullback.product, fastMul_eq_mulN, ih]

/-! These optional evaluators retain the original factor and multiplication
order. Checked literal basis entries can use their equalities once; the
coordinate certificates then use the literals without rebuilding them. -/

def fastWeightDen : S := fastProduct (List.ofFn weightFactors)

theorem fastWeightDen_eq : fastWeightDen = weightDen :=
  fastProduct_eq (List.ofFn weightFactors)

def fastWeightCleared (q : Fin 32) : S :=
  fastMul (weightNumer q)
    (fastProduct ((List.ofFn (fun i : Fin 9 => i)).filterMap
      (fun i => if i ∈ weightExcluded q then none else some (weightFactors i))))

theorem fastWeightCleared_eq (q : Fin 32) :
    fastWeightCleared q = weightCleared q := by
  simp only [fastWeightCleared, weightCleared, fastMul_eq, fastProduct_eq]

def fastOutDen (m : Fin 3) : S :=
  ![fastMul (t 1) (t 2), fastMul (t 3) (t 4),
    fastMul (fastMul (t 5) (t 0)) fastWeightDen] m

theorem fastOutDen_eq (m : Fin 3) : fastOutDen m = outDen m := by
  simp only [fastOutDen, outDen, fastMul_eq, fastWeightDen_eq]

def fastDenominator : S :=
  fastMul (fastMul (fastOutDen 0) (fastOutDen 1)) (fastOutDen 2)

theorem fastDenominator_eq : fastDenominator = denominator := by
  simp only [fastDenominator, denominator, fastMul_eq, fastOutDen_eq]

def fastOuter (q : Fin 32) (m : Fin 3) (i : Fin 16) : S :=
  let a := Fin.ofNat 4 (i.val/4)
  let b := Fin.ofNat 4 i.val
  fastMul (c (constants q m))
    (if m=0 then fastMul (line0 0 (lineIds q 0) a) (line1 1 (lineIds q 1) b)
     else if m=1 then fastMul (line0 1 (lineIds q 2) a) (line1 2 (lineIds q 3) b)
     else fastMul
       (fastMul (line1 0 (lineIds q 5) a) (line0 2 (lineIds q 4) b))
       (fastWeightCleared q))

theorem fastOuter_eq (q : Fin 32) (m : Fin 3) (i : Fin 16) :
    fastOuter q m i = outer q m i := by
  simp only [fastOuter, outer, fastMul_eq, fastWeightCleared_eq]

/-! Source expansion is parameterized by the already certified reader.
Only normalization is replaced; dictionary parsing, zero-scalar behavior,
factor order and out-of-range dictionary fallback are unchanged. -/

def fastExpandAt (read : Nat → List Nat) (q : Rat) (factors : List Nat) : S :=
  if q=0 then [] else
    factors.foldl (fun p i => fastNormalize
      (SparseRat.mul p (ActualTransport.SourceReader.dictionaryAt read i)))
      [(fun _ => 0,q)]

theorem fastExpandAt_eq (read : Nat → List Nat) (q : Rat) (factors : List Nat) :
    fastExpandAt read q factors =
      ActualTransport.SourceReader.expandAt read q factors := by
  simp only [fastExpandAt, ActualTransport.SourceReader.expandAt,
    fastNormalize_eq, SparsePullback.normal, ActualTransport.normal]

def fastNumeratorAt (read : Nat → List Nat) (x : ActualTransport.Factored) : S :=
  fastExpandAt read x.scalar x.numerator

theorem fastNumeratorAt_eq (read : Nat → List Nat) (x : ActualTransport.Factored) :
    fastNumeratorAt read x = ActualTransport.SourceReader.numeratorAt read x :=
  fastExpandAt_eq read x.scalar x.numerator

def fastDenominatorAt (read : Nat → List Nat) (x : ActualTransport.Factored) : S :=
  fastExpandAt read 1 x.denominator

theorem fastDenominatorAt_eq (read : Nat → List Nat) (x : ActualTransport.Factored) :
    fastDenominatorAt read x = ActualTransport.SourceReader.denominatorAt read x :=
  fastExpandAt_eq read 1 x.denominator

/-! Reuse a certified common denominator and the 768 projected outer
entries. This is a generic interface: no external values are accepted
without the pointwise equality premises in `residualValues_eq`. -/

def residualValues (den : S) (out : Fin 32 → Fin 3 → Fin 8 → S)
    (a b c : Fin 8) : S :=
  fastSub
    (fastMul den (tensorEntry (pivots 0 a) (pivots 1 b) (pivots 2 c)))
    (fastNormalize (sumFin fun q : Fin 32 =>
      fastMul (fastMul (out q 0 a) (out q 1 b)) (out q 2 c)))

theorem residualValues_eq (den : S) (out : Fin 32 → Fin 3 → Fin 8 → S)
    (hden : den = denominator)
    (hout : ∀ q m i, out q m i = outer q m (pivots m i))
    (a b c : Fin 8) :
    residualValues den out a b c =
      residual (pivots 0 a) (pivots 1 b) (pivots 2 c) := by
  simp only [residualValues, residual, fastSub_eq, fastMul_eq,
    fastNormalize_eq, hden, hout]

def checkValues (targetNum targetDen den res : S) : Bool :=
  fastEqCheck (fastMul targetDen res) (fastMul den targetNum)

theorem checkValues_eq (targetNum targetDen den res : S) :
    checkValues targetNum targetDen den res =
      AmbientChart.eqCheck (targetDen*res) (den*targetNum) := by
  simp only [checkValues, fastEqCheck_eq, fastMul_eq]

end Brent.Paper2.Archive.AmbientChart.ProjectedEval
