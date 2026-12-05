import Brent.Paper2.Archive.Transport.Coefficient01Entry00Data

/-! The original coefficient-18 check, assembled from exact expanded fields. -/
namespace Brent.Paper2.Archive.ActualTransport.Coefficient01Entry00
open SparseRat TransportCheck

theorem error_binding :
    coefficientError readerData (18 : Idx) =
      mul commonDenValue numeratorValue ++ neg (mul denominatorValue clearedValue) := by
  simp only [coefficientError, commonDen_binding, numerator_binding,
    denominator_binding, cleared_binding]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem values_check :
    check (mul commonDenValue numeratorValue ++ neg (mul denominatorValue clearedValue)) =
      true := by
  kernel_rfl

theorem source_check : check (coefficientError readerData (18 : Idx)) = true :=
  (congrArg check error_binding).trans values_check

theorem check_actual : check (coefficientError actual (18 : Idx)) = true :=
  (congrArg (fun d => check (coefficientError d (18 : Idx)))
    SourceReader.actual_eq_reader).trans source_check

end Brent.Paper2.Archive.ActualTransport.Coefficient01Entry00
