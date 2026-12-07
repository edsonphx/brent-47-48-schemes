import Brent.Paper2.Archive.Transport.SourceReader
import Brent.Paper2.Archive.SparseExponentTable

/-! Exact expanded fields for the original coefficient at index 18.
Each literal is independently bound to the unchanged parser and expansion. -/
namespace Brent.Paper2.Archive.ActualTransport.Coefficient01Entry00
open SparseRat TransportCheck

def readerData : Data :=
  SourceReader.fromReader (fun i => TransportLineData.lineList.getD i [])

def commonDenValue : Poly :=
  [
    (fun i => ([1,1,1,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([2,1,1,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,2,2,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,2,2,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,1,3,1,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,2,1,3,1,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,1,1,2,2,1] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([2,1,1,2,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,2,1,2,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,2,2,2,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([2,1,2,2,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,2,2,2,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,1,1,2,1,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,2,1,2,1,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,2,2,1,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,2,2,2,1,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,1,3,1,2] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,2,1,3,1,2] : List Nat).getD i.val 0, (-2 : Rat))]

def numeratorValue : Poly :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (-7 : Rat)),
    (fun i => ([0,1,1,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,3,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,3,0,0] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([0,1,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([0,0,2,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,2,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-5 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (10 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (6 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (-7 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (6 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,1] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([1,0,2,1,0,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([0,1,2,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-6 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (-5 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (7 : Rat)),
    (fun i => ([0,0,0,3,0,1] : List Nat).getD i.val 0, (6 : Rat)),
    (fun i => ([1,0,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,0,1] : List Nat).getD i.val 0, (-11 : Rat))]

def denominatorValue : Poly :=
  [
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,3,0,0] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([0,1,1,3,0,0] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,2,1,0] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,0,2,2,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,2,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,3,0,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([0,1,1,3,0,1] : List Nat).getD i.val 0, (-2 : Rat))]

def clearedValue : Poly :=
  [
    (fun i => ([1,1,0,1,1,1] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([2,1,0,1,1,1] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([1,2,0,1,1,1] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([1,1,1,1,1,1] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([2,1,1,1,1,1] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,2,1,1,1,1] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([1,1,0,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([2,1,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,2,0,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,1,2,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,1,2,1,1] : List Nat).getD i.val 0, (-7 : Rat)),
    (fun i => ([1,2,1,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,0,3,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,0,3,1,1] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([1,2,0,3,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,1,0,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,2,1,0,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,2,0,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([2,1,2,0,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,2,2,0,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,1,0,1,2,1] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([1,2,0,1,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,1,1,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([2,1,1,1,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,2,1,1,2,1] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([1,1,2,1,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([2,1,2,1,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,2,2,1,2,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,0,2,2,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([2,1,0,2,2,1] : List Nat).getD i.val 0, (-5 : Rat)),
    (fun i => ([1,1,1,2,2,1] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([2,1,1,2,2,1] : List Nat).getD i.val 0, (10 : Rat)),
    (fun i => ([1,2,1,2,2,1] : List Nat).getD i.val 0, (6 : Rat)),
    (fun i => ([2,1,0,3,2,1] : List Nat).getD i.val 0, (-7 : Rat)),
    (fun i => ([1,2,0,3,2,1] : List Nat).getD i.val 0, (6 : Rat)),
    (fun i => ([1,1,1,1,1,2] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([2,1,1,1,1,2] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([1,2,1,1,1,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,1,2,1,1,2] : List Nat).getD i.val 0, (2 : Rat)),
    (fun i => ([2,1,2,1,1,2] : List Nat).getD i.val 0, (-2 : Rat)),
    (fun i => ([1,2,2,1,1,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,1,0,2,1,2] : List Nat).getD i.val 0, (3 : Rat)),
    (fun i => ([2,1,0,2,1,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,2,0,2,1,2] : List Nat).getD i.val 0, (-6 : Rat)),
    (fun i => ([1,1,1,2,1,2] : List Nat).getD i.val 0, (-3 : Rat)),
    (fun i => ([2,1,1,2,1,2] : List Nat).getD i.val 0, (-5 : Rat)),
    (fun i => ([1,2,1,2,1,2] : List Nat).getD i.val 0, (7 : Rat)),
    (fun i => ([1,1,0,3,1,2] : List Nat).getD i.val 0, (6 : Rat)),
    (fun i => ([2,1,0,3,1,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,2,0,3,1,2] : List Nat).getD i.val 0, (-11 : Rat))]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem commonDen_binding : readerData.commonDen = commonDenValue := by
  apply eq_of_tableExponents
  kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numerator_binding : readerData.coefficientNum (18 : Idx) = numeratorValue := by
  apply eq_of_tableExponents
  kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem denominator_binding : readerData.coefficientDen (18 : Idx) = denominatorValue := by
  apply eq_of_tableExponents
  kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared_binding : readerData.cleared (18 : Idx) = clearedValue := by
  apply eq_of_tableExponents
  kernel_rfl

end Brent.Paper2.Archive.ActualTransport.Coefficient01Entry00
