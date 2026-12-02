import Brent.Paper2.Nonlinear.ReceivingMap

/-! Reference pencils in the original physical source. The generic
matrix definitions and inverse identities do not require evaluation
of the archived correction or any rational anchor certificate. -/
namespace Brent.Paper2.Nonlinear.PhysicalReference
open scoped BigOperators
open Receiving
open PhysicalSource

variable {K : Type*} [Field K] [DecidableEq K]

def weightedZ (b : GraphBase K) : M8 (K := K) :=
  cache ((R b.physical 1).transpose * Om b.physical * Q b * D b.physical 1)

def rulingRatio (b : GraphBase K) : K :=
  ruling b (gauge b) 1 / ruling b (gauge b) 0

def refR (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (R b.physical 0 + x • R b.physical 1)

def refU (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (inv (cache ((refR b x).transpose * Om b.physical)) * weightedZ b)

def refJ0 (b : GraphBase K) (x : K) : M8 (K := K) := inv (refR b x)

def refA (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (refU b x * refJ0 b x)

def refS (b : GraphBase K) (x : K) : K :=
  (∑ i : Fin 4, refA b x (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))/2

def refB (b : GraphBase K) (x : K) : K :=
  (refS b x • refA b x - refA b x * refA b x) 0 0

def refJ1 (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (refJ0 b x * (refS b x • (1 : M8 (K := K)) - refA b x))

theorem reference_pairing (b : GraphBase K) (x : K)
    (h : ((refR b x).transpose * Om b.physical).det ≠ 0) :
    (refR b x).transpose * Om b.physical * refU b x = weightedZ b := by
  rw [refU, cache_eq, cache_eq, ← mul_assoc, inv_right _ h, one_mul]

theorem reference_inverse (b : GraphBase K) (x : K)
    (h : (refR b x).det ≠ 0) :
    refR b x * refJ0 b x = 1 := inv_right _ h

theorem reference_inverse_left (b : GraphBase K) (x : K)
    (h : (refR b x).det ≠ 0) :
    refJ0 b x * refR b x = 1 := inv_left _ h

end Brent.Paper2.Nonlinear.PhysicalReference
