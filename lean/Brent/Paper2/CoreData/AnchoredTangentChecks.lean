import Brent.Paper2.CoreData.TangentVector0
import Brent.Paper2.CoreData.TangentVector1
import Brent.Paper2.CoreData.TangentVector2
import Brent.Paper2.CoreData.TangentVector3
import Brent.Paper2.Residual.ModularMinor

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank

def T : Matrix (Fin 352) (Fin 4) Int := fun i j => ![v0,v1,v2,v3] j i

theorem product_zero : J*T=0 := by
  ext e j
  fin_cases j
  · exact annihilates0 e
  · exact annihilates1 e
  · exact annihilates2 e
  · exact annihilates3 e

theorem pivot_entries : ∀ i j : Fin 4,
    T (pivot i) j = if i=j then 4 else 0 := by decide +kernel

def trace : Trace 352 512 348 := build 3 original

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem steps : ∀ i : Fin 352, checkStep 3 original trace i=true := by decide +kernel
theorem pivots : ∀ i : Fin 348, checkPivot 3 trace i=true := by decide +kernel
theorem cover : ∀ i : Fin 352, checkCover trace i=true := by decide +kernel
theorem order : ∀ i : Fin 347, checkOrder trace i=true := by decide +kernel

theorem rank_mod3 : (J.map (Int.castRingHom (ZMod 3))).rank=348 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 512))
    original trace steps pivots cover (order_of_checks _ order)
  have he : (fun i : Fin 352 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => e.val) (original i)) =
      (J.map (Int.castRingHom (ZMod 3))).col := by
    funext i e
    rw [SparseRow.decode,original_entry]
    rfl
  rw [he] at h
  exact h

end Brent.Paper2.ActualCore.AnchoredTangent
