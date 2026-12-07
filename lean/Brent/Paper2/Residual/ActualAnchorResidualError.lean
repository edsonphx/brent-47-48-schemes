import Brent.Paper2.Residual.ActualAnchorCoefficient
import Mathlib.Data.Matrix.Basis

/-! The actual omitted tensor coordinate remains a single matrix entry
under each of the three original mode permutations. -/
namespace Brent.Paper2.Residual.ActualAnchorResidualData
open ActualAnchor Brent.Paper2.Spectral
open scoped BigOperators
set_option Elab.async false

private def singleSlice (l r c : I) : Slices :=
  fun k => if k=l then Matrix.single r c 1 else 0

def sourceAxis (e : Fin 84) : I := Fin.ofNat 8 ((omitted e).val/32)
def sourceRow (e : Fin 84) : I :=
  TransferJacobian.row (Fin.ofNat 32 (omitted e).val)
def sourceCol (e : Fin 84) : I :=
  TransferJacobian.col (parity (sourceAxis e)) (Fin.ofNat 32 (omitted e).val)

def errorAxis (g : Fin 9) (e : Fin 84) : I :=
  if mode g=0 then sourceAxis e else if mode g=1 then sourceRow e else sourceCol e

def errorRow (g : Fin 9) (e : Fin 84) : I :=
  if mode g=0 then sourceRow e else if mode g=1 then sourceCol e else sourceRow e

def errorCol (g : Fin 9) (e : Fin 84) : I :=
  if mode g=0 then sourceCol e else sourceAxis e

private theorem error_eq_single (e : Fin 84) :
    error e=singleSlice (sourceAxis e) (sourceRow e) (sourceCol e) := by
  have hm : (TransferJacobian.elementary (R := F) (parity (sourceAxis e))
      (Fin.ofNat 32 (omitted e).val) : M) =
        Matrix.single (sourceRow e) (sourceCol e) 1 := by
    ext i j
    simp [TransferJacobian.elementary, sourceRow, sourceCol, Matrix.single, eq_comm]
  funext k
  change (if k=sourceAxis e then
    TransferJacobian.elementary (R := F) (parity (sourceAxis e))
      (Fin.ofNat 32 (omitted e).val) else 0) =
    if k=sourceAxis e then Matrix.single (sourceRow e) (sourceCol e) 1 else 0
  rw [hm]

private theorem permute_zero_single (l r c : I) :
    permute 0 (singleSlice l r c)=singleSlice l r c := by
  rfl

private theorem permute_one_single (l r c : I) :
    permute 1 (singleSlice l r c)=singleSlice r c l := by
  funext k i j
  simp only [permute, singleSlice, Matrix.single, Matrix.zero_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem permute_other_single (m : Nat) (h0 : m≠0) (h1 : m≠1)
    (l r c : I) :
    permute m (singleSlice l r c)=singleSlice c r l := by
  funext k i j
  simp only [permute, h0, h1, ↓reduceIte, singleSlice, Matrix.single, Matrix.zero_apply]
  split_ifs <;> simp_all [eq_comm]

theorem permuted_error_single (g : Fin 9) (e : Fin 84) :
    permute (mode g) (error e)=
      singleSlice (errorAxis g e) (errorRow g e) (errorCol g e) := by
  rw [error_eq_single]
  by_cases h0 : mode g=0
  · simp [h0, errorAxis, errorRow, errorCol, permute_zero_single]
  by_cases h1 : mode g=1
  · simp [h0, h1, errorAxis, errorRow, errorCol, permute_one_single]
  · simpa [h0, h1, errorAxis, errorRow, errorCol] using
      permute_other_single (mode g) h0 h1 (sourceAxis e) (sourceRow e) (sourceCol e)

/-- Exact original weighted omitted coordinate, in any reference group. -/
theorem combine_error (g : Fin 9) (e : Fin 84) (k : Fin 4) :
    combine g (error e) k =
      W g k (errorAxis g e) • Matrix.single (errorRow g e) (errorCol g e) 1 := by
  rw [combine, cache_eq, permuted_error_single]
  simp [singleSlice, smul_ite]

end Brent.Paper2.Residual.ActualAnchorResidualData
