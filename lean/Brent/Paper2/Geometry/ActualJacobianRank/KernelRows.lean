import Brent.Paper2.Geometry.ActualJacobianRank.VectorBindings

/-! Original kernel rows and checked cached decoder, independent of
the large Jacobian rank and the legacy elimination trace. -/
namespace Brent.Paper2.ActualJacobianKernel

def transverse (i : Fin 10) (x : V48) : Int :=
  (dense i).getD (variableNumber 48 x).val 0

def row (i : Fin 151) (x : V48) : Int :=
  if h : i.val<141 then Orbit.DPS48.rowInt ⟨i.val,h⟩ x
  else transverse ⟨i.val-141,by omega⟩ x

def KInt : Matrix (Fin 151) V48 Int := row

def original (i : Fin 151) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,row i ((variableNumber 48).symm j))

theorem original_entry (i : Fin 151) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (original i)=row i x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

/-- The same sparse integer row, without decoding a packed transverse
vector once for each of its 2304 coordinates. -/
def cachedOriginal (i : Fin 151) : SparseRow.Row :=
  if h : i.val < 141 then Orbit.DPS48.original ⟨i.val,h⟩
  else
    let v := cachedDense ⟨i.val - 141, by omega⟩
    SparseRow.ofIndexed fun j : Fin 2304 => (j.val, v.getD j.val 0)

theorem original_eq_cached : original = cachedOriginal := by
  funext i
  by_cases hi : i.val < 141
  · simp only [original, cachedOriginal, row, dif_pos hi, Orbit.DPS48.original]
  · simp only [original, cachedOriginal, row, dif_neg hi, transverse,
      Equiv.apply_symm_apply, dense_binding]

end Brent.Paper2.ActualJacobianKernel
