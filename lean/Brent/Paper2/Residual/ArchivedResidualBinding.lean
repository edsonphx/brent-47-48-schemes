import Brent.Paper2.Residual.PublicationResidualRegeneration
import Brent.Paper2.Residual.ArchivedResidualRows.Group0
import Brent.Paper2.Residual.ArchivedResidualRows.Group1
import Brent.Paper2.Residual.ArchivedResidualRows.Group2
import Brent.Paper2.Residual.ArchivedResidualRows.Group3
import Brent.Paper2.Residual.ArchivedResidualRows.Group4
import Brent.Paper2.Residual.ArchivedResidualRows.Group5
import Brent.Paper2.Residual.ArchivedResidualRows.Group6
import Brent.Paper2.Residual.ArchivedResidualRows.Group7
import Brent.Paper2.Residual.ArchivedResidualRows.Group8

/-! Complete literal source binding for the original residual stack.
The already certified selected minor supplies 84 rows; 414 zero rows
follow from the spectral inverse identity; only 78 extra rows require
fresh bounded row certificates. This compares the entire source matrix,
not merely a rank or a determinant. -/
namespace Brent.Paper2.Residual.ArchivedResidual
open ActualAnchor
open Brent.Paper2.Spectral.TransferJacobian
open ActualAnchorSpectralData

local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem extraRows_certified (a : Fin 78) : ExtraRowCertificate a := by
  fin_cases a
  · exact extraRow0
  · exact extraRow1
  · exact extraRow2
  · exact extraRow3
  · exact extraRow4
  · exact extraRow5
  · exact extraRow6
  · exact extraRow7
  · exact extraRow8
  · exact extraRow9
  · exact extraRow10
  · exact extraRow11
  · exact extraRow12
  · exact extraRow13
  · exact extraRow14
  · exact extraRow15
  · exact extraRow16
  · exact extraRow17
  · exact extraRow18
  · exact extraRow19
  · exact extraRow20
  · exact extraRow21
  · exact extraRow22
  · exact extraRow23
  · exact extraRow24
  · exact extraRow25
  · exact extraRow26
  · exact extraRow27
  · exact extraRow28
  · exact extraRow29
  · exact extraRow30
  · exact extraRow31
  · exact extraRow32
  · exact extraRow33
  · exact extraRow34
  · exact extraRow35
  · exact extraRow36
  · exact extraRow37
  · exact extraRow38
  · exact extraRow39
  · exact extraRow40
  · exact extraRow41
  · exact extraRow42
  · exact extraRow43
  · exact extraRow44
  · exact extraRow45
  · exact extraRow46
  · exact extraRow47
  · exact extraRow48
  · exact extraRow49
  · exact extraRow50
  · exact extraRow51
  · exact extraRow52
  · exact extraRow53
  · exact extraRow54
  · exact extraRow55
  · exact extraRow56
  · exact extraRow57
  · exact extraRow58
  · exact extraRow59
  · exact extraRow60
  · exact extraRow61
  · exact extraRow62
  · exact extraRow63
  · exact extraRow64
  · exact extraRow65
  · exact extraRow66
  · exact extraRow67
  · exact extraRow68
  · exact extraRow69
  · exact extraRow70
  · exact extraRow71
  · exact extraRow72
  · exact extraRow73
  · exact extraRow74
  · exact extraRow75
  · exact extraRow76
  · exact extraRow77

theorem extra_entry (a : Fin 78) (j : Fin 84) :
    extraValue a j = compactQgroup (extraGroup a) (extraLocal a) j := by
  have h := congrArg (fun v : Array F => v.getD j.val 0) (extraRows_certified a)
  rw [compactRow_entry] at h
  simpa [Array.getD, Fin.isLt] using h.symm

theorem jacobian_eq_compact (g : Fin 9) :
    ActualAnchor.J (group g) = compactJacobian g := by
  simp only [ActualAnchor.J, ActualAnchor.cache_eq, a_binding, b_binding, c_binding,
    X_binding, Z_binding, jac_eq_sparse, cZ_binding, Zc_binding, aX_binding,
    Xa_binding, compactJacobian]

theorem Qgroup_eq_compact (g : Fin 9) :
    ActualAnchor.Qgroup g = compactQgroup g := by
  rw [PublicationResidual.Qgroup_regenerated]
  simp only [PublicationResidual.regeneratedQgroup, compactQgroup, jacobian_eq_compact]

theorem Q_at_globalRow (g : Fin 9) (i : Fin 64) (j : Fin 84) :
    ActualAnchor.Q (globalRow g i) j = ActualAnchor.Qgroup g i j := by
  have hd : (globalRow g i).val / 64 = g.val := by
    change (64*g.val+i.val)/64=g.val
    have := i.isLt
    omega
  have hm : (globalRow g i).val % 64 = i.val := by
    change (64*g.val+i.val)%64=i.val
    have := i.isLt
    omega
  simp [ActualAnchor.Q, hd, hm, Array.getD, Fin.isLt]

private theorem restrict_mul {m n k l : Type*} [Fintype n]
    (A : Matrix m n F) (B : Matrix n k F) (r : l → m) :
    (A*B).submatrix r id = A.submatrix r id * B := by
  ext i j
  rfl

theorem pivot_rows_zero (g : Fin 9) :
    (ActualAnchor.Qgroup g).submatrix spectralRows id = 0 := by
  rw [PublicationResidual.Qgroup_regenerated]
  let h := ActualAnchorResidualData.columnMatrix g
  let j := ActualAnchor.J (group g)
  let pi := ActualAnchorSpectralData.inverse g
  have hp : j.submatrix spectralRows spectralCols * pi = 1 := by
    simpa only [j, pi, ActualAnchor.pivot, ActualAnchor.cache_eq] using
      ActualAnchorSpectralData.original_right_inverse g
  change h.submatrix spectralRows id -
      (((j.submatrix id spectralCols * pi) *
        h.submatrix spectralRows id).submatrix spectralRows id) = 0
  rw [restrict_mul, restrict_mul]
  change h.submatrix spectralRows id -
    (j.submatrix spectralRows spectralCols * pi) * h.submatrix spectralRows id = 0
  rw [hp, Matrix.one_mul, sub_self]

theorem locationValue_correct (l : RowLocation) (j : Fin 84) :
    locationValue l j = ActualAnchor.Q (locationRow l) j := by
  cases l with
  | selected a =>
    have h := congrFun (congrFun ActualAnchor.residual_eq_table a) j
    simpa [locationRow, locationValue, selectedValue, ActualAnchor.residualMinor,
      ActualAnchor.cache_eq, ActualAnchor.residualTable] using h.symm
  | extra a =>
    change extraValue a j = ActualAnchor.Q (globalRow (extraGroup a) (extraLocal a)) j
    rw [Q_at_globalRow, Qgroup_eq_compact]
    exact extra_entry a j
  | pivot g k =>
    change 0 = ActualAnchor.Q (globalRow g (spectralRows k)) j
    rw [Q_at_globalRow]
    have h := congrFun (congrFun (pivot_rows_zero g) k) j
    simpa [Matrix.submatrix_apply] using h.symm

/-- All 48,384 original ordered residual coefficients, not just
the selected 84-square matrix. -/
theorem originalQ_binding : originalQ = ActualAnchor.Q := by
  ext i j
  change locationValue (rowLocation i) j = ActualAnchor.Q i j
  rw [locationValue_correct, rowLocation_sound]

theorem originalQ_regenerated : originalQ = PublicationResidual.regeneratedQ := by
  rw [originalQ_binding, PublicationResidual.Q_regenerated]

theorem originalQ_rational_binding :
    RationalReduction.MatrixBinding RationalAnchor.Q originalQ := by
  rw [originalQ_binding]
  exact RationalAnchorReduction.residual_matrix_binding

theorem originalQ_rank : originalQ.rank = 84 := by
  rw [originalQ_binding]
  exact ActualAnchor.rank84

theorem originalQ_minor :
    ActualAnchor.cache (originalQ.submatrix minorRows id) = ActualAnchor.residualTable := by
  rw [originalQ_binding]
  exact ActualAnchor.residual_eq_table

end Brent.Paper2.Residual.ArchivedResidual
