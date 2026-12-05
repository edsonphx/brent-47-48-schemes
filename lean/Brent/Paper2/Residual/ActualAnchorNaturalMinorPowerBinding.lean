import Brent.Paper2.Residual.ActualAnchorNaturalMinorPowerCertificatesZero
import Brent.Paper2.Residual.ActualAnchorNaturalMinorPowerCertificatesOne

/-! Bind every copied matrix to the original generator powers and cached basis.
Finite induction uses the preceding successor certificates; no original
generator or basis definition is replaced by a table. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

private theorem power_zero (g : Fin 2) :
    generatorPowerMatrix g 0 = (1 : M) := by
  fin_cases g
  · exact ReferenceZero.power_zero
  · exact ReferenceOne.power_zero

private theorem power_step (g : Fin 2) (k : Fin 7) :
    generatorPowerMatrix g k.succ =
      generatorPowerMatrix g 1 * generatorPowerMatrix g k.castSucc := by
  fin_cases g
  · exact ReferenceZero.power_step k
  · exact ReferenceOne.power_step k

private theorem basis_zero (g : Fin 2) :
    basisMatrix g 0 = ActualAnchor.ref g := by
  fin_cases g
  · exact ReferenceZero.basis_zero
  · exact ReferenceOne.basis_zero

private theorem basis_step (g : Fin 2) (k : Fin 7) :
    basisMatrix g k.succ =
      generatorPowerMatrix g 1 * basisMatrix g k.castSucc := by
  fin_cases g
  · exact ReferenceZero.basis_step k
  · exact ReferenceOne.basis_step k

theorem generator_power_matrix_eq (g : Fin 2) (n : Fin 8) :
    generatorPowerMatrix g n = ActualAnchor.gen g ^ n.val := by
  refine Fin.induction
    (motive := fun k : Fin 8 =>
      generatorPowerMatrix g k = ActualAnchor.gen g ^ k.val) ?_ ?_ n
  · simpa only [pow_zero] using power_zero g
  · intro k ih
    calc
      generatorPowerMatrix g k.succ =
          generatorPowerMatrix g 1 * generatorPowerMatrix g k.castSucc := power_step g k
      _ = ActualAnchor.gen g * ActualAnchor.gen g ^ k.val := by
        rw [generator_matrix_eq, ih, Fin.val_castSucc]
      _ = ActualAnchor.gen g ^ k.succ.val := by
        simp only [Fin.val_succ, pow_succ']

private theorem basis_power_eq (g : Fin 2) (n : Fin 8) :
    basisMatrix g n = ActualAnchor.gen g ^ n.val * ActualAnchor.ref g := by
  refine Fin.induction
    (motive := fun k : Fin 8 =>
      basisMatrix g k = ActualAnchor.gen g ^ k.val * ActualAnchor.ref g) ?_ ?_ n
  · simpa only [Fin.val_zero, pow_zero, one_mul] using basis_zero g
  · intro k ih
    calc
      basisMatrix g k.succ =
          generatorPowerMatrix g 1 * basisMatrix g k.castSucc := basis_step g k
      _ = ActualAnchor.gen g * (ActualAnchor.gen g ^ k.val * ActualAnchor.ref g) := by
        rw [generator_matrix_eq, ih, Fin.val_castSucc]
      _ = ActualAnchor.gen g ^ k.succ.val * ActualAnchor.ref g := by
        simp only [Fin.val_succ, pow_succ', mul_assoc]

theorem basis_matrix_eq (g : Fin 2) (n : Fin 8) :
    basisMatrix g n = ActualAnchor.powerBasis g n :=
  (basis_power_eq g n).trans
    (ActualAnchor.cache_eq (ActualAnchor.gen g ^ n.val * ActualAnchor.ref g)).symm

theorem generator_power_entry_cast_eq (g : Fin 2) (n i j : Fin 8) :
    (generatorPowerEntry g n i j : F) = (ActualAnchor.gen g ^ n.val) i j := by
  exact congrFun (congrFun (generator_power_matrix_eq g n) i) j

theorem basis_entry_cast_eq (g : Fin 2) (n i j : Fin 8) :
    (basisEntry g n i j : F) = ActualAnchor.powerBasis g n i j := by
  exact congrFun (congrFun (basis_matrix_eq g n) i) j

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
