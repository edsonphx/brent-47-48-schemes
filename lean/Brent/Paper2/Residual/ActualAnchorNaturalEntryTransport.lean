import Brent.Paper2.Residual.ActualAnchorDerivativeEntries
import Brent.Paper2.Residual.ActualAnchorPowerTableBinding
import Mathlib.Algebra.BigOperators.Fin

/-! Transport the existing natural scalar derivative formula to the unchanged
physical Jacobian. Every cast is into the original field ZMod 3943. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTransport
open scoped BigOperators
open PhysicalMinorCertificate PhysicalMinorTables
open Brent.Paper2.Spectral.TransferJacobian

private theorem parity_binding (k : I) : NaturalMinor.parity k=parity k := rfl
private theorem row_binding (i : Fin 32) : NaturalMinor.row i=row i := rfl
private theorem col_binding (e : Nat) (i : Fin 32) :
    NaturalMinor.col e i=col e i := rfl

private theorem cast_range_sum (n : Nat) (f : Nat → Nat) :
    (((List.range n).map f).sum : F)=∑ i ∈ Finset.range n, (f i : F) := by
  have h : (List.range n).Nodup := List.nodup_range
  rw [← List.sum_toFinset _ h,List.toFinset_range,Nat.cast_sum]

theorem retained_binding : ∀ i : Fin 6, NaturalMinor.retained i=retained i := by
  decide +kernel

theorem selected_binding : ∀ i : Fin 172,
    NaturalMinor.selectedRow i=(selected i).val := by
  decide +kernel

theorem derivative_order (k : I) (l : Fin 4) :
    (NaturalMinor.derivativeOrder k l).val=2*l.val+parity k := by
  change (2*l.val+parity k)%8=2*l.val+parity k
  apply Nat.mod_eq_of_lt
  have hp : parity k<2 := Nat.mod_lt _ (by decide)
  have hl := l.isLt
  omega

theorem variation_cast (g : Fin 2) (j : Fin 88) (n a b : I) :
    (NaturalMinor.variationEntry g j n a b : F)=
      PhysicalDerivative.variationEntry g j n.val a b := by
  by_cases hj : j.val<32
  · by_cases hb : b=col 0 (Fin.ofNat 32 j.val)
    · simp only [NaturalMinor.variationEntry,PhysicalDerivative.variationEntry,
        if_pos hj,row_binding,col_binding,if_pos hb,generator_entry]
    · simp only [NaturalMinor.variationEntry,PhysicalDerivative.variationEntry,
        if_pos hj,row_binding,col_binding,if_neg hb,Nat.cast_zero]
  · simp only [NaturalMinor.variationEntry,PhysicalDerivative.variationEntry,
      if_neg hj,cast_range_sum,Nat.cast_mul,generator_entry,basis_entry,
      row_binding,col_binding]
    apply Finset.sum_congr rfl
    intro i hi
    have hn := n.isLt
    have hindex : n.val-1-i<8 := by omega
    simp only [Fin.val_ofNat,Nat.mod_eq_of_lt hindex]

theorem direction_cast (g : Fin 2) (j : Fin 88) (k a b : I) :
    (NaturalMinor.directionEntry g j k a b : F)=
      PhysicalDerivative.scalarEntry g j k a b := by
  by_cases hj : j.val<64
  · simp only [NaturalMinor.directionEntry,PhysicalDerivative.scalarEntry,
      if_pos hj,cast_range_sum,Nat.cast_mul,coefficient_cast,variation_cast]
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro l hl
    have he : Fin.ofNat 4 l.val=l := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt l.isLt
    simp only [he,derivative_order]
  · by_cases hk : k=retained (Fin.ofNat 6 ((j.val-64)/4))
    · simp only [NaturalMinor.directionEntry,PhysicalDerivative.scalarEntry,
        if_neg hj,retained_binding,if_pos hk,basis_entry,parity_binding]
    · simp only [NaturalMinor.directionEntry,PhysicalDerivative.scalarEntry,
        if_neg hj,retained_binding,if_neg hk,Nat.cast_zero]

/-- Bind every selected entry to the existing natural-number formula. -/
theorem physical_entry_eq_natural (i j : Fin 172) :
    physicalMinor i j=(NaturalMinor.value i j : F) := by
  simp only [physicalMinor,cache_eq,Matrix.submatrix_apply,physicalCols,
    PhysicalDerivative.physical_entry,NaturalMinor.value,selected_binding,
    row_binding,col_binding,parity_binding]
  exact (direction_cast _ _ _ _ _).symm

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTransport
