import Brent.Paper2.Nonlinear.Agent35CrossComplementReferenceGauge
import Brent.Paper2.Nonlinear.Agent25SpectralDet

/-! Exact nonvanishing of the reference quadratic coefficient used in
C195-E.  The proof uses the physical pairing, not modular samples. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent37CubicIdentity
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualMixedCubic ActualCrossReduction
open PhysicalReference (refR refU refB weightedZ)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem actual_weightedZ_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det ≠ 0) (hQ : (Q b).det ≠ 0)
    (hL : (Lfull b x).det ≠ 0) (hx : (shift (X b) x).det ≠ 0) :
    (weightedZ b).det ≠ 0 := by
  have hp : Lfull b x * refU b x = weightedZ b :=
    PhysicalReference.reference_pairing b x hL
  rw [← hp, Matrix.det_mul]
  exact mul_ne_zero hL (refU_unit b u hd hQ x hL hx)

theorem actual_refB_nonzero (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det ≠ 0)
    (hc : cgDen b.physical ≠ 0) (hr : b.r ≠ 0)
    (hQ : (Q b).det ≠ 0) (hR : (refR b x).det ≠ 0)
    (hL : (Lfull b x).det ≠ 0) (hx : (shift (X b) x).det ≠ 0) :
    refB b x ≠ 0 := by
  have hZ := actual_weightedZ_unit b u x hd hQ hL hx
  have hdet := block_det_ne (weightedZ b) (Z_even b u hd) hZ 0
  have hs := SkewProduct.pfaffian_square (entries (block (weightedZ b) 0))
  rw [← skew_of_transpose _ (Z_block_skew b u hd hc hr 0),
    SmallDet.det4_eq] at hs
  have hp : pf (block (weightedZ b) 0) ≠ 0 := by
    intro hz
    apply hdet
    rw [hs]
    change pf (block (weightedZ b) 0) * pf (block (weightedZ b) 0) = 0
    rw [hz, zero_mul]
  rw [Agent25SpectralDet.refB_pf_block b u x hd hc hr hR hL 0]
  exact div_ne_zero hp (pfG_ne b x hR hL 0)

theorem actual_refB_units {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) : refB b l ≠ 0 ∧ refB b m ≠ 0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  exact ⟨actual_refB_nonzero b o.graph.physical l hd hc o.r o.Qunit
    o.refL o.gramL o.shiftL,
    actual_refB_nonzero b o.graph.physical m hd hc o.r o.Qunit
    o.refR o.gramR o.shiftR⟩

end
end Brent.Paper2.Nonlinear.Receiving.Agent37CubicIdentity
