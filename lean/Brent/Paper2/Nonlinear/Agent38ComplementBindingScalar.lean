import Brent.Paper2.Nonlinear.Agent35CrossComplementReferenceGauge

/-! Physical scalar normalization for C195-G.  The same rho is
computed from the frozen source at either moving root.  In
particular the refB unit follows from the actual alternating
fixedK, not from a new scalar hypothesis. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualMixedCubic ActualAffineInverse ActualDonorCancellation ActualCrossReduction ActualNumerators
open PhysicalReference (refR refB)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem physicalRho_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (g : Fin 2) : physicalRho b g ≠ 0 := by
  have hK := block_det_ne _ (fixedK_even b hd hR hO)
    (fixedK_unit b hd hQ hR hO) g
  have hs := fixedK_block_skew b u hd hc hr hR hO g
  have hdet := SkewProduct.pfaffian_square (entries (block (fixedK b) g))
  rw [← skew_of_transpose _ hs,SmallDet.det4_eq] at hdet
  have hp : pf (block (fixedK b) g) ≠ 0 := by
    intro hz
    apply hK
    change (block (fixedK b) g).det = pf (block (fixedK b) g)^2 at hdet
    rw [hdet,hz]
    norm_num
  exact mul_ne_zero hp (SpectralCofactorTraceBinding.omega_pf_unit b hO g)

theorem actual_refB_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hx : (refR b x).det ≠ 0) (hL : (Lfull b x).det ≠ 0) :
    refB b x ≠ 0 := by
  intro hz
  have h := rho_refB b u x hd hc hr hR hO hx hL 0
  rw [hz,mul_zero] at h
  exact physicalRho_unit b u hd hc hr hQ hR hO 0 h.symm

/-- Exact subtraction normalization, independently of C195-E:
both sides use the same physical Pfaffian product at the two roots.
The cubic relation is needed to identify the subtraction multiplier,
not to prove this normalization. -/
theorem actual_archive_subtraction_scalar {b : GraphBase K}
    {v : Input K} {l m : K} (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (g : Fin 2) :
    blockF b l g *
      ((mixRight (EtaArchive.actualSource b) l m 0 / refB b m) * refB b l) *
      (m-l) = (Ec b-l*Ea b)*blockF b m g := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hb := actual_refB_unit b o.graph.physical hd hc o.r o.Qunit hR hO
    m o.refR o.gramR
  calc
    _ = (blockF b l g*refB b l) *
        ((mixRight (EtaArchive.actualSource b) l m 0 / refB b m)*(m-l)) := by ring
    _ = (blockF b m g*refB b m) *
        ((mixRight (EtaArchive.actualSource b) l m 0 / refB b m)*(m-l)) := by
      rw [rho_refB b o.graph.physical l hd hc o.r hR hO o.refL o.gramL g,
        rho_refB b o.graph.physical m hd hc o.r hR hO o.refR o.gramR g]
    _ = _ := by
      rw [mixRight_scalar b l m o.distinct]
      field_simp [hb,sub_ne_zero.mpr o.distinct.symm] <;> ring

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
