import Brent.Paper2.Nonlinear.Agent38ComplementBindingPolynomial

/-! Compatibility between the two distinct clearings of the
actual physical axis: the original Gram/Pfaffian clearing and
the fixed complementary-minor normalization. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualMixedCubic ActualAffineInverse ActualDonorCancellation ActualCrossReduction
open ActualOddRulingDegree (e pg e_root)
open PhysicalReference (refR refB rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem actual_clear_scalar_ne {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    e b (rulingRatio b) l*(ActualCubic.chartCoeff b l m).ccd*pg b l≠0 := by
  have hm := (actual_ruling_roots b v l m o.p0 o.sum o.prod).1
  have hD := rulingD_ne b (rulingRatio b) l m hm o.mobius
  have he : e b (rulingRatio b) l≠0 := by
    rw [e_root b (rulingRatio b) l m hm]
    exact mul_ne_zero hD (sub_ne_zero.mpr o.distinct.symm)
  have hp : pg b l≠0 := pfG_ne b l o.refL o.gramL 0
  exact mul_ne_zero (mul_ne_zero he hq) hp

theorem clearedAxis_zero_iff {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    Agent26CrossBoundary.clearedAxis b l m h=0 ↔
      leftMatrix b v l m h 0=0 := by
  have href : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  have hEq := Agent26CrossBoundary.clearedAxis_binding o h hq href he
  have hs := actual_clear_scalar_ne o hq
  constructor
  · intro hz
    rw [hz] at hEq
    have hm : Lfull b l*leftMatrix b v l m h 0=0 := by
      ext i j
      have hh := congrArg (fun M : M8 (K:=K) => M i j) hEq
      simp only [Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul] at hh ⊢
      exact (mul_eq_zero.mp hh.symm).resolve_left hs
    have hi := congrArg (fun M : M8 (K:=K) => inv (Lfull b l)*M) hm
    rw [← mul_assoc,inv_left _ o.gramL,one_mul,mul_zero] at hi
    exact hi
  · intro hz
    rw [hEq,hz,mul_zero,smul_zero]

/-- A graph-zero proof can use the original cleared numerator,
without introducing the new fixed gauge into the donor algebra. -/
theorem actualCommonPoly_zero_of_cleared {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hC195E : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c)
    (hz : Agent26CrossBoundary.clearedAxis b l m h=0) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0 := by
  have ha := (clearedAxis_zero_iff o h hR hO he hq).mp hz
  rw [actualCommonPoly_eval_left o h g k hR hO he hq hC195E,ha,zero_mul,mul_zero]
  simp [blockAt]

/-- The archived ruling rows use the determinant of refR, not
the determinant of the shifted donor block. The fixed reference
determinant is the precise conversion factor. -/
theorem actualAxisFactor_refDet (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x : K) (g : Fin 2) :
    (block (R b.physical 1) g).det*actualAxisFactor b x g=
      rulingD (rulingRatio b) x*(block (refR b x) g).det := by
  rw [actualAxisFactor,blockF_receiver b u hd hO x g]
  ring

theorem actualCommonPoly_eval_det_weighted {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hC195E : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c) :
    (block (R b.physical 1) g).det •
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      (rulingD (rulingRatio b) l*(block (refR b l) g).det) •
        blockAt (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k := by
  rw [actualCommonPoly_eval_left o h g k hR hO he hq hC195E,smul_smul,
    actualAxisFactor_refDet b o.graph.physical
      (donorRefUnit b o.graph.physical o.donor) hO l g]

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
