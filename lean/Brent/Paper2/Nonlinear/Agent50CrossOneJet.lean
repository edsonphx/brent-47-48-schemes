import Brent.Paper2.Nonlinear.Agent38ComplementBindingClearing
import Brent.Paper2.Nonlinear.RulingDegree

/-! One-root first-jet closure for the actual C195-G polynomial.
After the two distinct graph zeros, only one first derivative is needed.
The result is valid in any common field containing the graph and moving
roots; no modular vanishing or characteristic-zero sampling is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent50CrossOneJet
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualCrossReduction ActualDonorCancellation
open Agent35CrossComplement
open PhysicalReference (refB)
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- A quadratic with two distinct roots has a constant quotient.
Its derivative at either root already determines that quotient. -/
theorem quadratic_one_jet (f : K[X]) (a z velocity : K)
    (hne : a ≠ z) (hv : velocity ≠ 0)
    (hdeg : f.natDegree ≤ 2)
    (ha : f.eval a = 0) (hz : f.eval z = 0)
    (hj : velocity * f.derivative.eval a = 0) : f = 0 := by
  obtain ⟨c, hc⟩ := RulingDegree.quadratic f a z hne hdeg ha hz
  have hd : f.derivative.eval a = (a-z)*c := by
    rw [hc, Polynomial.derivative_mul]
    simp [RulingDegree.rootPair, Polynomial.derivative_mul]
  rw [hd] at hj
  have hzc : (a-z)*c=0 := (mul_eq_zero.mp hj).resolve_left hv
  have hc0 : c=0 := (mul_eq_zero.mp hzc).resolve_left (sub_ne_zero.mpr hne)
  rw [hc,hc0,Polynomial.C_0,mul_zero]

/-- The normalized moving-root equation supplies the velocity unit
from the ruling denominator. No extra derivative unit is assumed. -/
theorem velocity_unit (a z cg D velocity : K)
    (hs : a+z= -cg) (hD : D≠0)
    (hroot : (2*a+cg)*velocity+D=0) : velocity≠0 := by
  intro hv
  apply hD
  simpa [hv] using hroot

/-- Exact matrix-valued vanishing for the already constructed
physical complementary-minor polynomial. Only the left graph jet
is required; the companion graph root needs just a value zero. -/
theorem physical_polynomial_zero (b : GraphBase K) (a z velocity : K)
    (hne : a≠z) (hv : velocity≠0)
    (ha : ∀ h g k : Fin 2,
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom a)=0)
    (hz : ∀ h g k : Fin 2,
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom z)=0)
    (hj : ∀ (h g k : Fin 2) (i j : Fin 4),
      velocity*(actualCommonPoly b h g k i j).derivative.eval a=0) :
    ∀ h g k : Fin 2, actualCommonPoly b h g k=0 := by
  intro h g k
  ext i j
  have hA := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i j) (ha h g k)
  have hZ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i j) (hz h g k)
  change (actualCommonPoly b h g k i j).eval a=0 at hA
  change (actualCommonPoly b h g k i j).eval z=0 at hZ
  change actualCommonPoly b h g k i j=0
  exact quadratic_one_jet _ a z velocity hne hv
    (actualCommonPoly_degree b h g k i j) hA hZ (hj h g k i j)

/-- Cancel the actual, fixed two-sided gauge only after the
nonzero scalar and both determinant units have been supplied. -/
theorem ungauge_zero (b : GraphBase K) (N : M8 (K:=K)) (s : Fin 2 → K)
    (hs : ∀ g, s g≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : ∀ g k : Fin 2,
      s g • blockAt (Om b.physical*(N*fixedGauge b)) g k=0) :
    N=0 := by
  have hB (g k : Fin 2) :
      blockAt (Om b.physical*(N*fixedGauge b)) g k=0 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i j) (h g k)
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hs g)
  have hM : Om b.physical*(N*fixedGauge b)=0 := by
    apply full_eq_of_blocks
    intro g k
    rw [hB]
    simp [blockAt]
  have hL := congrArg (fun M : M8 (K:=K) => inv (Om b.physical)*M) hM
  rw [← mul_assoc,inv_left _ hO,one_mul,mul_zero] at hL
  have hG := fixedGauge_unit b hR hO
  have hN := congrArg (fun M : M8 (K:=K) => M*inv (fixedGauge b)) hL
  rw [mul_assoc,inv_right _ hG,mul_one,zero_mul] at hN
  exact hN

/-- Both original pure axes vanish at any regular moving-root
point once the fixed physical common polynomial is identically
zero. The same cubic pivot is used via the existing right binding. -/
theorem axes_of_polynomial_zero {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hE : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c)
    (hE' : (ActualCubic.chartCoeff b m l).cdd=
      refB b l*(ActualCubic.chartCoeff b m l).c)
    (hP : ∀ h g k : Fin 2, actualCommonPoly b h g k=0) :
    (∀ h : Fin 2, leftMatrix b v l m h 0=0) ∧
    (∀ h : Fin 2, rightMatrix b v l m h 1=0) := by
  constructor
  · intro h
    apply ungauge_zero b _ (actualAxisFactor b l)
      (actualAxisFactor_unit o) hR hO
    intro g k
    have hh := actualCommonPoly_eval_left o h g k hR hO he hq hE
    rw [hP h g k] at hh
    simpa using hh.symm
  · intro h
    apply ungauge_zero b _ (actualAxisFactor b m)
      (actualAxisFactor_unit o.swapped) hR hO
    intro g k
    have hh := actualCommonPoly_eval_right o h g k hR hO he hq hE'
    rw [hP h g k] at hh
    simpa using hh.symm

/-- The two graph values and one normalized first jet close both
physical moving-root axes. No derivative at the second graph root
is required. -/
theorem axes_of_one_graph_jet {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hE : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c)
    (hE' : (ActualCubic.chartCoeff b m l).cdd=
      refB b l*(ActualCubic.chartCoeff b m l).c)
    (a z velocity : K) (hne : a≠z) (hv : velocity≠0)
    (ha : ∀ h g k : Fin 2,
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom a)=0)
    (hz : ∀ h g k : Fin 2,
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom z)=0)
    (hj : ∀ (h g k : Fin 2) (i j : Fin 4),
      velocity*(actualCommonPoly b h g k i j).derivative.eval a=0) :
    (∀ h : Fin 2, leftMatrix b v l m h 0=0) ∧
    (∀ h : Fin 2, rightMatrix b v l m h 1=0) :=
  axes_of_polynomial_zero o hR hO he hq hE hE'
    (physical_polynomial_zero b a z velocity hne hv ha hz hj)

end
end Brent.Paper2.Nonlinear.Receiving.Agent50CrossOneJet
