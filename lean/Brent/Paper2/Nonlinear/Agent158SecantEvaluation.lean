import Brent.Paper2.Nonlinear.Agent137GraphCertificateSecants
import Brent.Paper2.Nonlinear.Agent128GraphPlaneClosure

/-! Agent 122: evaluate the actual physical cross numerator at all six
characteristic-zero secant points.

The secant parameters (a,t) are sent through the exact C192 map
planeInput.  The two polynomial evaluation coordinates are then
v.a + v.b*l and v.a + v.b*m.  Importantly, the coefficient matrix
leftMatrix is built from the fixed source diagonalInput; only its
evaluation point moves.  Thus this theorem does not silently replace
the source coefficients by coefficients recomputed at a secant.

The only pointwise hypotheses are the regularity/open conditions
needed by the already-proved physical graph transport.  No physical
cross zero or reduced-polynomial zero is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent158SecantEvaluation

open Agent27RankSource
open PhysicalSource GraphReflection CubicBalance
open Agent70GraphAxisCertificate ActualCrossReduction ActualNumerators
open PhysicalReference
open Agent137GraphCertificate

noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- For each of the six exact cubic samples, the true physical
five-term cross numerator vanishes at the corresponding transported
root coordinates.  Its coefficients remain those of the original
fixed-source left matrix. -/
theorem six_sample_physical_cross_numerators
    {l m : K}
    (o : OpenChart base (diagonalInput base) l m)
    (hccd : (ActualCubic.chartCoeff base l m).ccd ≠ 0)
    (hR : (R base.physical 1).det ≠ 0)
    (hO : (Om base.physical).det ≠ 0)
    (hreg : ∀ i : Fin 6,
      planeD base (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2 ≠ 0 ∧
      planeDt base (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2 ≠ 0 ∧
      planeLg base (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2 ≠ 0 ∧
      GraphOpen (movedBase base
        (samples base.z (gauge base).h (gauge base).d i).1
        (samples base.z (gauge base).h (gauge base).d i).2))
    (hd : ∀ i : Fin 6,
      DonorAlgebra.delta
        (movedBase base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).physical ≠ 0)
    (hH : ∀ i : Fin 6,
      (refR base l +
        ((planeInput base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).a +
         (planeInput base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).b*l) •
          refU base l).det ≠ 0) :
    ∀ i : Fin 6, ∀ h : Fin 2,
      evalFive (leftMatrix base (diagonalInput base) l m h)
        ((planeInput base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).a +
         (planeInput base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).b*l)
        ((planeInput base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).a +
         (planeInput base
          (samples base.z (gauge base).h (gauge base).d i).1
          (samples base.z (gauge base).h (gauge base).d i).2).b*m) = 0 := by
  intro i h
  let p := samples base.z (gauge base).h (gauge base).d i
  have hpCurve :
      onCurve base.z (gauge base).h (gauge base).d p :=
    (actual_sample_certificate 0).1 i
  have hp : planePhi base p.1 p.2 = 0 := by
    simpa [p, onCurve, planePhi] using hpCurve
  rcases hreg i with ⟨hu, ht, hl, hg⟩
  exact graph_plane_reduced_cross o p.1 p.2 hu ht hl hp hg (hd i)
    (hH i) hccd hR hO h

end
end Brent.Paper2.Nonlinear.Receiving.Agent158SecantEvaluation
