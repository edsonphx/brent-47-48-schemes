import Brent.Paper2.Nonlinear.ParityEtaCoefficients

/-! Involutivity of the scalar receiving correction under the exact
physical parity map. The trace and pair coefficients are built from
the original boundary row and original eta matrix.
-/
namespace Brent.Paper2.Nonlinear.Receiving.ParityCorrectionInvolution
open PhysicalSource GraphReflection DonorDivisionBoundary
open EtaDivisionData ParityBoundaryCoefficients ParityEtaCoefficients
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def parityPair (p : Base K) : K :=
  scalarA (parityInvolution p)*etaValue p 0 0 +
    scalarC (parityInvolution p)*etaValue p 1 0

/-- The boundary row and eta column transform contragrediently. -/
theorem parityPair_transport (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) :
    parityTrace p * parityPair (parityInvolution p) = parityPair p := by
  have hz' : (parityInvolution p).z+1 ≠ 0 := by
    rw [parityInvolution_z1 p hz]
    exact inv_ne_zero hz
  have hx' : xN (parityInvolution p) ≠ 0 := by
    rw [xN_transform p hz]
    exact div_ne_zero hy (pow_ne_zero 3 hz)
  have hl' : lvN (parityInvolution p) ≠ 0 := by
    rw [lvN_transform p hz]
    exact div_ne_zero (neg_ne_zero.mpr hF) (pow_ne_zero 8 hz)
  have hF' : F (parityInvolution p) ≠ 0 := by
    rw [F_transform p hz]
    exact div_ne_zero (neg_ne_zero.mpr hl) (pow_ne_zero 8 hz)
  have hy' : ON (parityInvolution p) 1 0 ≠ 0 := by
    rw [ON_transform p hz]
    change ((p.z+1)^3)⁻¹*xN p ≠ 0
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 3 hz)) hx
  have hr0 := scalar_row_first (parityInvolution p) hz' ha hx' hl' hF' hy'
  have hr1 := scalar_row_second (parityInvolution p) hz' hl' hF'
  rw [parityInvolution_twice p hz] at hr0 hr1
  have hc0 := column_first p hz ha hl hF hy he he'
  have hc1 := column_second p hz ha hx hl hF hy he he'
  unfold parityPair
  rw [parityInvolution_twice p hz]
  linear_combination scalarA p*hc0 + scalarC p*hc1 -
    etaValue p 0 0*hr0 - etaValue p 1 0*hr1

theorem parityPair_transform (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) :
    parityPair (parityInvolution p) = parityPair p / parityTrace p := by
  apply (eq_div_iff (parityTrace_ne_zero p hz ha hx hl hF hy he he')).mpr
  linear_combination parityPair_transport p hz ha hx hl hF hy he he'

def parameterScale (p : Base K) (t : K) : K := 1-parityPair p*t
def transformedParameter (p : Base K) (t : K) : K :=
  -(parityTrace p*t)/parameterScale p t

/-- The normalization denominator becomes its original inverse. -/
theorem parameterScale_transform (p : Base K) (t : K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) (hk : parameterScale p t ≠ 0) :
    parameterScale (parityInvolution p) (transformedParameter p t) =
      (parameterScale p t)⁻¹ := by
  have hE := parityTrace_ne_zero p hz ha hx hl hF hy he he'
  rw [parameterScale, transformedParameter,
    parityPair_transform p hz ha hx hl hF hy he he']
  unfold parameterScale at hk ⊢
  field_simp [hE, hk] <;> ring

/-- The free receiving correction parameter returns exactly after
the two physical parity changes. -/
theorem transformedParameter_twice (p : Base K) (t : K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) (hk : parameterScale p t ≠ 0) :
    transformedParameter (parityInvolution p) (transformedParameter p t) = t := by
  have hE := parityTrace_ne_zero p hz ha hx hl hF hy he he'
  rw [transformedParameter,
    parityTrace_involution p hz ha hx hl hF hy he he',
    parameterScale_transform p t hz ha hx hl hF hy he he' hk,
    transformedParameter]
  field_simp [hE, hk] <;> ring

end Brent.Paper2.Nonlinear.Receiving.ParityCorrectionInvolution
