import Brent.Paper2.RestrictedTangents.External.StationaryCompletion
import Brent.Paper2.RestrictedDimensions.Saturation.DerivativeRank
import Brent.Paper2.RestrictedDimensions.RankInput

/-! Source binding at the two rational LWH marks. The integer-scaled
Jacobian and the genuine rational differential have the same kernel.
The scalings are actual connected-symmetry directions. The four core
velocities are differentiated from the exact transported surfaces. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

abbrev RatV := Variable Vertex (Fin 48)

def numberRat : (RatV → Rat) →ₗ[Rat] Numbered Rat where
  toFun v x := v ((variableNumber 48).symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unnumberRat : Numbered Rat →ₗ[Rat] (RatV → Rat) where
  toFun v x := v (variableNumber 48 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem unnumber_number_rat (v : RatV → Rat) :
    unnumberRat (numberRat v) = v := by
  funext x
  exact congrArg v ((variableNumber 48).symm_apply_apply x)

@[simp] theorem number_unnumber_rat (v : Numbered Rat) :
    numberRat (unnumberRat v) = v := by
  funext x
  exact congrArg v ((variableNumber 48).apply_symm_apply x)

def ratMark (i : Fin 2) : Dec Rat :=
  point Lwh.family (RestrictedDimensions.specialParameter i)

def ratKernel (i : Fin 2) : Submodule Rat (Numbered Rat) :=
  LinearMap.ker (differential (ratMark i) ∘ₗ unnumberRat)

def markGauge (i : Fin 2) : Gauge :=
  if i = 0 then QuarterBasis.gauge else TwoBasis.gauge

theorem ratMark_solves (i : Fin 2) : (ratMark i).Solves :=
  RestrictedDimensions.marked_solves i

private theorem lwh_u_degree (a : Entry) (s : Terms) :
    (Lwh.family.u a s).length ≤ 3 := by
  rcases a with ⟨j,k⟩
  have h : ∀ s : Terms, (Lwh.family.u (j,k) s).length ≤ 3 := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  exact h s

private theorem lwh_v_degree (a : Entry) (s : Terms) :
    (Lwh.family.v a s).length ≤ 3 := by
  rcases a with ⟨j,k⟩
  have h : ∀ s : Terms, (Lwh.family.v (j,k) s).length ≤ 3 := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  exact h s

private theorem lwh_w_degree (a : Entry) (s : Terms) :
    (Lwh.family.w a s).length ≤ 3 := by
  rcases a with ⟨j,k⟩
  have h : ∀ s : Terms, (Lwh.family.w (j,k) s).length ≤ 3 := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  exact h s

theorem markPoint_u (i : Fin 2) (s : Terms) (a : Entry) :
    ((markPoint i).u s a : Rat) =
      (RestrictedDimensions.markScale i : Rat) * (ratMark i).u s a :=
  RestrictedDimensions.specialNumerator_binding i _ (lwh_u_degree a s)

theorem markPoint_v (i : Fin 2) (s : Terms) (a : Entry) :
    ((markPoint i).v s a : Rat) =
      (RestrictedDimensions.markScale i : Rat) * (ratMark i).v s a :=
  RestrictedDimensions.specialNumerator_binding i _ (lwh_v_degree a s)

theorem markPoint_w (i : Fin 2) (s : Terms) (a : Entry) :
    ((markPoint i).w s a : Rat) =
      (RestrictedDimensions.markScale i : Rat) * (ratMark i).w s a :=
  RestrictedDimensions.specialNumerator_binding i _ (lwh_w_degree a s)

theorem ambientJacobian_rat (i : Fin 2) (e : Fin 4096) (x : Fin 2304) :
    (ambientJacobian (markPoint i) e x : Rat) =
      (RestrictedDimensions.markScale i : Rat)^2 *
        (ratMark i).jacobianColumn ((variableNumber 48).symm x)
          (equationNumber.symm e).1 (equationNumber.symm e).2.1
          (equationNumber.symm e).2.2 := by
  let y := (variableNumber 48).symm x
  let abc := equationNumber.symm e
  change ((markPoint i).jacobianColumn y abc.1 abc.2.1 abc.2.2 : Rat) = _
  rcases y with ⟨s,m,a⟩
  rcases abc with ⟨b,c,d⟩
  cases m with
  | u => by_cases h : a=b <;>
      simp [Decomposition.jacobianColumn_eq,h,markPoint_v,markPoint_w] <;> ring
  | v => by_cases h : a=c <;>
      simp [Decomposition.jacobianColumn_eq,h,markPoint_u,markPoint_w] <;> ring
  | w => by_cases h : a=d <;>
      simp [Decomposition.jacobianColumn_eq,h,markPoint_u,markPoint_v] <;> ring

theorem ambientAction_rat (i : Fin 2) (v : Numbered Rat) (e : Fin 4096) :
    ((ambientJacobian (markPoint i)).map (Int.castRingHom Rat)).mulVecLin v e =
      (RestrictedDimensions.markScale i : Rat)^2 *
        differential (ratMark i) (unnumberRat v) (equationNumber.symm e) := by
  change (∑ x : Fin 2304, (ambientJacobian (markPoint i) e x : Rat) * v x) = _
  simp_rw [ambientJacobian_rat,mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← (variableNumber 48).sum_comp (fun x : Fin 2304 =>
    (ratMark i).jacobianColumn ((variableNumber 48).symm x)
      (equationNumber.symm e).1 (equationNumber.symm e).2.1
      (equationNumber.symm e).2.2 * v x)]
  simp only [Equiv.symm_apply_apply]
  rfl

theorem markScale_nonzero (i : Fin 2) : (RestrictedDimensions.markScale i : Rat) ≠ 0 := by
  fin_cases i <;> norm_num [RestrictedDimensions.markScale]

theorem ratKernel_int (i : Fin 2) (v : Numbered Rat) :
    v ∈ ratKernel i ↔ v ∈ LinearMap.ker
      ((ambientJacobian (markPoint i)).map (Int.castRingHom Rat)).mulVecLin := by
  simp only [ratKernel,LinearMap.mem_ker,LinearMap.comp_apply]
  constructor
  · intro h
    funext e
    rw [ambientAction_rat,h]
    simp
  · intro h
    funext e
    have he := congrFun h (equationNumber e)
    rw [ambientAction_rat,Equiv.symm_apply_apply,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (markScale_nonzero i))

theorem numbered_tangent (i : Fin 2) (v : RatV → Rat)
    (hv : v ∈ LinearMap.ker (differential (ratMark i))) :
    numberRat v ∈ ratKernel i := by
  change differential (ratMark i) (unnumberRat (numberRat v)) = 0
  rw [unnumber_number_rat]
  exact LinearMap.mem_ker.mp hv

theorem rational_quartet_injective (i : Fin 2) (k : Fin 4)
    (F : Finset Terms) (hF : F ∈ quartets k)
    (v : Numbered Rat) (hv : v ∈ ratKernel i)
    (hz : ∀ x, constrained (markGauge i) F x → v x = 0) : v = 0 := by
  have h := (mem_constrained_kernel (markPoint i) (markGauge i) F v).mpr
    ⟨(ratKernel_int i v).mp hv,hz⟩
  fin_cases i
  · exact quarter_rational_zero k F hF v h
  · exact two_rational_zero k F hF v h

def ratRawScale (i : Fin 2) (z : ScalingIndex) : Numbered Rat :=
  numberRat (Orbit.coefficient (ratMark i) (SymmetryClassification.termIndex z.1 z.2))

def ratGaugeValue (i : Fin 2) (z : ScalingIndex) : Rat :=
  (ratMark i).coordinates ((variableNumber 48).symm (gaugeCoord (markGauge i) z))

def ratScale (i : Fin 2) (z : ScalingIndex) : Numbered Rat :=
  fun x => ratRawScale i z x / ratGaugeValue i z

theorem term_scalar (s t : Terms) (m n : Fin 2) :
    Orbit.scalarDirection (R:=Rat) (SymmetryClassification.termIndex s m) t n =
      if s=t ∧ m=n then 1 else 0 := by
  have h0 : ((SymmetryClassification.termIndex s m).val-48)/2 = s.val := by
    change (48+2*s.val+m.val-48)/2 = s.val
    omega
  have h1 : ((SymmetryClassification.termIndex s m).val-48)%2 = m.val := by
    change (48+2*s.val+m.val-48)%2 = m.val
    omega
  have hg : 48 ≤ (SymmetryClassification.termIndex s m).val := by
    change 48 ≤ 48+2*s.val+m.val
    omega
  simp only [Orbit.scalarDirection,hg,true_and,h0,h1,Fin.val_inj]

theorem rawScale_gauge (i : Fin 2) (z z' : ScalingIndex) :
    ratRawScale i z (gaugeCoord (markGauge i) z') =
      if z=z' then ratGaugeValue i z' else 0 := by
  rcases z with ⟨s,m⟩
  rcases z' with ⟨t,n⟩
  have hlt : ¬ (SymmetryClassification.termIndex s m).val < 48 := by
    change ¬ 48+2*s.val+m.val < 48
    omega
  fin_cases m <;> fin_cases n <;> by_cases h : s=t <;>
    simp [ratRawScale,ratGaugeValue,numberRat,gaugeCoord,Orbit.coefficient,
      hlt,term_scalar,h,Decomposition.coordinates]

theorem ratGaugeValue_nonzero (i : Fin 2) : ∀ z, ratGaugeValue i z ≠ 0 := by
  fin_cases i <;> decide +kernel

theorem ratScale_pivot (i : Fin 2) (z z' : ScalingIndex) :
    ratScale i z (gaugeCoord (markGauge i) z') = if z=z' then 1 else 0 := by
  rw [ratScale,rawScale_gauge]
  by_cases h : z=z'
  · subst z'
    simp [ratGaugeValue_nonzero]
  · simp [h]

theorem ratScale_mem (i : Fin 2) (z : ScalingIndex) :
    ratScale i z ∈ ratKernel i := by
  have h := numbered_tangent i _
    (BinaryScheme.coefficient_mem_tangent (ratMark i) (ratMark_solves i)
      (SymmetryClassification.termIndex z.1 z.2))
  change ratRawScale i z ∈ ratKernel i at h
  have he : ratScale i z = (ratGaugeValue i z)⁻¹ • ratRawScale i z := by
    funext x
    simp [ratScale,div_eq_mul_inv,mul_comm]
  rw [he]
  exact Submodule.smul_mem _ _ h

theorem ratScale_support (i : Fin 2) (z : ScalingIndex) (x : Fin 2304)
    (hx : coordinateTerm x ≠ z.1) : ratScale i z x = 0 := by
  rcases z with ⟨s,m⟩
  rw [← coordinateTerm_binding] at hx
  rcases he : (variableNumber 48).symm x with ⟨t,n,a,b⟩
  simp only [he] at hx
  have hlt : ¬ (SymmetryClassification.termIndex s m).val < 48 := by
    change ¬ 48+2*s.val+m.val < 48
    omega
  cases n <;>
    simp [ratScale,ratRawScale,numberRat,he,Orbit.coefficient,hlt,term_scalar,Ne.symm hx]

def ratChart (i : Fin 2) (c : Fin 4) : Numbered Rat :=
  numberRat (Transverse.chartVelocity c (RestrictedDimensions.specialParameter i)).coordinates

theorem ratChart_stationary (i : Fin 2) (c : Fin 4) :
    stationaryK externalTerms (ratChart i c) := by
  intro x hx
  rw [← coordinateTerm_binding] at hx
  rcases he : (variableNumber 48).symm x with ⟨s,m,a⟩
  simp only [he] at hx
  have hsub : RestrictedDimensions.support c ⊆ core := by
    fin_cases c <;> decide +kernel
  have hn : s ∉ RestrictedDimensions.support c := fun h => (Finset.mem_sdiff.mp hx).2 (hsub h)
  change (Transverse.chartVelocity c (RestrictedDimensions.specialParameter i : Rat)).coordinates
    ((variableNumber 48).symm x) = 0
  rw [he,RestrictedDimensions.Saturation.chartVelocity_binding]
  cases m <;> simp [Transverse.transportVelocity,Transverse.zeroPoint,patch,hn,Decomposition.coordinates]

theorem ratChart_tangent (i : Fin 2) (c : Fin 4) :
    ratChart i c ∈ ratKernel i := by
  let t : Rat := RestrictedDimensions.specialParameter i
  let ht : t ≠ 0 := RestrictedDimensions.specialParameter_ne i
  let P := RestrictedDimensions.Saturation.normalizedFamily Rat c t ht
  let f := germJet Rat 143 RestrictedDimensions.Saturation.hIndex
  let q := P.map f
  have hsol : P.Solves :=
    RestrictedDimensions.Saturation.chartFamily_solves Rat _ _ _ c t ht
  have hres : P.map (residue Rat 143) = ratMark i :=
    RestrictedDimensions.Saturation.chartFamily_residue Rat _ _ _ c t ht
  have hbase : q.constantPart = ratMark i := by
    calc
      q.constantPart = P.map (residue Rat 143) := by
        apply point_eq <;> intro s a <;>
          exact RestrictedDimensions.Saturation.germJet_fst Rat _ _
      _ = ratMark i := hres
  have hq : q.Solves := Decomposition.solves_map f hsol
  have hder : q.tangentPart.coordinates =
      (Transverse.chartVelocity c t).coordinates := by
    funext x
    have h := RestrictedDimensions.Saturation.normalized_h_derivative Rat c t ht x
    rcases x with ⟨s,m,a⟩
    cases m <;> exact h
  apply numbered_tangent
  rw [← hder,LinearMap.mem_ker]
  funext e
  change (∑ x, (ratMark i).jacobianColumn x e.1 e.2.1 e.2.2 *
    q.tangentPart.coordinates x) = 0
  simp_rw [mul_comm ((ratMark i).jacobianColumn _ _ _ _)]
  rw [← Decomposition.jacobianEntry_eq_sum,← hbase]
  exact q.tangent_satisfies_differential hq e.1 e.2.1 e.2.2

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.ratKernel_int
#print axioms Brent.Paper2.RestrictedTangents.External.rational_quartet_injective
#print axioms Brent.Paper2.RestrictedTangents.External.ratChart_tangent
