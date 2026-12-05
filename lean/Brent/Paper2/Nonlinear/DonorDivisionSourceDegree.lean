import Brent.Paper2.Nonlinear.DonorDivisionResidueQuotient
import Brent.Paper2.Nonlinear.DonorResolventSourceDegree
import Brent.Paper2.Nonlinear.QuarticMatrixSampling

/-! Separate source degree bounds for the original donor-division residue.
The four physical graph coordinates are not specialized. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionSourceDegree
open PhysicalSource DonorDivisionPolynomial DonorDivisionBoundary GraphReflection EtaDivisionData
open DonorResolventSourceDegree DonorDivisionResidueQuotient
open QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem sourceAt_A (p : Base K) (s r : K) : (sourceAt p s r).A=p.A := rfl
private theorem sourceAt_T (p : Base K) (s r : K) : (sourceAt p s r).T=p.T := rfl
private theorem sourceAt_s (p : Base K) (s r : K) : (sourceAt p s r).s=s := rfl
private theorem sourceAt_r (p : Base K) (s r : K) : (sourceAt p s r).r=r := rfl
private theorem sourceAt_z (p : Base K) (s r : K) : (sourceAt p s r).z=p.z := rfl
private theorem sourceAt_w (p : Base K) (s r : K) : (sourceAt p s r).w=p.w := rfl
private theorem f10_sourceAt (p : Base K) (s r : K) : f10P (sourceAt p s r)=f10P p := rfl
private theorem f16_sourceAt (p : Base K) (s r : K) : f16P (sourceAt p s r)=f16P p := rfl
private theorem f17_sourceAt (p : Base K) (s r : K) : f17P (sourceAt p s r)=f17P p := rfl
private theorem f18_sourceAt (p : Base K) (s r : K) : f18P (sourceAt p s r)=f18P p := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pencil_first (p : Base K) (h : Fin 4) :
    Quadratic (fun s => DonorPolynomial.P (sourceAt p s p.r) h) := by
  refine ⟨coefficientsOfThree (fun s => DonorPolynomial.P (sourceAt p s p.r) h),?_⟩
  intro s
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [coefficientsOfThree,QuarticMatrixSampling.quadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> field_simp <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eta_first (p : Base K) :
    Quadratic (fun s => etaNumer (sourceAt p s p.r)) := by
  refine ⟨coefficientsOfThree (fun s => etaNumer (sourceAt p s p.r)),?_⟩
  intro s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficientsOfThree,QuarticMatrixSampling.quadratic,etaNumer,
      sourceAt_A,sourceAt_T,sourceAt_s,sourceAt_r,sourceAt_z,sourceAt_w,
      f10_sourceAt,f16_sourceAt,f17_sourceAt,f18_sourceAt,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> field_simp <;> ring

theorem quotient_first_quadratic (p : Base K) (d : Fin 2) :
    Quadratic (fun s => DonorResolventSourcePolynomial.quotient (sourceAt p s p.r) d) :=
  ⟨firstCoefficients p d,fun s => quotient_first p d s⟩

theorem residue_first_quartic (p : Base K) (h : Fin 2) :
    Quartic (fun s => residueQuotient (sourceAt p s p.r) h) := by
  have hp2 := pencil_first p 2
  have hp3 := pencil_first p 3
  have ho := quadratic_add (quadratic_smul (oddAN p h 0) hp2)
    (quadratic_smul (oddAN p h 1) hp3)
  have hc := quadratic_add (quadratic_smul (cNumer p h 0) hp2)
    (quadratic_smul (cNumer p h 1) hp3)
  have he0 := quadratic_entry (eta_first p) h 0
  have he1 := quadratic_entry (eta_first p) h 1
  exact quartic_add
    (quartic_add
      (quartic_smul (p.A*p.w) (quartic_of_mul (quotient_first_quadratic p 0) ho))
      (quartic_smul (p.w+p.z) (quartic_of_mul (quotient_first_quadratic p 1) hc)))
    (quartic_smul (reducedScale p)
      (quartic_add (quartic_of_smul he0 hp2) (quartic_of_smul he1 hp3)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pencil_second (p : Base K) (h : Fin 4) :
    Quadratic (fun r => DonorPolynomial.P (sourceAt p p.s r) h) := by
  refine ⟨coefficientsOfThree (fun r => DonorPolynomial.P (sourceAt p p.s r) h),?_⟩
  intro r
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [coefficientsOfThree,QuarticMatrixSampling.quadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> field_simp <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eta_second (p : Base K) :
    Quadratic (fun r => etaNumer (sourceAt p p.s r)) := by
  refine ⟨coefficientsOfThree (fun r => etaNumer (sourceAt p p.s r)),?_⟩
  intro r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficientsOfThree,QuarticMatrixSampling.quadratic,etaNumer,
      sourceAt_A,sourceAt_T,sourceAt_s,sourceAt_r,sourceAt_z,sourceAt_w,
      f10_sourceAt,f16_sourceAt,f17_sourceAt,f18_sourceAt,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> field_simp <;> ring

theorem quotient_second_quadratic (p : Base K) (d : Fin 2) :
    Quadratic (fun r => DonorResolventSourcePolynomial.quotient (sourceAt p p.s r) d) :=
  ⟨secondCoefficients p d,fun r => quotient_second p d r⟩

theorem residue_second_quartic (p : Base K) (h : Fin 2) :
    Quartic (fun r => residueQuotient (sourceAt p p.s r) h) := by
  have hp2 := pencil_second p 2
  have hp3 := pencil_second p 3
  have ho := quadratic_add (quadratic_smul (oddAN p h 0) hp2)
    (quadratic_smul (oddAN p h 1) hp3)
  have hc := quadratic_add (quadratic_smul (cNumer p h 0) hp2)
    (quadratic_smul (cNumer p h 1) hp3)
  have he0 := quadratic_entry (eta_second p) h 0
  have he1 := quadratic_entry (eta_second p) h 1
  exact quartic_add
    (quartic_add
      (quartic_smul (p.A*p.w) (quartic_of_mul (quotient_second_quadratic p 0) ho))
      (quartic_smul (p.w+p.z) (quartic_of_mul (quotient_second_quadratic p 1) hc)))
    (quartic_smul (reducedScale p)
      (quartic_add (quartic_of_smul he0 hp2) (quartic_of_smul he1 hp3)))

theorem quotient_zero_of_grid (p : Base K) (h : Fin 2)
    (hq : ∀ i j : Fin 5,
      residueQuotient (sourceAt p (nodes i) (nodes j)) h=0) :
    residueQuotient p h=0 := by
  have hx (r : K) :
      Quartic (fun s => residueQuotient (sourceAt p s r) h) :=
    residue_first_quartic (sourceAt p p.s r) h
  have hy (s : K) :
      Quartic (fun r => residueQuotient (sourceAt p s r) h) :=
    residue_second_quartic (sourceAt p s p.r) h
  have hz := zero_of_separate_quartic
    (fun s r => residueQuotient (sourceAt p s r) h) hx hy hq p.s p.r
  simpa only [sourceAt_self] using hz

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionSourceDegree
