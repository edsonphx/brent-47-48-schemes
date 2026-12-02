import Brent.Paper2.Nonlinear.DonorEvenResolventData
import Brent.Paper2.Nonlinear.DonorDivisionSourceDegree

/-! Separate quartic source bounds for the reduced even donor residual.
The four graph coordinates remain arbitrary throughout the interpolation. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData EtaPolynomialFactorization
open DonorResolventSourceDegree DonorDivisionResidueQuotient DonorDivisionSourceDegree
open QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem quartic_sub {V : Type*} [AddCommGroup V] [Module K V]
    {f g : K → V} (hf : Quartic f) (hg : Quartic g) :
    Quartic (fun x => f x-g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    quartic_add hf (quartic_smul (-1 : K) hg)

theorem etaDen_first (p : Base K) :
    Quadratic (fun s => etaDen (sourceAt p s p.r)) := by
  refine ⟨![
    p.r*(p.T+1)*j5 p*denominatorPiece10 p,
    (p.A-p.T)*j12 p*denominatorPiece16 p+
      p.r^2*(p.A-p.T)*j13 p*denominatorPiece17 p,
    p.r*(p.T+1)*j6 p*denominatorPiece18 p],?_⟩
  intro s
  rw [etaDen_source]
  simp [QuarticMatrixSampling.quadratic,smul_eq_mul] <;> ring

theorem etaDen_second (p : Base K) :
    Quadratic (fun r => etaDen (sourceAt p p.s r)) := by
  refine ⟨![
    p.s*(p.A-p.T)*j12 p*denominatorPiece16 p,
    (p.T+1)*j5 p*denominatorPiece10 p+
      p.s^2*(p.T+1)*j6 p*denominatorPiece18 p,
    p.s*(p.A-p.T)*j13 p*denominatorPiece17 p],?_⟩
  intro r
  rw [etaDen_source]
  simp [QuarticMatrixSampling.quadratic,smul_eq_mul] <;> ring

theorem residue_first_quartic (p : Base K) :
    Quartic (fun s => residue (sourceAt p s p.r)) := by
  have hp0 := pencil_first p 0
  have hp1 := pencil_first p 1
  have hq0 := quotient_first_quadratic p 0
  have hq1 := quotient_first_quadratic p 1
  exact quartic_sub
    (quartic_sub
      (quartic_sub
        (quartic_smul (p.A*p.w*cgDen p) (quartic_of_mul hq0 hp0))
        (quartic_smul (p.A*p.w*cgNum p) (quartic_of_mul hq0 hp1)))
      (quartic_smul (p.A*(p.w+p.z)*cgDen p) (quartic_of_mul hq1 hp1)))
    (quartic_smul (reducedScale p) (quartic_of_smul (etaDen_first p) hp1))

theorem residue_second_quartic (p : Base K) :
    Quartic (fun r => residue (sourceAt p p.s r)) := by
  have hp0 := pencil_second p 0
  have hp1 := pencil_second p 1
  have hq0 := quotient_second_quadratic p 0
  have hq1 := quotient_second_quadratic p 1
  exact quartic_sub
    (quartic_sub
      (quartic_sub
        (quartic_smul (p.A*p.w*cgDen p) (quartic_of_mul hq0 hp0))
        (quartic_smul (p.A*p.w*cgNum p) (quartic_of_mul hq0 hp1)))
      (quartic_smul (p.A*(p.w+p.z)*cgDen p) (quartic_of_mul hq1 hp1)))
    (quartic_smul (reducedScale p) (quartic_of_smul (etaDen_second p) hp1))

theorem residue_zero_of_grid (p : Base K)
    (hq : ∀ i j : Fin 5, residue (sourceAt p (nodes i) (nodes j))=0) :
    residue p=0 := by
  have hx (r : K) : Quartic (fun s => residue (sourceAt p s r)) :=
    residue_first_quartic (sourceAt p p.s r)
  have hy (s : K) : Quartic (fun r => residue (sourceAt p s r)) :=
    residue_second_quartic (sourceAt p s p.r)
  have hz := zero_of_separate_quartic
    (fun s r => residue (sourceAt p s r)) hx hy hq p.s p.r
  simpa only [sourceAt_self] using hz

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
