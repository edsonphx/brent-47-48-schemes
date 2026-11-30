import Brent.Paper2.Spectral.CharpolyLift
import Brent.Paper2.Spectral.ProjectorReduction
import Brent.Paper2.Spectral.Recovery

/-! Construct a complete ordered diagonalizing frame over a power
series ring from the actual simple-spectrum reduction. This is a
formal lifting theorem; it is not yet the etale finite-type chart
or the local-dimension transfer. -/
namespace Brent.Paper2.Spectral.CompleteEigenframe
open MvPowerSeries RootPolynomial AdicNewton

variable {σ k I : Type} [Field k] [Fintype σ]
  [Fintype I] [DecidableEq I]

theorem exists_frame (G : Matrix I I (Series σ k))
    (G₀ : Matrix I I k) (B₀ : (Matrix I I k)ˣ) (μ : I → k)
    (hred : G.map constantCoeff=G₀)
    (hdiag : (↑B₀⁻¹ : Matrix I I k)*G₀*(B₀ : Matrix I I k)=Matrix.diagonal μ)
    (hμ : Function.Injective μ) :
    ∃ (λ : I → Series σ k) (B : (Matrix I I (Series σ k))ˣ),
      (∀ i, constantCoeff (λ i)=μ i) ∧
      (∀ i j, i≠j → IsUnit (λ i-λ j)) ∧
      (B : Matrix I I (Series σ k)).map constantCoeff=(B₀ : Matrix I I k) ∧
      (↑B⁻¹ : Matrix I I (Series σ k))*G*(B : Matrix I I (Series σ k))=
        Matrix.diagonal λ := by
  classical
  obtain ⟨λ,hλ,hsep,_,hann⟩ :=
    CharpolyLift.lift_charpoly G G₀ B₀ μ hred hdiag hμ
  let d (i : I) := (omitted_eval_isUnit λ hsep i).unit
  let P (i : I) := operatorProjector G λ i (d i)
  let Bmark : Matrix I I (Series σ k) :=
    (B₀ : Matrix I I k).map MvPowerSeries.C
  have hBmark : Bmark.map constantCoeff=(B₀ : Matrix I I k) := by
    ext i j
    simp [Bmark]
  have hP : ∀ i, (P i).map constantCoeff=Projectors.projector B₀ i := by
    intro i
    exact ProjectorReduction.reduces_to_ordered constantCoeff G G₀ B₀ λ μ i
      (d i) hred hλ (omitted_eval_isUnit λ hsep i).unit_spec hdiag
  have hPe : ∀ i, G*P i=λ i • P i := by
    intro i
    rw [← Algebra.smul_def]
    exact operator_eigen G λ i (d i) hann
  have hunit : IsUnit (Eigenframe.basis P Bmark) :=
    Eigenframe.basis_isUnit_of_reduction constantCoeff
      (fun _ hu => isUnit_iff_constantCoeff.mpr hu) P Bmark B₀ hP hBmark
  let B := hunit.unit
  have hB : (B : Matrix I I (Series σ k))=Eigenframe.basis P Bmark := hunit.unit_spec
  refine ⟨λ,B,hλ,hsep,?_,?_⟩
  · rw [hB]
    exact Eigenframe.basis_reduction constantCoeff P Bmark B₀ hP hBmark
  · apply Eigenframe.diagonalize_basis
    rw [hB]
    exact Eigenframe.basis_eigen G Bmark λ P hPe

end Brent.Paper2.Spectral.CompleteEigenframe
