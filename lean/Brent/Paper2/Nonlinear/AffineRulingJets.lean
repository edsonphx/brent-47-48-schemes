import Brent.Paper2.Nonlinear.ActualOddJetTransport

/-! Exact first jet of the pole-cleared affine ruling numerator.
The derivative is the actual slope of the source pencil, not an
independently interpolated coefficient. -/
namespace Brent.Paper2.Nonlinear.Receiving.AffineRulingJets
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualOddJetTransport FirstJetPath
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def slope (b : GraphBase K) (p : K) (h : Fin 2) : M8 (K:=K) :=
  rulingF b p 1 h-rulingF b p 0 h

theorem fPoly_derivative (b : GraphBase K) (p x : K) (h : Fin 2)
    (i j : Fin 8) :
    (fPoly b p h i j).derivative.eval x=slope b p h i j := by
  simp [fPoly,affinePoly,slope,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Polynomial.derivative_add,
    Polynomial.derivative_mul]

theorem rulingF_jet (b : GraphBase K) (p x v : K) (h : Fin 2) :
    matrixJet (fPoly b p h) x v=
      dj (rulingF b p x h) (v • slope b p h) := by
  unfold matrixJet
  rw [eval_fPoly]
  congr 1
  ext i j
  rw [fPoly_derivative]
  simp [Matrix.smul_apply,smul_eq_mul]

theorem rulingF_slope_explicit (b : GraphBase K) (p : K) (h : Fin 2) :
    slope b p h=
      ((p*cg b.physical+b.A*p^2-1)*Ec b) •
        (Lrow b 1*R b.physical (ActualNumerators.oddIndex h))+
      Lrow b 0*((-1 : K) • Ba b h-p • Bc b h)+
      Lrow b 1*((-1+cg b.physical*p) • Bc b h-
        (b.A*p) • Ba b h) := by
  simp only [slope,rulingF,rulingN,rulingD,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,
    smul_smul,add_smul,sub_smul,zero_mul,mul_zero,add_zero,mul_one,
    zero_smul,one_smul]
  module

/-- The root-coordinate jet has the normalized graph velocity.
The denominator is a unit by the actual Mobius equation. -/
theorem rulingF_graph_jet (b : GraphBase K) (p l m dl : K) (h : Fin 2)
    (hs : l+m= -cg b.physical) (hne : l≠m)
    (hmob : rulingD p l*m=rulingN b p l)
    (hn : p*cg b.physical+b.A*p^2-1≠0)
    (hroot : (2*l+cg b.physical)*dl+rulingD p l=0) :
    matrixJet (fPoly b p h) l dl=
      dj (rulingF b p l h)
        ((-rulingD p l/(l-m)) • slope b p h) ∧
      e b p l≠0 := by
  have hD := rulingD_ne b p l m hmob hn
  have hv := (graph_root_velocity b p l m dl hs hne hD hroot).1
  refine ⟨?_,?_⟩
  · rw [rulingF_jet,hv]
  · rw [e_root b p l m hmob]
    exact mul_ne_zero hD (sub_ne_zero.mpr hne.symm)

/-- The first-order coefficient of the clearing factor itself. -/
theorem ePoly_jet (b : GraphBase K) (p x v : K) :
    polyJet (ePoly b p) x v=
      ⟨e b p x, v*(-2-2*p*x)⟩ := by
  apply TrivSqZeroExt.ext
  · simp [polyJet,ePoly,e,rulingN,rulingD]
    <;> ring
  · simp [polyJet,ePoly,Polynomial.derivative_sub,Polynomial.derivative_neg,
      Polynomial.derivative_add,Polynomial.derivative_mul]
    <;> ring

end
end Brent.Paper2.Nonlinear.Receiving.AffineRulingJets
