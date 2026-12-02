import Brent.Paper2.Nonlinear.Agent60CrossRulingJet
import Brent.Paper2.Nonlinear.Agent59JetSpectralInverse

/-! Exact polynomial transport of the fixed-reference determinant.
The field identity holds for every scalar, including singular
reference arguments, so polynomial extensionality is legitimate. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
open PhysicalSource CubicBalance Agent26CrossBoundary Agent35CrossComplement
open FirstJetPath ActualDonorCancellation
open PhysicalReference (rulingRatio refR)
open Agent59JetSpectral (polyR polyR_eval polyR_jet rootEval rootEval_C)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def polyShift4 (b : GraphBase K) (g : Fin 2) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 1) K) :=
  (block (X b) g).map MvPolynomial.C+
    MvPolynomial.X 0 • (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 1) K))

theorem polyShift4_eval (b : GraphBase K) (g : Fin 2) (a : Fin 1 → K) :
    (polyShift4 b g).map (MvPolynomial.eval a)=block (shift (X b) (a 0)) g := by
  rw [shifted_block]
  ext i j
  simp [polyShift4,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply]

theorem reference_det_polynomial (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (g : Fin 2) :
    (CrossPolynomialOperator.block (polyR b) g).det=
      MvPolynomial.C ((block (R b.physical 1) g).det)*(polyShift4 b g).det := by
  apply MvPolynomial.funext
  intro a
  let e : MvPolynomial (Fin 1) K →+* K := MvPolynomial.eval a
  change e ((CrossPolynomialOperator.block (polyR b) g).det)=
    e (MvPolynomial.C ((block (R b.physical 1) g).det)*(polyShift4 b g).det)
  rw [map_mul,RingHom.map_det,RingHom.map_det,
    CrossPolynomialOperator.map_block,polyR_eval,polyShift4_eval]
  simp only [e,MvPolynomial.eval_C]
  change (block (refR b (a 0)) g).det=
    (block (R b.physical 1) g).det*blockF b (a 0) g
  exact blockF_receiver b u hd hO (a 0) g

def movingShiftDet (b : GraphBase K) (p x y : K) (g : Fin 2) : DualNumber K :=
  ((polyShift4 b g).map (rootEval x (rootDot p x y))).det

theorem movingShiftDet_matrix (b : GraphBase K) (p x y : K) (g : Fin 2) :
    movingShiftDet b p x y g=
      (dj (block (shift (X b) x) g)
        (rootDot p x y • (1 : M4 (K:=K)))).det := by
  unfold movingShiftDet
  congr 1
  rw [shifted_block]
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [polyShift4,Agent59JetSpectral.rootEval,Worker01.constHom,
      Worker01.jetHom_C,dj,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply,TrivSqZeroExt.fst_mul,DualNumber.snd_mul]

theorem reference_det_jet (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p x y : K) (g : Fin 2) :
    movingDet b p x y g=
      constantJet ((block (R b.physical 1) g).det)*movingShiftDet b p x y g := by
  have h := congrArg (rootEval x (rootDot p x y))
    (reference_det_polynomial b u hd hO g)
  rw [map_mul,RingHom.map_det,RingHom.map_det,
    CrossPolynomialOperator.map_block,polyR_jet,rootEval_C] at h
  unfold movingDet movingShiftDet
  rw [SmallDet.det4_eq]
  exact h

/-- Convert the shifted donor determinant to the receiver determinant
of the archived ruling operator, retaining both first derivatives. -/
theorem weight_actual_axis (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p x y : K) (h g : Fin 2)
    (a : Matrix (Fin 4) (Fin 4) (DualNumber K))
    (hb : physicalCommonJet b h g x y =
      (movingDen p x y*movingShiftDet b p x y g) • a) :
    constantJet ((block (R b.physical 1) g).det) •
      physicalCommonJet b h g x y =
      (movingDen p x y*movingDet b p x y g) • a := by
  rw [hb,reference_det_jet b u hd hO p x y g,smul_smul]
  congr 1
  ring

end
end Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
