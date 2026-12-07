import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Nonlinear.MarkedDescentNormalization
import Brent.Paper2.Residual.ActualReceiverCyclic

/-! development contributor: cyclicity of the actual weighted odd generator at a
single ordered receiving pencil.  The certificate uses a quadratic
norm on the two Krylov coefficient matrices, not specialization of
a characteristic-zero zero identity.

Independent modular anchor replay (3943):
root sum 1422, product 3179; original pencil norm determinant 3210;
constant Krylov coefficient determinant 3813;
normalized Krylov norm determinant 1749.
The two rational nonzero tests below refer to the ORIGINAL anchor. -/
namespace Brent.Paper2.Nonlinear.WeightedCyclicity
open MarkedDescentRoots MarkedDescentField MarkedDescentNaturality
open MarkedDescentChart MarkedDescentFinal
open Residual Receiving
open Receiving.ActualCrossQuotient
open RelativeSourceSubstitution (ctx)
open RelativeSpectralCoordinates (krylov krylov_regular det_unit_of_regular)
open ActualReceiverCyclic (gen anchorGenerator gen_regular)
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- Multiplication by P+xQ in the quadratic algebra
x²=s*x-p.  No field operations in a quotient are used. -/
def powerPair {F : Type*} [CommRing F] (s p : F)
    (P Q : Matrix (Fin 8) (Fin 8) F) :
    Nat → Matrix (Fin 8) (Fin 8) F × Matrix (Fin 8) (Fin 8) F
  | 0 => (1,0)
  | n+1 =>
    let H := powerPair s p P Q n
    (H.1*P-p • (H.2*Q), H.1*Q+H.2*P+s • (H.2*Q))

def pairLeft {F : Type*} [CommRing F] (s p : F)
    (P Q : Matrix (Fin 8) (Fin 8) F) : Matrix (Fin 8) (Fin 8) F :=
  fun i j => (powerPair s p P Q i.val).1 0 j

def pairRight {F : Type*} [CommRing F] (s p : F)
    (P Q : Matrix (Fin 8) (Fin 8) F) : Matrix (Fin 8) (Fin 8) F :=
  fun i j => (powerPair s p P Q i.val).2 0 j

def evalPair (P Q : FM) (x : Extension) : M :=
  P.map inclusion+x • Q.map inclusion

theorem power_eval (s p : FormalField) (P Q : FM) (x : Extension)
    (hx : x^2=inclusion s*x-inclusion p) (n : Nat) :
    evalPair (powerPair s p P Q n).1 (powerPair s p P Q n).2 x=
      (evalPair P Q x)^n := by
  induction n with
  | zero => simp [powerPair,evalPair,Matrix.map_one]
  | succ n ih =>
    rw [pow_succ,← ih]
    simp only [powerPair,evalPair,sub_map,add_map,Matrix.map_mul,smul_map,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      smul_smul]
    rw [← pow_two,hx]
    module

theorem krylov_eval (s p : FormalField) (P Q : FM) (x : Extension)
    (hx : x^2=inclusion s*x-inclusion p) :
    krylov (evalPair P Q x)=evalPair (pairLeft s p P Q) (pairRight s p P Q) x := by
  ext i j
  have h := congrArg (fun T : M => T 0 j) (power_eval s p P Q x hx i.val)
  simpa [krylov,evalPair,pairLeft,pairRight,Matrix.add_apply,
    Matrix.smul_apply,Matrix.map_apply] using h.symm

theorem pair_regular {s p : FormalField} {s0 p0 : Rat}
    {P Q : FM} {P0 Q0 : RM}
    (hs : RegularAt.At ctx s s0) (hp : RegularAt.At ctx p p0)
    (hP : RegularAt.MatAt ctx P P0) (hQ : RegularAt.MatAt ctx Q Q0)
    (n : Nat) :
    RegularAt.MatAt ctx (powerPair s p P Q n).1 (powerPair s0 p0 P0 Q0 n).1 ∧
    RegularAt.MatAt ctx (powerPair s p P Q n).2 (powerPair s0 p0 P0 Q0 n).2 := by
  induction n with
  | zero => exact ⟨RegularAt.matrix_one ctx,RegularAt.matrix_zero ctx⟩
  | succ n ih =>
    exact ⟨RegularAt.matrix_sub ctx (RegularAt.matrix_mul ctx ih.1 hP)
        (RegularAt.matrix_smul ctx hp (RegularAt.matrix_mul ctx ih.2 hQ)),
      RegularAt.matrix_add ctx
        (RegularAt.matrix_add ctx (RegularAt.matrix_mul ctx ih.1 hQ)
          (RegularAt.matrix_mul ctx ih.2 hP))
        (RegularAt.matrix_smul ctx hs (RegularAt.matrix_mul ctx ih.2 hQ))⟩

def P : FM := gen*(Z+rootSum • (1 : FM))*inv normMatrix
def Q : FM := -(gen*inv normMatrix)
def P0 : RM := anchorGenerator*(Z0+sum0 • (1 : RM))*inv normMatrix0
def Q0 : RM := -(anchorGenerator*inv normMatrix0)

theorem P_regular : RegularAt.MatAt ctx P P0 :=
  RegularAt.matrix_mul ctx
    (RegularAt.matrix_mul ctx gen_regular
      (RegularAt.matrix_add ctx Z_regular
        (RegularAt.matrix_smul ctx sum_at (RegularAt.matrix_one ctx))))
    (RegularAt.matrix_inv ctx norm_regular norm_anchor_nonzero)

theorem Q_regular : RegularAt.MatAt ctx Q Q0 :=
  RelativeReceivingRoot.neg_matrix_regular
    (RegularAt.matrix_mul ctx gen_regular
      (RegularAt.matrix_inv ctx norm_regular norm_anchor_nonzero))

def L : FM := pairLeft rootSum rootProduct P Q
def R : FM := pairRight rootSum rootProduct P Q
def L0 : RM := pairLeft sum0 prod0 P0 Q0
def R0 : RM := pairRight sum0 prod0 P0 Q0

theorem L_regular : RegularAt.MatAt ctx L L0 :=
  fun i j => (pair_regular sum_at prod_at P_regular Q_regular i.val).1 0 j
theorem R_regular : RegularAt.MatAt ctx R R0 :=
  fun i j => (pair_regular sum_at prod_at P_regular Q_regular i.val).2 0 j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L0_nonzero : L0.det≠0 := by
  decide +kernel

theorem L_nonzero : L.det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (det_unit_of_regular ctx L_regular L0_nonzero)).ne_zero

def D : FM := inv L*R
def D0 : RM := inv L0*R0
theorem D_regular : RegularAt.MatAt ctx D D0 :=
  RegularAt.matrix_mul ctx (RegularAt.matrix_inv ctx L_regular L0_nonzero) R_regular

def krylovNorm : FM := 1+rootSum • D+rootProduct • (D*D)
def krylovNorm0 : RM := 1+sum0 • D0+prod0 • (D0*D0)
theorem krylovNorm_regular : RegularAt.MatAt ctx krylovNorm krylovNorm0 :=
  RegularAt.matrix_add ctx
    (RegularAt.matrix_add ctx (RegularAt.matrix_one ctx)
      (RegularAt.matrix_smul ctx sum_at D_regular))
    (RegularAt.matrix_smul ctx prod_at (RegularAt.matrix_mul ctx D_regular D_regular))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem krylovNorm0_nonzero : krylovNorm0.det≠0 := by
  decide +kernel

theorem krylovNorm_nonzero : krylovNorm.det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx krylovNorm_regular krylovNorm0_nonzero)).ne_zero

theorem map_det_nonzero (X : FM) (h : X.det≠0) :
    (X.map inclusion).det≠0 := by
  rw [← determinant_map]
  intro hz
  exact h (inclusion_injective (by simpa using hz))

theorem norm_factor :
    krylovNorm.map inclusion=
      ((1 : M)+ell • D.map inclusion)*((1 : M)+emm • D.map inclusion) := by
  simp only [krylovNorm,add_map,smul_map,Matrix.map_mul,Matrix.map_one]
  rw [← root_sum,← root_product]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul]
  module

theorem root_sq : ell^2=inclusion rootSum*ell-inclusion rootProduct := by
  rw [← root_sum,← root_product]
  ring

/-- The actual weighted normalized odd slice, with a quadratic-root
formula whose coefficients are regular over the original source. -/
def weighted : M := evalPair P Q ell

theorem weighted_krylov : IsUnit (krylov weighted) := by
  have hn := map_det_nonzero krylovNorm krylovNorm_nonzero
  rw [norm_factor,Matrix.det_mul] at hn
  have hl : ((1 : M)+ell • D.map inclusion).det≠0 := by
    intro hz
    exact hn (by rw [hz,zero_mul])
  have hLD : L.map inclusion*D.map inclusion=R.map inclusion := by
    rw [← Matrix.map_mul,D,← mul_assoc,inv_right _ L_nonzero,one_mul]
  have he : krylov weighted=L.map inclusion*((1 : M)+ell • D.map inclusion) := by
    rw [weighted,krylov_eval rootSum rootProduct P Q ell root_sq]
    change L.map inclusion+ell • R.map inclusion=_
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,hLD]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [he,Matrix.det_mul]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (map_det_nonzero L L_nonzero) hl)

theorem inverse_pencil :
    inv (A+ell • (1 : M))=
      (A+emm • (1 : M))*(inv normMatrix).map inclusion := by
  apply inv_of_right
  rw [← mul_assoc,← MarkedDescentFinal.norm_factor,
    ← Matrix.map_mul,inv_right _ norm_nonzero,Matrix.map_one]

theorem weighted_binding :
    weighted=gen.map inclusion*inv (A+ell • (1 : M)) := by
  rw [inverse_pencil]
  simp only [weighted,evalPair,P,Q,Matrix.map_mul,add_map,smul_map,Matrix.map_one,
    MatrixScalarMap.map_neg,← A]
  rw [← root_sum]
  simp only [add_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,smul_neg,mul_assoc]
  module

end
end Brent.Paper2.Nonlinear.WeightedCyclicity
