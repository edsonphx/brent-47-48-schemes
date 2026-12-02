import Brent.Paper2.Nonlinear.Agent133DirectMarkedRawColumns

/-! Agent 104: direct marked first-cross remainder.

Freeze the reference cofactor at the *actual* receiving root.
This removes its three powers of the auxiliary pencil variable.
The resulting quadratic certificate uses the actual physical
affine coefficients and no ordered-root or derivative machinery.

The coefficient field already contains the selected root: synthetic
division is by X - C actualInput.b, not by the whole cubic. The
remaining 28 scalar remainders must be established in this field.
No anchor vanishing is promoted to a formal identity. -/
namespace Brent.Paper2.Nonlinear.Agent140DirectCross
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput)
open ActualReceiverRemainder (M ev iRef iRef_nonzero left left_nonzero)
open ActualReceiverAffine (N)
open ActualReceiverBlockCertificate (blockAdj blockAdj_map blockNumerator referenceValue)
open Agent133DirectMarked (rightGen rightSlice rightDefect right_cyclic
  right_defect_binding rawWeight rawWeight_nonzero raw_eval raw_eval_grade)
noncomputable section

def A (i : Fin 4) : M :=
  ReceiverAffine.A movingBase actualInput.u actualInput.a i
def D (i : Fin 4) : M :=
  ReceiverAffine.C movingBase actualInput.u actualInput.a i
def J : M := blockAdj referenceValue

theorem affine_eval (i : Fin 4) :
    A i + actualInput.b • D i = (N i).map ev := by
  symm
  exact ReceiverAffine.eval_P movingBase actualInput.u actualInput.a
    actualInput.b i

def c0 : M := A 2*J*A 0 - A 0*J*A 2
def c1 : M := A 2*J*D 0 + D 2*J*A 0 -
  (A 0*J*D 2 + D 0*J*A 2)
def c2 : M := D 2*J*D 0 - D 0*J*D 2

def numerator (i j : Fin 8) : Polynomial K :=
  Polynomial.C (c0 i j) + Polynomial.C (c1 i j)*Polynomial.X +
    Polynomial.C (c2 i j)*Polynomial.X^2

def quotient (i j : Fin 8) : Polynomial K :=
  Polynomial.C (c1 i j) + Polynomial.C (c2 i j)*
    (Polynomial.X + Polynomial.C actualInput.b)

def remainder : M :=
  c0 + actualInput.b • c1 + actualInput.b^2 • c2

/-- Explicit synthetic division in the marked coefficient field. -/
theorem quotient_remainder (i j : Fin 8) :
    numerator i j =
      (Polynomial.X - Polynomial.C actualInput.b)*quotient i j +
        Polynomial.C (remainder i j) := by
  simp only [numerator,quotient,remainder,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Polynomial.C_add,Polynomial.C_mul,
    Polynomial.C_pow]
  ring

/-- The degree-two remainder is exactly the raw degree-five physical
numerator evaluated at its selected root, without reference inversion. -/
theorem remainder_exact :
    remainder = (blockNumerator 2 0).map ev := by
  calc
    _ = (A 2 + actualInput.b • D 2)*J*(A 0 + actualInput.b • D 0) -
        (A 0 + actualInput.b • D 0)*J*(A 2 + actualInput.b • D 2) := by
      simp only [remainder,c0,c1,c2,Matrix.add_mul,Matrix.mul_add,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_sub,pow_two]
      abel
    _ = _ := by
      rw [affine_eval 2,affine_eval 0]
      simp only [blockNumerator,Matrix.map_sub,Matrix.map_mul,
        blockAdj_map,J,referenceValue]

theorem eval_numerator (i j : Fin 8) :
    ev (numerator i j) = remainder i j := by
  rw [quotient_remainder]
  simp [ev]

/-- Every forbidden-parity entry of the physical remainder vanishes
identically. This follows from the actual grading, not a sample. -/
theorem remainder_even_zero (i j : Fin 8)
    (h : (i.val/4+j.val/4)%2 ≠ 1) :
    remainder i j=0 := by
  rw [remainder_exact]
  exact raw_eval_grade 0 i j h

/-- The remaining remainder is a nonzero scalar times the actual
right-normalized commutator, up to a single invertible left gauge. -/
theorem remainder_binding :
    remainder = rawWeight 0 • ((left*iRef)*rightDefect 0) := by
  rw [remainder_exact]
  exact raw_eval 0

/-- Only the 28 allowed entries outside column zero need to be
checked. Cyclic trace moments recover the omitted column. -/
theorem right_commute_of_remainders
    (h : ∀ i j : Fin 8, j ≠ 0 → (i.val/4+j.val/4)%2 = 1 →
      remainder i j=0) :
    Commute rightGen (rightSlice 0) := by
  apply Agent105MarkedDefectClosure.commute_of_other_columns _ _ right_cyclic
  intro a b hb
  change rightDefect 0 a b=0
  let P := left*iRef
  have hP : P.det≠0 := by
    dsimp [P]
    rw [Matrix.det_mul]
    exact mul_ne_zero left_nonzero iRef_nonzero
  have hz (k : Fin 8) : remainder k b=0 := by
    by_cases hg : (k.val/4+b.val/4)%2=1
    · exact h k b hb hg
    · exact remainder_even_zero k b hg
  have hcol (k : Fin 8) : (P*rightDefect 0) k b=0 := by
    have he := congrFun (congrFun remainder_binding k) b
    change remainder k b=rawWeight 0*(P*rightDefect 0) k b at he
    rw [hz k] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (rawWeight_nonzero 0)
  have hzero : (inv P*(P*rightDefect 0)) a b=0 := by
    rw [Matrix.mul_apply]
    simp [hcol]
  rwa [← mul_assoc,inv_left _ hP,one_mul] at hzero

/-- Transport the exact marked remainders to the canonical first
cross identity. No second odd identity is consumed. -/
theorem first_cross_of_remainders
    (h : ∀ i j : Fin 8, j ≠ 0 → (i.val/4+j.val/4)%2 = 1 →
      remainder i j=0) :
    Commute Agent33MarkedDescentFinal.Z Agent72MarkedOdd.B := by
  have hd : rightDefect 0=0 :=
    sub_eq_zero.mpr (right_commute_of_remainders h).eq
  have he : Agent76FinalClosure.defect 0*iRef=0 := by
    rw [← right_defect_binding,hd,mul_zero]
  have hz := congrArg (fun T : M => T*inv iRef) he
  rw [mul_assoc,inv_right _ iRef_nonzero,mul_one,zero_mul] at hz
  have hc : Commute ActualReceiverCyclic.gen (Agent76FinalClosure.slice 0) :=
    sub_eq_zero.mp hz
  exact hc.symm

/-- The same certificate can be supplied as exact linear-factor
divisibility. The quotient above is explicit; no full-cubic
divisibility is inferred in the field containing the root. -/
theorem linear_factor_iff_remainder (i j : Fin 8) :
    (Polynomial.X - Polynomial.C actualInput.b) ∣ numerator i j ↔
      remainder i j=0 := by
  constructor
  · rintro ⟨q,hq⟩
    have h := congrArg ev hq
    rw [eval_numerator,map_mul] at h
    have hroot : ev (Polynomial.X - Polynomial.C actualInput.b)=0 := by
      simp [ev]
    rwa [hroot,zero_mul] at h
  · intro h
    refine ⟨quotient i j,?_⟩
    rw [quotient_remainder,h,map_zero,add_zero]

/-- Necessity: the canonical first cross kills the entire quadratic
remainder, not only its selected coordinates. -/
theorem remainder_of_first_cross
    (h : Commute Agent33MarkedDescentFinal.Z Agent72MarkedOdd.B) :
    remainder=0 := by
  have hd : Agent76FinalClosure.defect 0=0 := sub_eq_zero.mpr h.symm.eq
  rw [remainder_exact,Agent97SquareRows.numerator_exact,hd,zero_mul,mul_zero,smul_zero]

end
end Brent.Paper2.Nonlinear.Agent140DirectCross
