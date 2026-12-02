import Brent.Paper2.Nonlinear.RegularMatrixTransport
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-! Exact first-order transport through a regular coefficient ring.
Inverse velocities are derived from the generic inverse equation and
an explicit inverse of the transported constant matrix. No map out of
the ambient fraction field and no inverse operation on dual numbers
is required. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
noncomputable section

section Jets
variable {K : Type*} [CommRing K]
variable {I J H : Type*}

def matrixJet (A dA : Matrix I J K) : Matrix I J (DualNumber K) :=
  fun i j => ⟨A i j,dA i j⟩

@[simp] theorem matrixJet_fst (A dA : Matrix I J K) (i : I) (j : J) :
    (matrixJet A dA i j).fst=A i j := rfl

@[simp] theorem matrixJet_snd (A dA : Matrix I J K) (i : I) (j : J) :
    (matrixJet A dA i j).snd=dA i j := rfl

theorem matrixJet_mul [Fintype J]
    (A dA : Matrix I J K) (B dB : Matrix J H K) :
    matrixJet A dA*matrixJet B dB=matrixJet (A*B) (A*dB+dA*B) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · simp [Matrix.mul_apply,matrixJet,TrivSqZeroExt.fst_sum]
  · simp [Matrix.mul_apply,matrixJet,DualNumber.snd_mul,
      TrivSqZeroExt.snd_sum,Finset.sum_add_distrib]

@[simp] theorem matrixJet_one [DecidableEq I] :
    matrixJet (1 : Matrix I I K) 0=1 := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;> by_cases h : i=j <;>
    simp [matrixJet,Matrix.one_apply,h]

/-- The derivative of an inverse is forced by its constant inverse.
The order of all three factors is retained. -/
theorem matrixJet_inverse_right [Fintype I] [DecidableEq I]
    (A dA B : Matrix I I K) (h : A*B=1) :
    matrixJet A dA*matrixJet B (-(B*dA*B))=1 := by
  rw [matrixJet_mul,h]
  have hz : A*-(B*dA*B)+dA*B=0 := by
    rw [mul_neg,← mul_assoc A (B*dA) B,← mul_assoc A B dA,h,one_mul]
    exact neg_add_cancel _
  rw [hz,matrixJet_one]

theorem matrixJet_inverse_left [Fintype I] [DecidableEq I]
    (A dA B : Matrix I I K) (h : B*A=1) :
    matrixJet B (-(B*dA*B))*matrixJet A dA=1 := by
  rw [matrixJet_mul,h]
  have hz : B*dA+-(B*dA*B)*A=0 := by
    rw [neg_mul,mul_assoc (B*dA) B A,h,mul_one]
    exact add_neg_cancel _
  rw [hz,matrixJet_one]
end Jets

section Transport
variable {R F E K : Type*} [CommRing R] [Field F] [Field E] [Field K]
variable (C : Context R F E) (f : R →+* DualNumber K)

/-- A regular scalar inverse has the full reciprocal derivative. -/
theorem transport_inv_jet {x : F} {a : E} (hx : At C x a)
    (ha : a≠0) (z dz : K) (hz : z≠0)
    (hjet : transport C f hx=(⟨z,dz⟩ : DualNumber K)) :
    transport C f (inv C hx ha)=(⟨z⁻¹,-dz*z⁻¹*z⁻¹⟩ : DualNumber K) := by
  apply transport_inv_eq C f hx ha
  rw [hjet]
  apply TrivSqZeroExt.ext
  · simp [hz]
  · simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mk,
      TrivSqZeroExt.snd_mk,TrivSqZeroExt.snd_one]
    field_simp [hz]
    <;> ring

/-- The quotient rule follows from the same regular-ring map.
Both the numerator and denominator velocities are present. -/
theorem transport_div_jet {x y : F} {a b : E}
    (hx : At C x a) (hy : At C y b) (hb : b≠0)
    (u du v dv : K) (hv : v≠0)
    (hxjet : transport C f hx=(⟨u,du⟩ : DualNumber K))
    (hyjet : transport C f hy=(⟨v,dv⟩ : DualNumber K)) :
    transport C f (div C hx hy hb)=
      (⟨u/v,(du*v-u*dv)/(v*v)⟩ : DualNumber K) := by
  have he := transport_congr C f (div C hx hy hb)
    (mul C hx (inv C hy hb)) (div_eq_mul_inv x y)
  rw [transport_mul C f hx (inv C hy hb),hxjet,
    transport_inv_jet C f hy hb v dv hv hyjet] at he
  rw [he]
  apply TrivSqZeroExt.ext
  · simp [div_eq_mul_inv]
  · simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk]
    field_simp [hv]
    <;> ring

/-- Generic inverse identities transport to the actual dual inverse;
the derivative need not be supplied as an independent hypothesis. -/
theorem transportMatrix_inverse_jet {I : Type*} [Fintype I] [DecidableEq I]
    {A Ainv : Matrix I I F} {Amark Bmark : Matrix I I E}
    (hA : MatAt C A Amark) (hAinv : MatAt C Ainv Bmark)
    (hgeneric : Ainv*A=1)
    (X dX Xinv : Matrix I I K) (hX : X*Xinv=1)
    (hjet : transportMatrix C f hA=matrixJet X dX) :
    transportMatrix C f hAinv=matrixJet Xinv (-(Xinv*dX*Xinv)) := by
  apply transportMatrix_inverse_eq C f hA hAinv hgeneric
  rw [hjet]
  exact matrixJet_inverse_right X dX Xinv hX

/-- A zero matrix identity in the characteristic-zero field transports
as a complete dual identity, and therefore includes the tangent. -/
theorem transportMatrix_zero_of_eq {I J : Type*}
    {A : Matrix I J F} {Amark : Matrix I J E}
    (hA : MatAt C A Amark) (hzero : A=0) :
    transportMatrix C f hA=0 := by
  rw [transportMatrix_congr C f hA (matrix_zero C) hzero,
    transportMatrix_zero]

/-- In particular a regular generic commutator remains zero before
projection to either dual-number component. -/
theorem transportMatrix_commute {I : Type*} [Fintype I]
    {A B : Matrix I I F} {Amark Bmark : Matrix I I E}
    (hA : MatAt C A Amark) (hB : MatAt C B Bmark) (hAB : Commute A B) :
    Commute (transportMatrix C f hA) (transportMatrix C f hB) := by
  change _*_=_*_
  rw [← transportMatrix_mul,← transportMatrix_mul]
  exact transportMatrix_congr C f _ _ hAB.eq

end Transport
end
end Brent.Paper2.Nonlinear.ModularRegularAt
