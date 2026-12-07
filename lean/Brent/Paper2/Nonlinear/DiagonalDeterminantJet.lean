import Brent.Paper2.Nonlinear.RegularDualNumberTransport
import Brent.Paper2.Nonlinear.SmallDetCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.DualNumber

/-! Determinant tangents at diagonal matrices without an invertibility
assumption on that diagonal. The cofactor form remains valid for singular
members of a pencil and therefore does not introduce new chart exclusions. -/
namespace Brent.Paper2.Nonlinear.DiagonalDeterminantJet
open scoped BigOperators
variable {R : Type*} [CommRing R]

abbrev matrixJet {I J : Type*} (A B : Matrix I J R) :
    Matrix I J (DualNumber R) := ModularRegularAt.matrixJet A B

theorem matrixJet_smul {I J : Type*} (a : DualNumber R) (A B : Matrix I J R) :
    a • matrixJet A B=
      matrixJet (a.fst • A) (a.fst • B+a.snd • A) := by
  funext i j
  apply TrivSqZeroExt.ext <;>
    simp [matrixJet,ModularRegularAt.matrixJet,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul,mul_comm,add_comm]

theorem matrixJet_add {I J : Type*} (A B C D : Matrix I J R) :
    matrixJet A B+matrixJet C D=matrixJet (A+C) (B+D) := by
  funext i j
  apply TrivSqZeroExt.ext <;> rfl

theorem determinant_fst (A B : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet A B)).fst=SmallDet.det4 A := by
  simp [SmallDet.det4,SmallDet.det3,matrixJet,ModularRegularAt.matrixJet,TrivSqZeroExt.fst_mul,
    Fin.sum_univ_succ]

/-- Only the four diagonal derivative entries contribute at a diagonal
constant matrix. This is a universal polynomial identity. -/
theorem determinant_cofactor (e : Fin 4 → R) (B : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).snd=
      B 0 0*e 1*e 2*e 3+e 0*B 1 1*e 2*e 3+
        e 0*e 1*B 2 2*e 3+e 0*e 1*e 2*B 3 3 := by
  simp [SmallDet.det4,SmallDet.det3,matrixJet,ModularRegularAt.matrixJet,Matrix.diagonal_apply,
    TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,Fin.sum_univ_succ]
  <;> ring

theorem determinant_tangent_sub (e : Fin 4 → R)
    (B C : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).snd-
      (SmallDet.det4 (matrixJet (Matrix.diagonal e) C)).snd=
      (SmallDet.det4 (matrixJet (Matrix.diagonal e) (B-C))).snd := by
  simp only [determinant_cofactor,Matrix.sub_apply]
  ring

/-- A common diagonal factor can be extracted without dividing by any
entry. In particular e may have zero coordinates. -/
theorem determinant_tangent_proportional (e v : Fin 4 → R)
    (B : Matrix (Fin 4) (Fin 4) R) (h : ∀ i, B i i=e i*v i) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).snd=
      (∏ i : Fin 4,e i)*(∑ i : Fin 4,v i) := by
  rw [determinant_cofactor,h 0,h 1,h 2,h 3]
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ] <;> ring

/-- A trace relation for the proportions gives equality of determinant
tangents even when the common constant matrix is singular. -/
theorem determinant_tangent_equal (e v : Fin 4 → R)
    (B C : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ i, B i i-C i i=e i*v i) (ht : ∑ i : Fin 4,v i=0) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).snd=
      (SmallDet.det4 (matrixJet (Matrix.diagonal e) C)).snd := by
  apply sub_eq_zero.mp
  rw [determinant_tangent_sub,
    determinant_tangent_proportional e v (B-C) h,ht,mul_zero]

section Pencils
variable {K : Type*} [Field K]

/-- The paired diagonal cross relation and the trace selector balance
every even pencil, including pencils whose constant member is singular.
Both pencil coefficients are arbitrary dual numbers: their velocities
are retained, and cancel only because the constant parity blocks agree. -/
theorem pencil_tangent_equal (e0 e1 : Fin 4 → K)
    (d0 d1 : Fin 2 → Matrix (Fin 4) (Fin 4) K)
    (he1 : ∀ i, e1 i≠0)
    (hc : ∀ i, d0 0 i i-d0 1 i i=(e0 i/e1 i)*(d1 0 i i-d1 1 i i))
    (ht : (∑ i : Fin 4,(d1 0 i i-d1 1 i i)/e1 i)=0)
    (a b : DualNumber K) :
    (SmallDet.det4
      (a • matrixJet (Matrix.diagonal e0) (d0 0)+
        b • matrixJet (Matrix.diagonal e1) (d1 0))).snd=
      (SmallDet.det4
        (a • matrixJet (Matrix.diagonal e0) (d0 1)+
          b • matrixJet (Matrix.diagonal e1) (d1 1))).snd := by
  let e : Fin 4 → K := fun i => a.fst*e0 i+b.fst*e1 i
  let v : Fin 4 → K := fun i => (d1 0 i i-d1 1 i i)/e1 i
  have hbase : a.fst • Matrix.diagonal e0+b.fst • Matrix.diagonal e1=
      Matrix.diagonal e := by
    ext i j
    by_cases hij : i=j <;>
      simp [e,Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply,hij,
        smul_eq_mul]
  simp only [matrixJet_smul,matrixJet_add,hbase]
  apply determinant_tangent_equal e v _ _ ?_ ht
  intro i
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
  change
    (a.fst*d0 0 i i+a.snd*e0 i+(b.fst*d1 0 i i+b.snd*e1 i))-
      (a.fst*d0 1 i i+a.snd*e0 i+(b.fst*d1 1 i i+b.snd*e1 i))=
        (a.fst*e0 i+b.fst*e1 i)*((d1 0 i i-d1 1 i i)/e1 i)
  calc
    _ = a.fst*(d0 0 i i-d0 1 i i)+b.fst*(d1 0 i i-d1 1 i i) := by ring
    _ = _ := by
      rw [hc i]
      field_simp [he1 i] <;> ring

/-- The common constant diagonal also agrees, so the full dual-number
determinants coincide, not merely their tangent components. -/
theorem pencil_determinant_equal (e0 e1 : Fin 4 → K)
    (d0 d1 : Fin 2 → Matrix (Fin 4) (Fin 4) K)
    (he1 : ∀ i, e1 i≠0)
    (hc : ∀ i, d0 0 i i-d0 1 i i=(e0 i/e1 i)*(d1 0 i i-d1 1 i i))
    (ht : (∑ i : Fin 4,(d1 0 i i-d1 1 i i)/e1 i)=0)
    (a b : DualNumber K) :
    SmallDet.det4
      (a • matrixJet (Matrix.diagonal e0) (d0 0)+
        b • matrixJet (Matrix.diagonal e1) (d1 0))=
      SmallDet.det4
        (a • matrixJet (Matrix.diagonal e0) (d0 1)+
          b • matrixJet (Matrix.diagonal e1) (d1 1)) := by
  apply TrivSqZeroExt.ext
  · simp only [matrixJet_smul,matrixJet_add,determinant_fst]
  · exact pencil_tangent_equal e0 e1 d0 d1 he1 hc ht a b

end Pencils

theorem det4_fst (e : Fin 4 → R) (B : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).fst=
      e 0*e 1*e 2*e 3 := by
  simp [SmallDet.det4,SmallDet.det3,matrixJet,ModularRegularAt.matrixJet,Matrix.diagonal_apply,
    Fin.sum_univ_succ] <;> ring

theorem det4_snd (e : Fin 4 → R) (B : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).snd=
      B 0 0*e 1*e 2*e 3+e 0*B 1 1*e 2*e 3+
        e 0*e 1*B 2 2*e 3+e 0*e 1*e 2*B 3 3 := by
  simp [SmallDet.det4,SmallDet.det3,matrixJet,ModularRegularAt.matrixJet,Matrix.diagonal_apply,
    TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,DualNumber.snd_mul,
    smul_eq_mul,Fin.sum_univ_succ]
  ring

/-- A trace-zero relative diagonal velocity preserves the equality
of the two determinant jets, including at singular pencil values. -/
theorem det4_eq_of_trace_difference (e t : Fin 4 → R)
    (B C : Matrix (Fin 4) (Fin 4) R)
    (hd : ∀ i, B i i-C i i=e i*t i) (ht : ∑ i,t i=0) :
    SmallDet.det4 (matrixJet (Matrix.diagonal e) B)=
      SmallDet.det4 (matrixJet (Matrix.diagonal e) C) := by
  apply TrivSqZeroExt.ext
  · rw [det4_fst,det4_fst]
  · rw [det4_snd,det4_snd]
    norm_num [Fin.sum_univ_succ] at ht
    change t 0+(t 1+(t 2+t 3))=0 at ht
    linear_combination
      e 1*e 2*e 3*hd 0+e 0*e 2*e 3*hd 1+
      e 0*e 1*e 3*hd 2+e 0*e 1*e 2*hd 3+
      e 0*e 1*e 2*e 3*ht

/-- The same relative trace-zero velocity balances the entire
two-dimensional pencil, with independently moving coefficients. -/
theorem pencil_det4_eq (e f t : Fin 4 → R)
    (U₀ L₀ U₁ L₁ : Matrix (Fin 4) (Fin 4) R)
    (h₀ : ∀ i,U₀ i i-L₀ i i=e i*t i)
    (h₁ : ∀ i,U₁ i i-L₁ i i=f i*t i) (ht : ∑ i,t i=0)
    (a b : DualNumber R) :
    SmallDet.det4 (a • matrixJet (Matrix.diagonal e) U₀+
      b • matrixJet (Matrix.diagonal f) U₁)=
    SmallDet.det4 (a • matrixJet (Matrix.diagonal e) L₀+
      b • matrixJet (Matrix.diagonal f) L₁) := by
  rw [matrixJet_smul,matrixJet_smul,matrixJet_add,
    matrixJet_smul,matrixJet_smul,matrixJet_add]
  have he : a.fst • Matrix.diagonal e+b.fst • Matrix.diagonal f=
      Matrix.diagonal (fun i => a.fst*e i+b.fst*f i) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij]
  rw [he]
  apply det4_eq_of_trace_difference _ t _ _ _ ht
  intro i
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_apply_eq]
  calc
    _ = a.fst*(U₀ i i-L₀ i i)+b.fst*(U₁ i i-L₁ i i) := by ring
    _ = _ := by rw [h₀,h₁]; ring

end Brent.Paper2.Nonlinear.DiagonalDeterminantJet
