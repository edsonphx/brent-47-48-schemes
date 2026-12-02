import Brent.Paper2.Nonlinear.RegularDualNumberTransport
import Brent.Paper2.Nonlinear.SmallDet
import Mathlib.Tactic.LinearCombination

/-! Determinant balance for paired first-order diagonal matrices.
No entry of the moving pencil is required to be invertible.  The
velocity may be a full matrix: only its diagonal contributes to
the first derivative at the common diagonal constant matrix. -/
namespace Brent.Paper2.Nonlinear.DiagonalDeterminantJet
open scoped BigOperators
open ModularRegularAt (matrixJet)
variable {R : Type*} [CommRing R]

theorem det4_fst (e : Fin 4 → R) (B : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).fst=
      e 0*e 1*e 2*e 3 := by
  simp [SmallDet.det4,SmallDet.det3,matrixJet,Matrix.diagonal_apply,
    Fin.sum_univ_succ] <;> ring

theorem det4_snd (e : Fin 4 → R) (B : Matrix (Fin 4) (Fin 4) R) :
    (SmallDet.det4 (matrixJet (Matrix.diagonal e) B)).snd=
      B 0 0*e 1*e 2*e 3+e 0*B 1 1*e 2*e 3+
        e 0*e 1*B 2 2*e 3+e 0*e 1*e 2*B 3 3 := by
  simp [SmallDet.det4,SmallDet.det3,matrixJet,Matrix.diagonal_apply,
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

theorem matrixJet_add (A B C D : Matrix (Fin 4) (Fin 4) R) :
    matrixJet A B+matrixJet C D=matrixJet (A+C) (B+D) := rfl

theorem matrixJet_smul (a : DualNumber R) (A B : Matrix (Fin 4) (Fin 4) R) :
    a • matrixJet A B=
      matrixJet (a.fst • A) (a.fst • B+a.snd • A) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;>
    simp [matrixJet,DualNumber.snd_mul,smul_eq_mul,Matrix.smul_apply,
      Matrix.add_apply]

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
