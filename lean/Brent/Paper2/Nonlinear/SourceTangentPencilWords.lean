import Brent.Paper2.Nonlinear.SourceTangentAdjugateWords

/-! Exact contractions inside the original physical tangent pencil.
The endpoint Pfaffians cancel before the boundary donor words are
expanded, without any inverse or nonvanishing assumption. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero

open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxHeartbeats 10000

theorem receiver_adjugate_row (b : Base K) (h : Fin 4) :
    (receiver b h*adj (row b h*receiver b h))*row b h=
      pf (row b h*receiver b h) • (1 : M4 (K:=K)) := by
  unfold row
  rw [omega_skew]
  change (receiver b h*PfaffianCongruenceWords.padj
    ((receiver b h).transpose*SkewProduct.skew (omegaEntries b)*receiver b h))*
      ((receiver b h).transpose*SkewProduct.skew (omegaEntries b))=_
  have hp := PfaffianCongruenceWords.pull_right (receiver b h) (omegaEntries b)
  have hf := PfaffianCongruenceWords.pf_congruence (receiver b h) (omegaEntries b)
  change pf ((receiver b h).transpose*SkewProduct.skew (omegaEntries b)*
    receiver b h)=(receiver b h).det*SkewProduct.pf (omegaEntries b) at hf
  rw [hf]
  calc
    _=receiver b h*(PfaffianCongruenceWords.padj
        ((receiver b h).transpose*SkewProduct.skew (omegaEntries b)*receiver b h)*
          (receiver b h).transpose*SkewProduct.skew (omegaEntries b)) := by
      simp only [mul_assoc]
    _=receiver b h*(SkewProduct.pf (omegaEntries b) • (receiver b h).adjugate) := by
      rw [hp]
    _=_ := by simp only [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,mul_comm]

theorem adjugate0_row0 (b : Base K) :
    adjugate0 b*row b 0=pf (gram0 b) • (1 : M4 (K:=K)) :=
  receiver_adjugate_row b 0

theorem adjugate3_row1 (b : Base K) :
    adjugate3 b*row b 1=pf (gram2 b) • (1 : M4 (K:=K)) :=
  receiver_adjugate_row b 1

/-- The p-squared boundary word contains only two residual source
contractions after its endpoint Gram factors have canceled. -/
theorem quadratic_donor_word (b : Base K) (h : Fin 2) :
    adjugate0 b*coefficient1 b h+b.A • (adjugate3 b*coefficient0 b h)=
      (pf (gram0 b)-b.A^2*pf (gram2 b)) • donorA b h+
      (adjugate0 b*row b 1-b.A • (adjugate3 b*row b 0)+
        (b.A*cg b*pf (gram2 b)) • (1 : M4 (K:=K)))*donorC b h := by
  simp only [coefficient0,coefficient1,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_neg,Matrix.mul_smul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,← mul_assoc,adjugate0_row0,adjugate3_row1,
    Matrix.smul_mul,one_mul,smul_add,smul_sub,smul_neg,smul_smul]
  module

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
