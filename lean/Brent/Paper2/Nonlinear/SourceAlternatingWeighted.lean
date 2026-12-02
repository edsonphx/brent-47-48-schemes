import Brent.Paper2.Nonlinear.SourceAlternatingGraphFactorization
import Brent.Paper2.Nonlinear.SourceAlternatingProductAssembly

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
open ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem zNumer_polynomial_factor (b : Base K) :
    zNumer b=polynomialScale b • tiny b := by
  have ht : shape b=tiny b := rfl
  rw [weighted_reduced,weightedGraph_factor,← ht]
  unfold polynomialScale
  module

theorem z_factor_entry (b : Base K) (i j : Fin 4) :
    b.r*zNumer b i j=zNumer b 2 3*tiny b i j := by
  have ht : tiny b 2 3=b.r := rfl
  simp only [zNumer_polynomial_factor,Matrix.smul_apply,smul_eq_mul,ht]
  ring

theorem polynomialScale_flip (b : Base K) :
    polynomialScale (PhysicalSource.flip b)=polynomialScale b := by
  have hu : sourceFactor (PhysicalSource.flip b)= -sourceFactor b := by
    simp [sourceFactor,PhysicalSource.flip] <;> ring
  have hm : sumCoefficient (PhysicalSource.flip b)= -sumCoefficient b := by
    simp [sumCoefficient,PhysicalSource.flip] <;> ring
  have hs : squareCoefficient (PhysicalSource.flip b)= -squareCoefficient b := by
    simp [squareCoefficient,PhysicalSource.flip] <;> ring
  have ha : (PhysicalSource.flip b).A=b.A := rfl
  have hc : pairingScalar (PhysicalSource.flip b)=pairingScalar b := rfl
  have hn : cgNum (PhysicalSource.flip b)=cgNum b := rfl
  have hd : cgDen (PhysicalSource.flip b)=cgDen b := rfl
  have hg : graphScalar (PhysicalSource.flip b)=graphScalar b := rfl
  simp only [polynomialScale,ha,hu,hc,hd,hn,hm,hs,hg]
  ring

theorem z23_flip (b : Base K) :
    zNumer (PhysicalSource.flip b) 2 3= -zNumer b 2 3 := by
  have hf : tiny (PhysicalSource.flip b) 2 3= -b.r := rfl
  have hb : tiny b 2 3=b.r := rfl
  simp only [zNumer_polynomial_factor,Matrix.smul_apply,smul_eq_mul,hf,hb,
    polynomialScale_flip]
  ring

end Brent.Paper2.Nonlinear.SourceAlternating
