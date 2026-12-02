import Brent.Paper2.Nonlinear.Agent42OddDivisibilityPhysicalRows
import Brent.Paper2.Nonlinear.Agent83QuadraticDet

/-! The physical numerator factorization implies the actual 448-column
ruling rows, with no additional coordinate or determinant-weight premise. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent42OddDivisibility
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualCrossReduction ActualAffineInverse CubicBalance
open PhysicalReference (refR rulingRatio)
open Agent29FinalRemainder
open Brent.Paper2.Nonlinear.Agent42OddDivisibility
open Agent30OddRankPolynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem blocks_agree (A : M8 (K:=K)) (g : Fin 2) :
    CrossPolynomialOperator.block A g = block A g := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

theorem physical_operator_cubic {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hOm : (Om b.physical).det ≠ 0)
    (hf : ∃ C : M8 (K:=K), ∀ x, K3 b (rulingRatio b) x=qscalar b x • C)
    (a : Data K) (hl : a.left.r=refR b l)
    (hm : a.right.r=refR b m) (ho : a.om=Om b.physical)
    (hp : a.p=rulingRatio b) (hx : a.l=l) (hy : a.m=m)
    (r : Fin 32) :
    ∑ j : Fin 448,packed b v l m j*rulingRow a false r j=0 := by
  apply ruling_rows_zero
  intro g
  have h := cubic_ruling_block b o.graph.physical v (rulingRatio b) l m hOm
    (source_cubic_ruling o href he hf) g
  change rulingM a false false g*Agent32OddInterior.unpackBlock (packed b v l m) g 0 5 =
    rulingM a true false g*Agent32OddInterior.unpackBlock (packed b v l m) g 1 5
  rw [packed_block,packed_block,coefficient_cubic_left o,coefficient_cubic_right o]
  simpa only [rulingM,if_false,if_true,hl,hm,ho,hp,hx,hy,blocks_agree,
    SmallDet.det4_eq,← Lfull,rulingD,Matrix.smul_mul] using h

theorem physical_operator_quadratic {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hOm : (Om b.physical).det ≠ 0)
    (hf : ∃ C : M8 (K:=K), ∀ x, K2 b (rulingRatio b) x=qscalar b x^2 • C)
    (hcc : (ActualCubic.chartCoeff b l m).cc=0)
    (hdd : (ActualCubic.chartCoeff b l m).dd=0)
    (a : Data K) (hl : a.left.r=refR b l)
    (hm : a.right.r=refR b m) (ho : a.om=Om b.physical)
    (r : Fin 32) :
    ∑ j : Fin 448,packed b v l m j*rulingRow a true r j=0 := by
  apply ruling_rows_zero
  intro g
  have h := quadratic_ruling_block b o.graph.physical v l m hOm
    (source_quadratic_ruling o href he hf) g
  change rulingM a false true g*Agent32OddInterior.unpackBlock (packed b v l m) g 0 2 =
    rulingM a true true g*Agent32OddInterior.unpackBlock (packed b v l m) g 1 4
  rw [packed_block,packed_block,coefficient_quadratic_left b v l m hcc,
    coefficient_quadratic_right b v l m o.distinct hdd]
  simpa only [rulingM,if_false,if_true,hl,hm,ho,blocks_agree,
    SmallDet.det4_eq,one_mul,← Lfull,Matrix.smul_mul] using h


/-- The two pure-quadratic pivot coefficients are physical consequences
of the exact alternating determinant polarization on the open chart.
The caller only supplies the remaining K2 factorization, not two
additional coefficient-zero hypotheses. The legacy interface above
is retained for existing callers. -/
theorem physical_operator_quadratic_open
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hOm : (Om b.physical).det ≠ 0)
    (hf : ∃ C : M8 (K:=K), ∀ x, K2 b (rulingRatio b) x=qscalar b x^2 • C)
    (a : Data K) (hl : a.left.r=refR b l)
    (hm : a.right.r=refR b m) (ho : a.om=Om b.physical)
    (r : Fin 32) :
    ∑ j : Fin 448,packed b v l m j*rulingRow a true r j=0 := by
  have h := Agent83QuadraticDet.actual_pure_quadratic b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r l m
    o.refL o.gramL o.refR o.gramR
  exact physical_operator_quadratic o href he hOm hf h.1 h.2 a hl hm ho r

end
end Brent.Paper2.Nonlinear.Receiving.Agent42OddDivisibility
