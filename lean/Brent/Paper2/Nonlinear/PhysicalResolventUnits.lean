import Brent.Paper2.Nonlinear.ActualRulingRatio
import Brent.Paper2.Nonlinear.QuadraticRemainderUnits
import Brent.Paper2.Nonlinear.SingularReferenceBlocks

/-! The original ruling and its nonzero quadratic norm force the actual
physical resolvent to be a unit. This derives the resolvent condition
without any weighted-reference or receiving-cubic hypothesis. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalResolventUnits
open PhysicalSource CubicBalance ActualRulingRatio
open QuarticQuadraticRemainder QuadraticRemainderUnits
open PhysicalReference (rulingRatio)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem remainder_zero (b : GraphBase K) :
    quarticRemainder b 0=
      remainderZero b.A (cg b.physical) (SmallDet.det4 (-block (X b) 0))
        (SmallDet.c2 (-block (X b) 0)) (SmallDet.c3 (-block (X b) 0)) := by
  simp [quarticRemainder,powers,Fin.sum_univ_succ,SmallDet.coeff,remainderZero]
  ring

theorem remainder_one (b : GraphBase K) :
    quarticRemainder b 1=
      remainderOne b.A (cg b.physical) (SmallDet.c1 (-block (X b) 0))
        (SmallDet.c2 (-block (X b) 0)) (SmallDet.c3 (-block (X b) 0)) := by
  simp [quarticRemainder,powers,Fin.sum_univ_succ,SmallDet.coeff,remainderOne]
  ring

/-- The defining two-by-two ruling matrix is multiplication by an element
of the same quadratic quotient, so its determinant multiplies the norm. -/
theorem remainder_norm (b : GraphBase K)
    (hM : (rulingMatrix b).det≠0)
    (hp : ruling b (gauge b) 0≠0)
    (hm : rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0) :
    norm b.A (cg b.physical) (quarticRemainder b 0) (quarticRemainder b 1)≠0 := by
  let p₀ := ruling b (gauge b) 0
  let p₁ := ruling b (gauge b) 1
  let t₀ := (gauge b).tg 1 1
  let t₁ := -(gauge b).tg 1 0
  have hv := ruling_vector b hM
  have h₀ : quarticRemainder b 0=t₀*p₀+b.A*t₁*p₁ := by
    simpa [rulingMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,p₀,p₁,t₀,t₁] using
      (congrFun hv 0).symm
  have h₁ : quarticRemainder b 1=t₁*p₀+(t₀-cg b.physical*t₁)*p₁ := by
    simpa [rulingMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,p₀,p₁,t₀,t₁] using
      (congrFun hv 1).symm
  have ht : norm b.A (cg b.physical) t₀ t₁=(rulingMatrix b).det := by
    rw [Matrix.det_fin_two]
    dsimp [norm,rulingMatrix,t₀,t₁]
    ring
  rw [h₀,h₁,norm_product,ht]
  exact mul_ne_zero hM (norm_nonzero_of_ratio b.A (cg b.physical) p₀ p₁ hp
    (by simpa only [rulingRatio] using hm))

/-- Both original parity blocks are units: Cayley--Hamilton proves the
first, and the retained physical donor intertwiner balances the second. -/
theorem resolvent_nonzero (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hN : (blockAt (intertwiner b) 0 1).det≠0)
    (hM : (rulingMatrix b).det≠0)
    (hp : ruling b (gauge b) 0≠0)
    (hm : rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0) :
    (Q b).det≠0 := by
  have hd := donorRefUnit b u hδ
  have hn := remainder_norm b hM hp hm
  rw [remainder_zero,remainder_one] at hn
  have hq := QuadraticRemainderUnits.determinant_nonzero
    (-block (X b) 0) b.A (cg b.physical) hn
  have hb : block (Q b) 0=
      (-block (X b) 0)^2+cg b.physical • (-block (X b) 0)-
        b.A • (1 : M4 (K:=K)) := by
    simp only [Q,cache_eq,block_sub,block_smul,block_mul _ _ (even_X b hd),
      block_one,pow_two,neg_mul_neg,smul_neg,sub_eq_add_neg]
  have h₀ : (block (Q b) 0).det≠0 := by
    simpa only [hb] using hq
  have hbal : (block (Q b) 0).det=(block (Q b) 1).det :=
    balanced_Q b u hδ hN
  apply SingularReferenceCubic.even_unit_of_block_units _ (even_Q b hd)
  intro g
  fin_cases g
  · exact h₀
  · rw [← hbal]
    exact h₀

end Brent.Paper2.Nonlinear.Receiving.PhysicalResolventUnits
