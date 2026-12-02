import Brent.Paper2.Nonlinear.Agent37CubicIdentityPhysical

/-! Close the C195-E mixed cubic identity in the actual physical chart.
The two pure polarizations at distinct shifts force equality of the
inverse-F traces; the common Pfaffian scalar then transfers the mixed
inverse trace to the linear coefficient. No sampled vanishing is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent56CubicClosure
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualMixedCubic ActualPureCubic ActualCrossReduction
open Agent35CrossComplement Agent37CubicIdentity ActualCubic
open PhysicalReference (refR refU refB)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem actual_c195e {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0) :
    (chartCoeff b l m).cdd = refB b m * (chartCoeff b l m).c := by
  let u := o.graph.physical
  have hd := donorRefUnit b u o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  let t := m-l
  have ht : t ≠ 0 := sub_ne_zero.mpr o.distinct.symm
  let S := axisShift b l
  let T := axisShift b m
  let F := axisF b
  let H := axisH b
  let rho := physicalRho b
  let sig := axisSigma b
  have hS (g : Fin 2) : (S g).det ≠ 0 := axisShift_unit b hd l o.shiftL g
  have hT (g : Fin 2) : (T g).det ≠ 0 := axisShift_unit b hd m o.shiftR g
  have hF (g : Fin 2) : (F g).det ≠ 0 := axisF_unit b hd o.Qunit hR hO g
  have hshift (g : Fin 2) : T g = S g+t • (1 : M4 (K:=K)) :=
    axisShift_difference b l m g
  have hH : (H 0).det = (H 1).det := axisH_common b u
  have hrho : rho 0 = rho 1 :=
    rho_common b u hd hc o.r hR hO m o.refR
  have hpureS : Matrix.trace (inv (F 0)*S 0) =
      Matrix.trace (inv (F 1)*S 1) :=
    normalized_pure_trace b u hd hc o.r o.Qunit hR hO l o.shiftL o.refL o.gramL
  have hpureT : Matrix.trace (inv (F 0)*T 0) =
      Matrix.trace (inv (F 1)*T 1) :=
    normalized_pure_trace b u hd hc o.r o.Qunit hR hO m o.shiftR o.refR o.gramR
  have htraceShift (g : Fin 2) :
      Matrix.trace (inv (F g)*T g) =
        Matrix.trace (inv (F g)*S g)+t*Matrix.trace (inv (F g)) := by
    rw [hshift g,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  have hinvF : Matrix.trace (inv (F 0)) = Matrix.trace (inv (F 1)) := by
    rw [htraceShift 0,htraceShift 1,hpureS] at hpureT
    exact mul_left_cancel₀ ht (add_left_cancel hpureT)
  have hquad (g : Fin 2) :
      rho g • inv (F g)=sig g • (1 : M4 (K:=K))-F g ∧
        Matrix.trace (F g)=2*sig g ∧ (F g).det=(rho g)^2 :=
    axisF_quadratic b u hd hc o.r o.Qunit hR hO g
  have hsig : sig 0 = sig 1 := by
    have h0 := inverse_trace_half (F 0) (rho 0) (sig 0) (hquad 0).1 (hquad 0).2.1
    have h1 := inverse_trace_half (F 1) (rho 1) (sig 1) (hquad 1).1 (hquad 1).2.1
    rw [hrho,hinvF] at h0
    exact mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num) (h0.symm.trans h1)
  have hinvS : Matrix.trace (inv (S 0)) = Matrix.trace (inv (S 1)) :=
    axisShift_inverse_trace_common o l o.shiftL
  have hweighted :
      rho 1 * (Matrix.trace (inv (F 0)*inv (S 0)) -
          Matrix.trace (inv (F 1)*inv (S 1))) =
        -(Matrix.trace (inv (S 0)*F 0)-Matrix.trace (inv (S 1)*F 1)) := by
    have h0 := inverse_trace_weighted (F 0) (inv (S 0)) (rho 0) (sig 0) (hquad 0).1
    have h1 := inverse_trace_weighted (F 1) (inv (S 1)) (rho 1) (sig 1) (hquad 1).1
    rw [hrho,hsig,hinvS] at h0
    linear_combination h0-h1
  have hdet (g : Fin 2) : (inv (T g)*F g).det=rho g*refB b m :=
    normalized_det_refB b u hd hc o.r o.Qunit hR hO m o.shiftR o.refR o.gramR g
  have hA (g : Fin 2) :
      block (chartConstant b l m) g=(t • (1 : M4 (K:=K)))*H g := by
    rw [chartConstant_eq,block_smul,Matrix.smul_mul,Matrix.one_mul]
    rfl
  have hB (g : Fin 2) :
      block (-refU b l) g=(-(inv (S g)*F g))*H g := by
    change -block (refU b l) g=_
    rw [refU_normalized_block b u hd hR hO l o.gramL o.shiftL g,Matrix.neg_mul]
  have hC (g : Fin 2) :
      block (refU b m) g=(inv (T g)*F g)*H g :=
    refU_normalized_block b u hd hR hO m o.gramR o.shiftR g
  let q (g : Fin 2) := coeff (block (chartConstant b l m) g)
    (block (-refU b l) g) (block (refU b m) g)
  have hlinear (g : Fin 2) :
      (q g).c= -(H g).det*t^3*Matrix.trace (inv (S g)*F g) := by
    dsimp only [q]
    rw [hA g,hB g,hC g,coeff_c_right_mul,coeff_c_scalar_one,Matrix.trace_neg]
    ring
  have hmixed (g : Fin 2) :
      (q g).cdd=(H g).det*(rho g*refB b m)*
        ((t*Matrix.trace (inv (F g)*T g))*(-(4+t*Matrix.trace (inv (S g))))+
          t*(Matrix.trace (inv (F g)*S g)+2*t*Matrix.trace (inv (F g))+
            t^2*Matrix.trace (inv (F g)*inv (S g)))) := by
    dsimp only [q]
    rw [hA g,hB g,hC g,coeff_cdd_right_mul,
      normalized_cdd (S g) (T g) (F g) t (hS g) (hT g) (hF g) (hshift g),
      hdet g]
    ring
  change (q 0).cdd-(q 1).cdd=refB b m*((q 0).c-(q 1).c)
  rw [hmixed 0,hmixed 1,hlinear 0,hlinear 1,hH,hrho,hpureS,hpureT,hinvF,hinvS]
  linear_combination (H 1).det * refB b m * t^3 * hweighted

theorem actual_c195e_swapped {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0) :
    (chartCoeff b m l).cdd=refB b l*(chartCoeff b m l).c :=
  actual_c195e o.swapped hR hO

end
end Brent.Paper2.Nonlinear.Receiving.Agent56CubicClosure
