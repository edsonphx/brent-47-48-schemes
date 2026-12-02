import Brent.Paper2.Nonlinear.Agent37CubicIdentityTrace

/-! The normalized determinant calculation for the physical C195-E
identity.  Here S and T are the two shifts of the same donor matrix,
and F is the actual normalized donor/receiver product. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent37CubicIdentity
open PhysicalSource ActualCubic ActualMixedCubic SourceAlternating
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem trace_one4 : Matrix.trace (1 : M4 (K:=K)) = (4 : K) := by
  simp [Matrix.trace,Matrix.one_apply,Fin.sum_univ_succ]

theorem normalized_cdd (S T F : M4 (K:=K)) (t : K)
    (hS : S.det ≠ 0) (hT : T.det ≠ 0) (hF : F.det ≠ 0)
    (hshift : T=S+t • (1 : M4 (K:=K))) :
    (coeff (t • (1 : M4 (K:=K))) (-(inv S*F)) (inv T*F)).cdd =
      (inv T*F).det *
        ((t*Matrix.trace (inv F*T))*(-(4+t*Matrix.trace (inv S)))+
          t*(Matrix.trace (inv F*S)+2*t*Matrix.trace (inv F)+
            t^2*Matrix.trace (inv F*inv S))) := by
  let C := inv T*F
  have hA : (t • (inv F*T))*C=t • (1 : M4 (K:=K)) := by
    dsimp [C]
    rw [Matrix.smul_mul]
    congr 1
    calc
      _ = inv F*(T*inv T)*F := by noncomm_ring
      _ = _ := by rw [inv_right _ hT,mul_one,inv_left _ hF]
  have hB : (-(inv S*T))*C= -(inv S*F) := by
    dsimp [C]
    rw [Matrix.neg_mul]
    congr 1
    calc
      _ = inv S*(T*inv T)*F := by noncomm_ring
      _ = _ := by rw [inv_right _ hT,mul_one]
  have hw : inv S*T=1+t • inv S := by
    rw [hshift,Matrix.mul_add,Matrix.mul_smul,inv_left _ hS,mul_one]
  have htw : T*(inv S*T)=S+(2*t) • (1 : M4 (K:=K))+t^2 • inv S := by
    rw [hw,hshift]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,inv_right _ hS,smul_smul]
    module
  have hprod : (t • (inv F*T))*(-(inv S*T))=
      -(t • (inv F*(S+(2*t) • (1 : M4 (K:=K))+t^2 • inv S))) := by
    rw [Matrix.mul_neg,Matrix.smul_mul,mul_assoc,htw]
  have h := coeff_cdd_right_mul (t • (inv F*T)) (-(inv S*T))
    (1 : M4 (K:=K)) C
  rw [hA,hB,one_mul,coeff_cdd_one,hprod,hw] at h
  simp only [Matrix.trace_neg,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_one4] at h
  change _ = _ at h
  linear_combination h

theorem skew_product_trace_inverse (Z O : M4 (K:=K))
    (hz : Z.transpose = -Z) (ho : O.transpose = -O)
    (hu : (Z*O).det ≠ 0) :
    let F := Z*O
    let rho := pf Z*pf O
    let sigma := SkewProduct.s (entries Z) (entries O)
    rho • inv F=sigma • (1 : M4 (K:=K))-F ∧
      Matrix.trace F=2*sigma ∧
      F.det=rho^2 := by
  dsimp only
  let F := Z*O
  let rho := pf Z*pf O
  let sigma := SkewProduct.s (entries Z) (entries O)
  have hq := SkewProduct.square_rewrite (entries Z) (entries O)
  unfold SkewProduct.C at hq
  rw [← skew_of_transpose Z hz,← skew_of_transpose O ho] at hq
  change F*F=sigma • F-rho • (1 : M4 (K:=K)) at hq
  have hi : F=sigma • (1 : M4 (K:=K))-rho • inv F := by
    calc
      _ = inv F*(F*F) := by rw [← mul_assoc,inv_left _ hu,one_mul]
      _ = _ := by rw [hq,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
        inv_left _ hu,Matrix.mul_one]
  have hh := SkewProduct.trace_identity (entries Z) (entries O)
  unfold SkewProduct.C at hh
  rw [← skew_of_transpose Z hz,← skew_of_transpose O ho] at hh
  have hZ := SkewProduct.pfaffian_square (entries Z)
  have hO := SkewProduct.pfaffian_square (entries O)
  rw [← skew_of_transpose Z hz,SmallDet.det4_eq] at hZ
  rw [← skew_of_transpose O ho,SmallDet.det4_eq] at hO
  refine ⟨?_,hh,?_⟩
  · calc
      rho • inv F = sigma • (1 : M4 (K:=K))-
          (sigma • (1 : M4 (K:=K))-rho • inv F) := by abel
      _ = sigma • (1 : M4 (K:=K))-F :=
        congrArg (fun A : M4 (K:=K) => sigma • (1 : M4 (K:=K))-A) hi.symm
  · change (Z*O).det=(pf Z*pf O)^2
    rw [Matrix.det_mul,hZ,hO]
    unfold pf
    ring

theorem inverse_trace_half (F : M4 (K:=K)) (rho sigma : K)
    (hi : rho • inv F=sigma • (1 : M4 (K:=K))-F)
    (ht : Matrix.trace F=2*sigma) :
    rho*Matrix.trace (inv F)=2*sigma := by
  have h := congrArg Matrix.trace hi
  simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,trace_one4,ht] at h
  linear_combination h

theorem inverse_trace_weighted (F W : M4 (K:=K)) (rho sigma : K)
    (hi : rho • inv F=sigma • (1 : M4 (K:=K))-F) :
    rho*Matrix.trace (inv F*W)=sigma*Matrix.trace W-Matrix.trace (W*F) := by
  have h := congrArg (fun A : M4 (K:=K) => Matrix.trace (A*W)) hi
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at h
  rw [Matrix.trace_mul_comm F W] at h
  exact h

end
end Brent.Paper2.Nonlinear.Receiving.Agent37CubicIdentity
