import Brent.Paper2.Nonlinear.Agent35CrossComplementPhysical

/-! The scalar in C195-G is rho = Pf(K0) Pf(Omega), not the
ruling slope. This module identifies rho/f with the physical
affine inverse coefficient and identifies f with the receiving
block determinant divided by the frozen reference determinant. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualMixedCubic ActualAffineInverse ActualDonorCancellation
open PhysicalReference (refR refU refJ0 refJ1 refA refS refB weightedZ)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem refB_pf_block (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) (g : Fin 2) :
    refB b x=pf (block (weightedZ b) g)/pf (block (Gfull b x) g) := by
  have hh := (actual_block b u x hd hc hr hR hL 0).1
  rw [← refS_pf_block b u x hd hc hr hR hL 0] at hh
  have h := congrArg (fun M : M4 (K:=K) => M 0 0) hh
  rw [← block_mul _ _ (A_even b u x hd hR hL)] at h
  have hz : refB b x=pf (block (weightedZ b) 0)/pf (block (Gfull b x) 0) := by
    unfold refB
    simp [block,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at h ⊢
    linear_combination -h
  fin_cases g
  · exact hz
  · rw [← pfZ_common b u hd hc hr,← pfG_common b u x]
    exact hz

theorem fixedGauge_block_det (b : GraphBase K)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (g : Fin 2) :
    (block (fixedGauge b) g).det*
      ((block (R b.physical 1) g).det*(block (Om b.physical) g).det)=1 := by
  unfold fixedGauge
  rw [block_mul _ _ (even_inv (receiver_even _ _ (by decide)) hR),Matrix.det_mul]
  have h1 := congrArg Matrix.det
    (block_right_inv (R b.physical 1) (receiver_even _ _ (by decide)) hR g)
  have h2 := congrArg Matrix.det
    (block_right_inv (Om b.physical) (omega_even _) hO g)
  rw [Matrix.det_mul,Matrix.det_one] at h1 h2
  calc
    _ = ((block (R b.physical 1) g).det*(block (inv (R b.physical 1)) g).det)*
        ((block (Om b.physical) g).det*(block (inv (Om b.physical)) g).det) := by ring
    _ = 1 := by rw [h1,h2,mul_one]

theorem fixedK_pf (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (g : Fin 2) :
    pf (block (fixedK b) g)=
      (block (fixedGauge b) g).det*pf (block (weightedZ b) g) := by
  have hg := gauge_even b hR hO
  have hz := Z_even b u hd
  have h : block (fixedK b) g=
      (-1 : K) • ((block (fixedGauge b) g).transpose*
        block (weightedZ b) g*block (fixedGauge b) g) := by
    rw [gauge_congruence b hR hO]
    rw [show -(fixedGauge b).transpose=(-1 : K) • (fixedGauge b).transpose by simp,
      block_mul _ _ (even_mul (even_smul _ (even_transpose hg)) hz),
      block_mul _ _ (even_smul _ (even_transpose hg)),block_smul,
      block_transpose,Matrix.smul_mul,Matrix.smul_mul]
  rw [h,pf_smul]
  simp only [neg_one_sq,one_mul]
  have hpf := pf_congruence (block (fixedGauge b) g) (entries (block (weightedZ b) g))
  rw [← skew_of_transpose _ (Z_block_skew b u hd hc hr g)] at hpf
  exact hpf

def physicalRho (b : GraphBase K) (g : Fin 2) : K :=
  pf (block (fixedK b) g)*pf (block (Om b.physical) g)

theorem rho_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (g : Fin 2) :
    physicalRho b g =
      pf (block (weightedZ b) g)/
        ((block (R b.physical 1) g).det*pf (block (Om b.physical) g)) := by
  have he := fixedGauge_block_det b hR hO g
  have hs : (block (Om b.physical) g).transpose= -block (Om b.physical) g := by
    rw [← block_transpose,PhysicalReference.omega_skew]
    rfl
  have hdet := SkewProduct.pfaffian_square (entries (block (Om b.physical) g))
  rw [← skew_of_transpose _ hs,SmallDet.det4_eq] at hdet
  rw [hdet] at he
  unfold physicalRho
  rw [fixedK_pf b u hd hc hr hR hO g]
  have hR' := block_det_ne _ (receiver_even _ _ (by decide)) hR g
  have hP := SpectralCofactorTraceBinding.omega_pf_unit b hO g
  apply (eq_div_iff (mul_ne_zero hR' hP)).2
  linear_combination pf (block (weightedZ b) g)*he

theorem rho_refB (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (hx : (refR b x).det≠0) (hL : (Lfull b x).det≠0) (g : Fin 2) :
    blockF b x g*refB b x=physicalRho b g := by
  rw [rho_binding b u hd hc hr hR hO g,
    refB_pf_block b u x hd hc hr hx hL g,
    SpectralCofactorTraceBinding.omega_pf_relation b x g,
    blockF_receiver b u hd hO x g]
  have hR' := block_det_ne _ (receiver_even _ _ (by decide)) hR g
  have hP := SpectralCofactorTraceBinding.omega_pf_unit b hO g
  have hf : blockF b x g≠0 := by
    intro hz
    have hh := blockF_receiver b u hd hO x g
    rw [hz,mul_zero] at hh
    exact block_det_ne _ (reference_even b x) hx g hh
  field_simp [hR',hP,hf]

theorem rho_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (x : K) (hx : (refR b x).det≠0) :
    physicalRho b 0=physicalRho b 1 := by
  rw [rho_binding b u hd hc hr hR hO 0,rho_binding b u hd hc hr hR hO 1,
    pfZ_common b u hd hc hr,SpectralCofactorTraceBinding.omega_pf_common b u x hx]
  have h := balanced_receiver_pencil b.physical u 0 1
  have h1 : balanced (R b.physical 1) := by simpa using h
  rw [show (block (R b.physical 1) 0).det=(block (R b.physical 1) 1).det from h1]

theorem blockF_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (x : K) :
    blockF b x 0=blockF b x 1 := by
  have h := balanced_receiver_pencil b.physical u 0 1
  have h1 : balanced (R b.physical 1) := by simpa using h
  have he : (block (refR b x) 0).det=(block (refR b x) 1).det :=
    ActualPureCubic.reference_balanced b u x
  rw [blockF_receiver b u hd hO x 0,blockF_receiver b u hd hO x 1,
    show (block (R b.physical 1) 0).det=(block (R b.physical 1) 1).det from h1] at he
  exact mul_left_cancel₀ (block_det_ne _ (receiver_even _ _ (by decide)) hR 1) he

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
